[@@@warning "+4"]

open Kernel
open Parse_types
open Parse_session
open Parse_inference
open Parse_terms
open Parse_statements

let read_type_header ?(on_name = ignore) keyword st =
  expect st (Ident keyword);
  on_name ();
  let id = Namespace.qualify st.scope (name st) in
  let rec parameters acc =
    match undotted_name (peek st), symbol_text (peek st) with
    | Some p, _ -> advance st; parameters (p :: acc)
    | None, Some "=" -> advance st; List.rev acc
    | None, _ -> wanted st "type parameters followed by “=”" in
  id, parameters []

let read_type_alias session ?lexed ?scope text =
  let st = state_of session ?lexed ?scope text in
  diagnose st (fun () ->
      let id, parameters = read_type_header "alias" st in
      if List.length (List.sort_uniq String.compare parameters) <> List.length parameters then
        malformed (read_since st 0) "a type alias has duplicate parameters";
      st.type_parameters <- Some parameters;
      let body = parse_ty session st in
      expect st Eof;
      let entry = {Type_alias.name=id; parameters; body=to_type session (namer session parameters) body; range=text} in
      Type_alias.validate session.signature entry;
      entry)

(** What [deriving] asks for: an optional grade bound [(at grade G)], and
    one derivation's name or several in parentheses, separated by commas. *)
let deriving_items st =
  (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
  let bound = (match ahead st 2 with
    | Sym "(" :: Ident "at" :: _ ->
        advance st; advance st;
        expect st (Ident "grade");
        let rec label acc =
          if at_end st || peek st = Sym ")" then String.concat "" (List.rev acc)
          else let spelled = Option.get (spelling st st.consumed) in advance st; label (spelled :: acc) in
        let label_first = st.consumed in
        let label = label [] in
        let written = read_since st label_first in
        expect st (Sym ")");
        (match World_name.of_name label with
         | Some world -> Some world
         | None -> malformed written ("unknown grade world " ^ label))
    | _ -> None) [@warning "-4"] in
  let item () =
    let first = cursor st in
    let written = member_name st in
    written, Some (Source.range st.source first.start (location st (st.consumed - 1)).stop) in
  let items = match symbol_text (peek st) with
    | Some "(" ->
        advance st;
        let rec items acc =
          let acc = item () :: acc in
          match symbol_text (peek st) with
          | Some "," -> advance st; items acc
          | _ -> expect st (Sym ")"); List.rev acc in
        items []
    | _ -> [ item () ] in
  bound, items

(** A [deriving] clause ending a declaration of the datatype [id], if
    there is one, and then the end of the declaration. *)
let deriving_clause st id =
  let first = cursor st in
  match word_text (peek st) with
  | Some "deriving" ->
      advance st;
      let bound, derivations = deriving_items st in
      expect st Eof;
      Some { Derivation_spec.derivations; datatype = id; bound; bindings = []; facts = []; clause = true;
             origin = Some (Source.range st.source first.start (location st (st.consumed - 1)).stop) }
  | _ -> expect st Eof; None

let read_datatype session ?lexed ?scope ?(on_members = ignore) text =
  let st = state_of session ?lexed ?scope ~documentation:true text in
  st.nonuniform <- true;
  diagnose st (fun () ->
      let id, parameters = read_type_header "data" st in
      let header = read_since st 0 in
      let params = List.map (fun p -> Utv p) parameters in
      (* The types declared together, each named after an [and], so that
         a constructor may mention one declared after it. *)
      (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
      let later = List.filter_map (fun index -> (match token_at st index, token_at st (index + 1) with
          | Ident "and", Ident written when not (String.contains written '.') ->
              Some (Ident.to_string (Namespace.qualify st.scope (Ident.of_string written)))
          | _ -> None) [@warning "-4"]) (List.init (Array.length st.lexed.tokens - st.consumed) (fun offset -> st.consumed + offset)) in
      let group = Ident.to_string id :: later in
      st.declaring_type <- List.map (fun canonical -> canonical, params) group;
      let sort_of c = List.find_index (String.equal c) group in
      let rec contains_group = function
        | Ptycon (c, args) -> sort_of c <> None || List.exists contains_group args
        | Utv _ | Stv _ -> false in
      (* A field storing a type of the group inside another type is a
         nested argument: each occurrence becomes the hole of its body, a
         type variable apart from the field's own, and none may lie to the
         left of an arrow. Reading the type has already refused an
         occurrence away from the declared parameters inside a field. *)
      (* Reading the type has refused a nonuniform occurrence anywhere
         but as a whole field. *)
      let regular arguments = List.for_all2 (fun argument parameter -> match resolve session argument with
          | Stv _ -> true
          | (Utv _ | Ptycon _) as resolved -> resolved = parameter) arguments params in
      let nested written ty =
        let used = parameters @ user_tyvars session ty [] in
        let rec fresh name = if List.mem name used then fresh (name ^ "'") else name in
        let hole = fresh "ρ" in
        let stored = ref None in
        let rec abstract positive ty = match resolve session ty with
          | Ptycon (c, _) when sort_of c <> None ->
              if not positive then
                refused written ("a field may not take " ^ c ^ " as an argument of a function");
              if Option.is_some !stored && !stored <> sort_of c then
                refused written "a field may store only one type of its group inside another type";
              stored := sort_of c;
              Utv hole
          | Ptycon ("fun", [ domain; range ]) -> Ptycon ("fun", [ abstract false domain; abstract positive range ])
          | Ptycon (c, args) -> Ptycon (c, List.map (abstract positive) args)
          | (Utv _ | Stv _ as other) -> other in
        let body = abstract true ty in
        Datatype_spec.Nested { body = to_type session (namer session (hole :: parameters)) body; hole = make_type_variable hole;
                               sort = Option.value !stored ~default:0 } in
      (* A field's type, read from the token at [first]. *)
      let field first ty =
        let written = read_since st first in
        let ty = resolve session ty in
        match ty with
        | Ptycon (c, arguments) when sort_of c <> None ->
            let sort = Option.value (sort_of c) ~default:0 in
            if regular arguments then Datatype_spec.Rec sort
            else Datatype_spec.Instance { instance_of = sort;
                                          arguments = List.map (to_type session (namer session parameters)) arguments }
        | _ when contains_group ty -> nested written ty
        | Utv _ | Stv _ | Ptycon _ -> Datatype_spec.Field (to_type session (namer session parameters) ty) in
      let rec constructors acc =
        member st (fun written -> {kind = Constant; name = Namespace.qualify st.scope (Ident.of_string written)});
        let ctor = Namespace.qualify st.scope (name st) in
        st.declaring_member <- Some ("constructor " ^ Ident.basename ctor);
        (* A named field [(x : τ)] is told from a parenthesised type by
           the colon after its name. *)
        let rec fields acc =
          (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
          (match ahead st 3 with
          | (Sym "|" | Eof | Ident "deriving" | Ident "and") :: _ -> List.rev acc
          | [ Sym "("; Ident _; Sym ":" ] ->
              advance st;
              member st (fun written -> {kind = Constant; name = Namespace.qualify st.scope (Ident.of_string written)});
              let named = Namespace.qualify st.scope (name st) in
              expect st (Sym ":");
              let first = st.consumed in
              let ty = parse_ty session st in
              let field = field first ty in
              expect st (Sym ")");
              fields ((Some named, field) :: acc)
          | _ ->
              let first = st.consumed in
              fields ((None, field first (parse_tyatom session st)) :: acc)) [@warning "-4"] in
        let named, arguments = List.split (fields []) in
        let acc = ({ Datatype_spec.name = ctor; arguments }, named) :: acc in
        if peek st = Sym "|" then (advance st; constructors acc)
        else if at_end st || List.mem (word_text (peek st)) [Some "deriving"; Some "and"] then List.rev acc
        else wanted st "“|” between constructors" in
      (* Each type of the group with its constructors, the later ones
         declared with exactly the parameters of the first. *)
      let rec sorts acc id =
        let constructors, fields = List.split (constructors []) in
        let acc = ({ Datatype_spec.name = id; constructors }, fields) :: acc in
        match word_text (peek st) with
        | Some "and" ->
            let on_name () =
              member st (fun written -> {kind = Type; name = Namespace.qualify st.scope (Ident.of_string written)}) in
            let first = st.consumed in
            let id, later_parameters = read_type_header ~on_name "and" st in
            if later_parameters <> parameters then
              refused (read_since st first) "the types of a group are declared with the same parameters, in the same order";
            sorts acc id
        | _ -> List.rev acc in
      let sorts, fields = List.split (sorts [] id) in
      (match fields with
       | [ [ (_ :: _ as names) ] ] when List.for_all Option.is_some names ->
           refused header "a datatype of one constructor whose fields are all named is a record: write it as a structure"
       | _ -> ());
      on_members (members st);
      let deriving = deriving_clause st id in
      Option.iter (fun (deriving : Derivation_spec.request) ->
          if List.length sorts > 1 then
            refused (Option.value deriving.origin ~default:header)
              "types declared together derive nothing: derive each afterwards with a derivation") deriving;
      { Datatype_spec.parameters; sorts }, List.concat fields, deriving)

(** [where role = term, …], binding terms to the roles of a derivation
    or to the derivations of a request. *)
let derivation_bindings session st = match word_text (peek st) with
  | Some "where" ->
      advance st;
      let rec bindings acc =
        let first = cursor st in
        let role = Ident.to_string (name st) in
        expect st (Sym "=");
        let value = parse_term session st ~stops:[ Sym ","; Ident "using" ] () in
        (* The fixed parameters' type variables stay theirs. *)
        let used = List.fold_left (fun acc (_, ty) -> user_tyvars session ty acc) [] st.bound in
        let value = to_term session ~state:st (namer session (preterm_tyvars session value used)) value in
        let binding = { Derivation_spec.role; value;
                        origin = Some (Source.range st.source first.start (location st (st.consumed - 1)).stop) } in
        match symbol_text (peek st) with
        | Some "," -> advance st; bindings (binding :: acc)
        | _ -> List.rev (binding :: acc) in
      bindings []
  | _ -> []

(** [using facts], to the end of the command. *)
let derivation_facts session st registered = match word_text (peek st) with
  | Some "using" ->
      advance st;
      let rec facts acc = match at_end st with
        | true -> List.rev acc
        | false ->
            let first = cursor st in
            let written = member_name st in
            let range = Source.range st.source first.start (location st (st.consumed - 1)).stop in
            let canonical = registered written in
            Option.iter (fun fact -> occurrence session range (Fact (Ident.to_string fact))) canonical;
            let fact = Option.value canonical ~default:written in
            facts ((fact, Some range) :: acc) in
      facts []
  | _ -> []

(** [derivation name by handler where role = term, … using facts]. The
    name is a class's when it resolves to one, and the derivation then
    declares that class's instances. *)
let read_derivation session ?lexed ?scope ?(registered = fun _ -> None) text =
  let st = state_of session ?lexed ?scope text in
  diagnose st (fun () ->
    let start = cursor st in
    expect st (Ident "derivation");
    let written = member_name st in
    let exists c = Class_registry.find session.classes (Ident.of_string c) <> None in
    let derivation, type_class = match Namespace.resolve st.scope ~exists written with
      | Some class_ -> class_, Some class_
      | None ->
          if List.length (Ident.components written) <> 1 then
            malformed (previous st) ("derivation: " ^ Ident.to_string written ^ " is no class, and a new derivation's name is unqualified");
          Namespace.qualify st.scope written, None in
    expect st (Ident "by");
    let handler = Ident.to_string (name st) in
    let bindings = derivation_bindings session st in
    let facts = derivation_facts session st registered in
    expect st Eof;
    { Derivation_spec.name = derivation; type_class; handler; bindings; facts;
      origin = Some (Source.range st.source start.start (location st (st.consumed - 1)).stop) })

(** [register handler where role = term, … using facts]: the vocabulary
    of an automation handler, which names nothing of its own. *)
let read_register session ?lexed ?scope ?(fixed = []) ?(registered = fun _ -> None) text =
  let st = state_of session ?lexed ?scope ~avoid:fixed text in
  st.bound <- List.map (fun variable -> let name, ty = Syntax.destruct_variable variable in name, of_type ty) fixed;
  diagnose st (fun () ->
    let start = cursor st in
    expect st (Ident "register");
    let handler = Ident.to_string (name st) in
    if word_text (peek st) <> Some "where" then wanted st "where and the handler's role bindings";
    let bindings = derivation_bindings session st in
    let facts = derivation_facts session st registered in
    expect st Eof;
    { Derivation_spec.handler; bindings; facts;
      origin = Some (Source.range st.source start.start (location st (st.consumed - 1)).stop) })

(** An explicit, braced reflection vocabulary; braces keep source command
    words used as field names inside this one declaration. *)
let read_reflection session ?lexed ?scope ?(registered = fun _ -> None) text =
  let st = state_of session ?lexed ?scope text in
  diagnose st (fun () ->
    let start = cursor st in
    expect st (Ident "reflection");
    let written = name st in
    if List.length (Ident.components written) <> 1 then
      malformed (previous st) "reflection: introduce an unqualified name in the current namespace";
    let registration = Namespace.qualify st.scope written in
    expect st (Sym ":");
    let carrier = type_fragment session st Math_syntax.Type (take_until session st [Ident "by"]) in
    let carrier = to_type session (namer session (user_tyvars session carrier [])) carrier in
    expect st (Ident "by");
    let handler = Ident.to_string (name st) in
    expect st (Ident "where"); expect st (Sym "{");
    let seen = Hashtbl.create 16 and count = ref 0 in
    let once key =
      if Hashtbl.mem seen key then refused (previous st) ("reflection: duplicate field or role " ^ key);
      Hashtbl.add seen key () in
    let role kind =
      incr count;
      if !count > Reflection_spec.max_roles then
        refused (previous st) ("reflection: at most " ^ string_of_int Reflection_spec.max_roles
          ^ " term and fact roles may be supplied");
      let role = Ident.to_string (name st) in once (kind ^ " " ^ role); role in
    let range first = Source.range st.source first.Source.start (location st (st.consumed - 1)).stop in
    let term () =
      let first = cursor st in
      let value = parse_term session st ~stops:[Sym ","; Sym "}"] () in
      to_term session ~state:st (namer session (preterm_tyvars session value [])) value, range first in
    let fact () =
      let first = cursor st in
      let written = member_name st in
      let canonical = Option.value (registered written) ~default:written in
      let source = range first in
      occurrence session source (Fact (Ident.to_string canonical));
      canonical, source in
    let checker = ref None and interpretation = ref None and soundness = ref None
    and terms = ref [] and facts = ref [] and equations = ref [] in
    let rec fields () =
      (match word_text (peek st) with
       | Some "checker" -> advance st; once "checker"; expect st (Sym "="); checker := Some (term ())
       | Some "interpretation" -> advance st; once "interpretation"; expect st (Sym "="); interpretation := Some (term ())
       | Some "soundness" -> advance st; once "soundness"; expect st (Sym "="); soundness := Some (fact ())
       | Some "equations" -> advance st; once "equations"; expect st (Sym "="); expect st (Sym "(");
           let count = ref 0 in
           let rec evidence accumulated =
             incr count; if !count > 128 then refused (cursor st) "reflection: at most 128 equation references may be supplied";
             let value = fact () in
             match symbol_text (peek st) with
             | Some "," -> advance st; evidence (value :: accumulated)
             | Some ")" -> advance st; List.rev (value :: accumulated)
             | _ -> wanted st "a comma or closing parenthesis in equation evidence" in
           equations := evidence []
       | Some "term" -> advance st; let role = role "term" in expect st (Sym "=");
           let value, range = term () in terms := Reflection_spec.{role; value; range} :: !terms
       | Some "fact" -> advance st; let role = role "fact" in expect st (Sym "=");
           let name, range = fact () in facts := Reflection_spec.{role; name; range} :: !facts
       | _ -> wanted st "checker, interpretation, soundness, equations, term or fact");
      match symbol_text (peek st) with
      | Some "," -> advance st; fields ()
      | Some "}" -> advance st
      | _ -> wanted st "a comma between reflection fields or the closing brace" in
    fields (); expect st Eof;
    let required field = function
      | Some value -> value
      | None -> malformed (Source.range st.source start.start (previous st).stop) ("reflection: missing " ^ field) in
    Reflection_spec.{name = registration; carrier; handler;
      checker = required "checker" !checker;
      interpretation = required "interpretation" !interpretation;
      soundness = required "soundness" !soundness;
      terms = List.rev !terms; facts = List.rev !facts; equations = !equations;
      origin = Source.range st.source start.start (location st (st.consumed - 1)).stop})

(** [deriving (at grade G) (d₁, …, dₖ) for T where d = term, … using
    facts], at a datatype or a comprehension type. *)
let read_deriving session ?lexed ?scope ?(registered = fun _ -> None) text =
  let st = state_of session ?lexed ?scope text in
  diagnose st (fun () ->
    let start = cursor st in
    expect st (Ident "deriving");
    let bound, derivations = deriving_items st in
    expect st (Ident "for");
    let first = cursor st in
    let written = member_name st in
    let canonical = type_name session st (Ident.to_string written) in
    let datatype = Ident.of_string canonical in
    occurrence session (Source.range st.source first.start (location st (st.consumed - 1)).stop) (Type_constructor canonical);
    let bindings = derivation_bindings session st in
    let facts = derivation_facts session st registered in
    expect st Eof;
    { Derivation_spec.derivations; datatype; bound; bindings; facts; clause = false;
      origin = Some (Source.range st.source start.start (location st (st.consumed - 1)).stop) })

let field_separator st kind =
  let token = peek st in
  match symbol_text token, word_text token with
  | Some ",", _ -> advance st; true
  | _, Some "and" -> malformed (cursor st) ("separate " ^ kind ^ " with commas, not and")
  | Some "|", _ -> malformed (cursor st) ("separate " ^ kind ^ " with commas, not |")
  | _ -> false

let read_native_mapping session ?lexed ?scope ?(registered = fun _ -> None) text =
  let st = state_of session ?lexed ?scope text in
  diagnose st (fun () ->
    expect st (Ident "native_mapping");
    let name = Namespace.qualify st.scope (name st) in
    expect st (Sym ":");
    (* A family's class context, as a definition writes one: the
       dictionaries it names are the only free variables of its maps. *)
    let context_first = st.consumed in
    let constraints = read_class_context session st [ Ident "where" ] in
    let context_range = read_since st context_first in
    let context = List.map (fun (class_, variable) -> dictionary_binding variable class_) constraints in
    let source = type_fragment session st Math_syntax.Type (take_until session st [Ident "where"]) in
    let source_type = to_type session (namer session (user_tyvars session source [])) source in
    expect st (Ident "where");
    let digits () = match symbol_text (peek st) with
      | Some digits when String.length digits > 0 && String.for_all (fun c -> c >= '0' && c <= '9') digits -> Some digits
      | _ -> None in
    let bits () = match digits () with
      | Some digits ->
          advance st;
          (match int_of_string_opt digits with Some value when value > 0 && value <= 4096 -> value
           | _ -> malformed (previous st) "native mapping: width must be between 1 and 4096")
      | None -> wanted st "a positive decimal storage or logical width" in
    let parenthesised expected =
      let first = st.consumed in
      expect st (Sym "(");
      ignore (take_until session st [Sym ")"]);
      expect st (Sym ")");
      st.frees <- context;
      st.bound <- [];
      let term = term_fragment session st ~expected (fragment st first) in
      to_term session ~state:st (namer session (preterm_tyvars session term [])) term in
    (* A constant named by a presentation clause, at its declared scheme;
       the checker instantiates it at the source type. *)
    let constant_operand () =
      let start = cursor st in
      let written = member_name st in
      let canonical = resolve_name st (Syntax.declares_constant session.signature) (Ident.to_string written) in
      if not (Syntax.declares_constant session.signature canonical) then
        refused (Source.range st.source start.start (previous st).stop) ("native mapping: unknown constant " ^ canonical);
      let constant = make_constant session.signature (canonical, []) in
      occurrence session (Source.range st.source start.start (location st (st.consumed - 1)).stop) (Constant canonical);
      constant in
    (* A fact named by a clause, with the source range of its name. *)
    let fact_operand () =
      let start = cursor st in
      let written = member_name st in
      let source = Source.range st.source start.start (location st (st.consumed - 1)).stop in
      let fact = Option.value (registered written) ~default:written in
      occurrence session source (Fact (Ident.to_string fact));
      fact, source in
    match word_text (peek st) with
    | Some ("boolean" | "option" | "list" | "tuple" as keyword) ->
        if context <> [] then refused context_range "native mapping: a datatype presentation has no class context";
        let first = cursor st in
        advance st;
        let presentation = match keyword with
          | "boolean" ->
              let falsity = constant_operand () in
              let truth = constant_operand () in
              expect st (Ident "reflection");
              let reflection = constant_operand () in
              Native_datatype_spec.Boolean {falsity; truth; reflection}
          | "option" ->
              let none = constant_operand () in
              let some = constant_operand () in
              Native_datatype_spec.Option {none; some}
          | "list" ->
              let nil = constant_operand () in
              let cons = constant_operand () in
              Native_datatype_spec.List {nil; cons}
          | _ -> Native_datatype_spec.Tuple {constructor = constant_operand ()} in
        (* [operation fact] for each Boolean connective, each list scan or
           an option's alternative, implemented natively, in operation
           order. *)
        let bound operations = List.filter_map (fun operation ->
            match word_text (peek st) with
            | Some written when written = Native_datatype_spec.keyword operation ->
                advance st;
                let fact, source = fact_operand () in
                Some (operation, fact, source)
            | _ -> None) operations in
        let laws = match presentation with
          | Native_datatype_spec.Boolean _ ->
              bound (List.map (fun connective -> Native_datatype_spec.Connective connective)
                       Native_datatype_spec.connectives)
          | List _ -> bound (List.map (fun scan -> Native_datatype_spec.Scan scan) Native_datatype_spec.scans)
          | Option _ -> bound [Native_datatype_spec.Alternative]
          | Tuple _ -> [] in
        let presentation_source = Source.range st.source first.start (location st (st.consumed - 1)).stop in
        (* [target backend KIND]: the backends presenting it, each with the
           presentation's own keyword. *)
        let rec targets acc = match at_end st with
          | true -> List.rev acc
          | false ->
              let first = cursor st in
              expect st (Ident "target");
              let backend = match word_or_string_text (peek st) with
                | Some value -> advance st; value
                | _ -> wanted st "a backend identifier" in
              expect st (Ident keyword);
              let origin = Some (Source.range st.source first.start (location st (st.consumed - 1)).stop) in
              targets ({Native_datatype_spec.backend; origin} :: acc) in
        Native_mapping_spec.Datatype {name; source_type; presentation; laws; presentation_source; targets = targets []}
    | Some "arbitrary_precision" ->
        if context <> [] then refused context_range "native mapping: a natural presentation has no class context";
        let first = cursor st in
        advance st;
        (* [role fact] for each operation implemented natively, in role order. *)
        let roles = Native_natural_spec.roles in
        let laws = List.filter_map (fun role ->
            let keyword = Native_natural_spec.role_keyword role in
            match word_text (peek st) with
            | Some written when written = keyword ->
                advance st;
                let fact, source = fact_operand () in
                Some (role, fact, source)
            | _ -> None) roles in
        let presentation_source = Source.range st.source first.start (location st (st.consumed - 1)).stop in
        let rec targets acc = match at_end st with
          | true -> List.rev acc
          | false ->
              let first = cursor st in
              expect st (Ident "target");
              let backend = match word_or_string_text (peek st) with
                | Some value -> advance st; value
                | _ -> wanted st "a backend identifier" in
              expect st (Ident "arbitrary_precision");
              let origin = Some (Source.range st.source first.start (location st (st.consumed - 1)).stop) in
              targets ({Native_datatype_spec.backend; origin} :: acc) in
        Native_mapping_spec.Natural {name; source_type; laws; presentation_source; targets = targets []}
    | Some "array" ->
        if context <> [] then refused context_range "native mapping: an array presentation has no class context";
        let first = cursor st in
        advance st;
        let wrap = constant_operand () in
        (* [role fact] for each operation implemented natively, in role order. *)
        let laws = List.filter_map (fun role ->
            let keyword = Native_array_spec.role_keyword role in
            match word_text (peek st) with
            | Some written when written = keyword ->
                advance st;
                let fact, source = fact_operand () in
                Some (role, fact, source)
            | _ -> None) Native_array_spec.roles in
        let presentation_source = Source.range st.source first.start (location st (st.consumed - 1)).stop in
        let rec targets acc = match at_end st with
          | true -> List.rev acc
          | false ->
              let first = cursor st in
              expect st (Ident "target");
              let backend = match word_or_string_text (peek st) with
                | Some value -> advance st; value
                | _ -> wanted st "a backend identifier" in
              expect st (Ident "array");
              let origin = Some (Source.range st.source first.start (location st (st.consumed - 1)).stop) in
              targets ({Native_datatype_spec.backend; origin} :: acc) in
        Native_mapping_spec.Array {name; source_type; wrap; laws; presentation_source; targets = targets []}
    | Some "recursion" ->
        if context <> [] then refused context_range "native mapping: a recursion model has no class context";
        let first = cursor st in
        advance st;
        let relation = constant_operand () in
        (* [role fact] for each role in order; [results] names the nil and
           then the cons law. A branching model names its [settle] and
           [branch] laws instead. *)
        let kind = Native_recursion_spec.(match word_text (peek st) with
          | Some "settle" -> ["settle", [Settle]; "branch", [Branch]]
          | _ -> ["return", [Return]; "recur", [Recur]; "calls", [Calls]; "results", [Results_nil; Results_cons]]) in
        let laws = List.concat_map (fun (keyword, roles) ->
            expect st (Ident keyword);
            List.map (fun role ->
                let missing = at_end st || (match word_text (peek st) with
                    | Some next -> List.mem next ["return"; "recur"; "calls"; "results"; "bind"; "settle"; "branch"]
                    | None -> false) in
                if missing then malformed (cursor st) ("native mapping: " ^ keyword ^ " names "
                    ^ (if List.length roles = 1 then "its law" else "the nil and then the cons law"));
                let fact, source = fact_operand () in
                role, fact, source) roles) kind in
        let laws = match word_text (peek st) with
          | Some "bind" when List.exists (fun (keyword, _) -> keyword = "return") kind ->
              advance st;
              let fact, source = fact_operand () in
              laws @ [Native_recursion_spec.Bind, fact, source]
          | _ -> laws in
        let presentation_source = Source.range st.source first.start (location st (st.consumed - 1)).stop in
        if peek st <> Eof then wanted st "the end of the recursion model";
        Native_mapping_spec.Recursion {name; source_type; relation; laws; presentation_source}
    | _ ->
    expect st (Ident "unsigned_bitvector");
    let width = match symbol_text (peek st) with
      | Some "(" -> Native_mapping_spec.Term (parenthesised (of_type Syntax.nat_type))
      | _ -> Native_mapping_spec.Bits (bits ()) in
    let operation keyword expected = expect st (Ident keyword); parenthesised expected in
    let encode = operation "encode" (pfun source (of_type Syntax.nat_type)) in
    let decode = operation "decode" (pfun (of_type Syntax.nat_type) source) in
    let dictionaries = List.map (fun (variable, ty) ->
        make_variable (variable, to_type session (namer session (user_tyvars session ty [])) ty)) context in
    expect st (Ident "model");
    let model, model_source = fact_operand () in
    let evaluation = match word_text (peek st) with
      | Some "evaluation" -> advance st; Some (fact_operand ())
      | _ -> None in
    expect st (Ident "certificate");
    let certificate, certificate_source = fact_operand () in
    (* [target backend unsigned c₁ c₂ …]: the containers a backend may use,
       in ascending order; the logical width chooses among them. *)
    let rec requests acc = match at_end st with
      | true -> List.rev acc
      | false ->
          let first = cursor st in
          expect st (Ident "target");
          let backend = match word_or_string_text (peek st) with
            | Some value -> advance st; value
            | _ -> wanted st "a backend identifier" in
          expect st (Ident "unsigned");
          let rec containers acc = match digits () with
            | Some _ -> let value = bits () in containers (value :: acc)
            | None -> List.rev acc in
          let containers = match containers [] with [] -> [bits ()] | containers -> containers in
          let origin = Some (Source.range st.source first.start (location st (st.consumed - 1)).stop) in
          requests ({Native_mapping_spec.backend; containers; origin} :: acc) in
    let requests = requests [] in
    Native_mapping_spec.Unsigned {name; source_type; dictionaries; width; encode; decode; model; model_source;
     evaluation; certificate; certificate_source; requests})

let read_codata session ?lexed ?scope ?(on_members = ignore) text =
  let st = state_of session ?lexed ?scope ~documentation:true text in
  diagnose st (fun () ->
    expect st (Ident "codata");
    let id = Namespace.qualify st.scope (name st) in
    let rec parameters acc = match word_text (peek st), undotted_name (peek st) with
      | Some "where", _ -> advance st; List.rev acc
      | _, Some p -> advance st; parameters (p :: acc)
      | _ -> wanted st "type parameters followed by “where”" in
    let parameters = parameters [] in
    let canonical = Ident.to_string id in
    let params = List.map (fun p -> Utv p) parameters in
    st.declaring_type <- [ (canonical, params) ];
    let rec contains_self = function
      | Ptycon (c, arguments) -> c = canonical || List.exists contains_self arguments
      | Utv _ | Stv _ -> false in
    let rec fresh_live name = if List.mem name parameters then fresh_live (name ^ "'") else name in
    let live = fresh_live "__codata_live" in
    (* An observation's type, written at [written]. *)
    let rec abstract_self written = function
      | Ptycon (c, _) when c = canonical -> Utv live
      | Ptycon ("fun", [domain;range]) ->
          if contains_self domain then
            refused written "codata: recursive occurrences in observation argument types are not strictly positive";
          Ptycon ("fun",[domain;abstract_self written range])
      | Ptycon (c,arguments) -> Ptycon (c,List.map (abstract_self written) arguments)
      | (Utv _ | Stv _ as ty) -> ty in
    let rec result written domains ty = match resolve session ty with
      | Ptycon (c, _) when c = canonical -> Codata_spec.Recursive (List.rev domains)
      | Ptycon ("fun", [domain;range]) when contains_self range ->
          if contains_self domain then
            refused written "codata: recursive occurrences in observation argument types are not strictly positive";
          result written (to_type session (namer session parameters) domain :: domains) range
      | ty when contains_self ty ->
          let body = to_type session (namer session (live :: parameters)) (abstract_self written ty) in
          let body = List.fold_left (fun body domain -> Syntax.make_function_type (domain,body)) body domains in
          Codata_spec.Nested {parameter=make_type_variable live;body}
      | ty when domains = [] -> Codata_spec.Value (to_type session (namer session parameters) ty)
      | Utv _ | Stv _ | Ptycon _ -> assert false in
    let rec observations acc = match at_end st with
      | true -> List.rev acc
      | false ->
          member st (fun written -> {kind = Constant; name = Namespace.qualify st.scope (Ident.of_string written)});
          let field = Namespace.qualify st.scope (name st) in
          st.declaring_member <- Some ("observation " ^ Ident.basename field);
          expect st (Sym ":");
          let written = take_until session st [Sym ",";Ident "and";Sym "|"] in
          let ty = type_fragment session st Math_syntax.Type written in
          let observation = {Codata_spec.name=field;result=result written [] ty} in
          let acc = observation :: acc in
          if field_separator st "codata observations" then observations acc
          else (expect st Eof; List.rev acc) in
    let observations = observations [] in
    on_members (members st);
    {Codata_spec.name=id;parameters;observations})

(** [codata T α = C₁ … | C₂ …]: codata with constructors, each field a
    type or the codata itself at its declared parameters. *)
let read_codata_view session ?lexed ?scope ?(on_members = ignore) text =
  let st = state_of session ?lexed ?scope ~documentation:true text in
  diagnose st (fun () ->
      let id, parameters = read_type_header "codata" st in
      let canonical = Ident.to_string id in
      let params = List.map (fun p -> Utv p) parameters in
      st.declaring_type <- [ (canonical, params) ];
      let rec contains_self = function
        | Ptycon (c, args) -> c = canonical || List.exists contains_self args
        | Utv _ | Stv _ -> false in
      (* A field's type, read from the token at [first]. *)
      let field first ty =
        match resolve session ty with
        | Ptycon (c, _) when c = canonical -> Codata_spec.Self
        | ty when contains_self ty ->
            refused (read_since st first)
              ("codata: a constructor's field may hold " ^ canonical ^ " only directly, not inside another type")
        | (Utv _ | Stv _ | Ptycon _ as ty) -> Codata_spec.Field (to_type session (namer session parameters) ty) in
      let rec alternatives acc =
        member st (fun written -> {kind = Constant; name = Namespace.qualify st.scope (Ident.of_string written)});
        let constructor = Namespace.qualify st.scope (name st) in
        st.declaring_member <- Some ("constructor " ^ Ident.basename constructor);
        let rec fields acc =
          if at_end st || peek st = Sym "|" then List.rev acc
          else
            let first = st.consumed in
            fields (field first (parse_tyatom session st) :: acc) in
        let acc = { Codata_spec.constructor; fields = fields [] } :: acc in
        if another_alternative st "“|” between constructors" then alternatives acc else List.rev acc in
      let alternatives = alternatives [] in
      on_members (members st);
      { Codata_spec.name = id; parameters; alternatives })

(** [structure point α = x : α, y : α], a record: the datatype of one
    constructor whose fields are all named, [mk_point] unless a name for
    it is written after [=], as in [structure interval α = Interval left :
    α, right : α], and ending in a [deriving] clause if it has one. The
    structure's own name is never put in scope, so a field mentioning it
    is an unknown type constructor: a structure cannot be recursive, and
    says so in the ordinary way. *)
let read_structure session ?lexed ?scope ?(on_members = ignore) text =
  let st = state_of session ?lexed ?scope ~documentation:true text in
  diagnose st (fun () ->
      let first = st.consumed in
      let id, parameters = read_type_header "structure" st in
      (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
      let constructor = (match ahead st 2 with
        | [ Ident _; second ] when second <> Sym ":" ->
            member st (fun written -> {kind = Constant; name = Namespace.qualify st.scope (Ident.of_string written)});
            Namespace.qualify st.scope (name st)
        | _ -> Generated_name.sibling "mk" id) [@warning "-4"] in
      let rec fields acc = match at_end st || word_text (peek st) = Some "deriving" with
        | true -> List.rev acc
        | false ->
            member st (fun written -> {kind = Constant; name = Namespace.qualify st.scope (Ident.of_string written)});
            let field = Namespace.qualify st.scope (name st) in
            expect st (Sym ":");
            let ty = to_type session (namer session parameters)
                (type_fragment session st Math_syntax.Type (take_until session st [ Sym ","; Ident "and"; Sym "|"; Ident "deriving" ])) in
            let acc = { Structure_spec.name = field; ty } :: acc in
            if field_separator st "structure fields" then fields acc else List.rev acc in
      let fields = fields [] in
      checked (read_since st first) (fun () -> Structure_spec.check { Structure_spec.name = id; parameters; fields });
      on_members (members st);
      let deriving = deriving_clause st id in
      let spec = { Datatype_spec.parameters;
                   sorts = [ { name = id; constructors = [ { name = constructor;
                                                             arguments = List.map (fun (field : Structure_spec.field) ->
                                                                 Datatype_spec.Field field.ty) fields } ] } ] } in
      spec, [ List.map (fun (field : Structure_spec.field) -> Some field.name) fields ], deriving)
