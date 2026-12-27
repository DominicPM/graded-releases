[@@@warning "+4"]

open Kernel
open Parse_types
open Parse_session
open Parse_inference
open Parse_terms
open Parse_statements
open Parse_datatypes

(** {2 Classes} *)

(** A class is resolved like any other declared name, but against the
    registry rather than the signature: a class is a type constructor and
    its operations are constants, and what the registry adds is which
    constants belong to it and in what order an instance must bind them. *)
let class_named session st =
  let id = written_class session st in
  (id, Class_registry.type_class session.classes id)

(** Every operation an instance must bind, superclasses first, paired with
    the constant that projects it. A superclass is bound under the name of
    the class it is, not of the coercion it becomes. *)
let class_operations (class_ : Class_registry.t) =
  class_.superclasses @ List.map (fun method_ -> (method_, method_)) class_.methods

(** The type an operation's value must have at a head type, read off the
    declared constant rather than stored: the constant's first argument is
    the dictionary it projects from, so matching that against the class at
    the head carries the rest of the type with it. *)
let operation_type session (class_ : Class_registry.t) head constant =
  let dictionary, result = Syntax.destruct_function_type (constant_type session.signature (Ident.to_string constant)) in
  let target = substitute_types [ (head, to_type_variable class_.parameter) ] class_.ty in
  substitute_types (Syntax.type_match dictionary target []) result

(** [class preorder α ⇒ order α where top : α satisfying law: φ],
    with optional context, methods and laws in that order; [where] is
    required. Methods are separated by commas, as a structure's fields
    are, and so are laws.

    A law is written of the class's own operations, which cannot yet be
    constants: the class type they project from is the one these very laws
    carve out. They are bound as variables named by each operation's
    basename — a superclass under its own name — and the package abstracts
    them again once the type exists. A law's other free variables are
    universally quantified, as a rule's are. *)
let read_class session ?lexed ?scope ?(on_members = ignore) text =
  let st = state_of session ?lexed ?scope ~documentation:true text in
  st.coherent_parents <- true;
  diagnose st (fun () ->
      let first = st.consumed in
      expect st (Ident "class");
      (* A superclass is written as a constraint on the class's own
         parameter, which is what it is: a subclass is a class whose
         dictionary carries one. *)
      let context_first = st.consumed in
      let constraints = read_class_context session st [ Ident "where" ] in
      let context = read_since st context_first in
      let id = Namespace.qualify st.scope (name st) in
      let parameter = match undotted_name (peek st) with
        | Some p -> advance st; p
        | None -> malformed (cursor st) "a class takes exactly one type parameter" in
      let superclasses = List.map (fun (class_, variable) : Type_class_spec.superclass ->
          if variable <> parameter then
            malformed context ("write " ^ parameter ^ " after the superclass " ^ Ident.to_string class_);
          let registered = Class_registry.type_class session.classes class_ in
          { Type_class_spec.name = class_;
            ty = substitute_types [ (make_type_variable parameter, to_type_variable registered.Class_registry.parameter) ] registered.ty })
          constraints in
      expect st (Ident "where");
      let methods =
        if peek st = Ident "satisfying" || peek st = Eof then []
        else (
          let rec more acc =
            member st (fun written -> {kind = Constant; name = Namespace.qualify st.scope (Ident.of_string written)});
            let method_ = Namespace.qualify st.scope (name st) in
            expect st (Sym ":");
            let ty = to_type session (namer session [ parameter ])
                (type_fragment session st Math_syntax.Type (take_until session st [ Sym ","; Ident "and"; Sym "|"; Ident "satisfying" ])) in
            let acc = { Type_class_spec.name = method_; ty } :: acc in
            if field_separator st "class methods" then more acc
            else List.rev acc in
          more []) in
      let operations =
        List.map (fun (s : Type_class_spec.superclass) -> (Ident.basename s.name, s.ty)) superclasses
        @ List.map (fun (m : Type_class_spec.method_) -> (Ident.basename m.name, m.ty)) methods in
      let laws =
        if peek st <> Ident "satisfying" then []
        else (
          advance st;
          let fixed = List.map make_variable operations in
          (* A comma may also be notation's own, as in [ADD d, n, #i]: it
             separates laws only where the next law's name and colon, or
             a pragma, follow it. Where no notation spells a bar, a bar
             ends the law for {!field_separator} to report. *)
          let bars = Notation.is_literal (Notation.in_scope st.scope session.notation) "|" in
          (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
          let law_head i = (match token_at st i, token_at st (i + 1) with
            | Ident _, Sym ":" -> true
            | _ -> Pragma.starts st.lexed.tokens i) [@warning "-4"] in
          let law_end ~arms i =
            let token = token_at st i in
            match symbol_text token, word_text token with
            | Some ",", _ -> law_head (i + 1)
            | _, Some "and" -> true
            | Some "|", _ -> not (bars || arms)
            | _ -> false in
          let rec more acc =
            member st (fun written -> {kind = Fact; name = Ident.make (Ident.components id @ [written])});
            let law = name st in
            if List.length (Ident.components law) <> 1 then
              malformed (previous st) "a law's name must be unqualified";
            expect st (Sym ":");
            st.frees <- [];
            st.bound <- List.map (fun (variable, ty) -> (variable, of_type ty)) operations;
            let body = term_fragment session st ~expected:(Ptycon ("prop", [])) (take_to session st law_end) in
            let statement =
              Statement.conclusion (Statement.make ~fixed (to_term session ~state:st (namer session [ parameter ]) body)) in
            let acc = { Type_class_spec.name = law; statement } :: acc in
            if field_separator st "class laws" then more acc
            else List.rev acc in
          more []) in
      expect st Eof;
      let presentation = { Type_class_spec.name = id; parameter; superclasses; methods; laws } in
      checked (read_since st first) (fun () -> Type_class_spec.check presentation);
      on_members (members st);
      presentation)

let read_instance_header session ?scope text =
  let st = state_of session ?scope text in
  diagnose st (fun () ->
      expect st (Ident "instance");
      (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
      (match ahead st 2 with
       | Sym "(" :: Ident "at" :: _ ->
           while peek st <> Sym ")" && peek st <> Eof do advance st done;
           expect st (Sym ")")
       | _ -> ()) [@warning "-4"];
      let constraints = read_class_context session st [] in
      let context = List.map (fun (class_, variable) -> dictionary_binding variable class_) constraints in
      let type_class, registered = class_named session st in
      let head_first = st.consumed in
      let head_syntax = type_fragment session st Math_syntax.Type_atom (take_type_atom session st) in
      let head_range = read_since st head_first in
      let names = namer session (user_tyvars session head_syntax []) in
      let head = to_type session names head_syntax in
      expect st Eof;
      let name = checked head_range (fun () ->
          Instance_spec.default_name st.scope ~type_class ~head ~context:(List.map fst constraints)) in
      { instance_name = name;
        instance_class = type_class; instance_head = head;
        instance_context = List.map (fun (name, ty) -> make_variable (name, to_type session names ty)) context;
        instance_operations = List.map (fun (operation, projection) ->
            {operation; ty = operation_type session registered head projection;
             superclass = List.mem_assoc operation registered.superclasses}) (class_operations registered) })

let read_subtype session ?lexed ?scope text =
  let st = state_of session ?lexed ?scope text in
  diagnose st (fun () ->
      let id, parameters = read_type_header "type" st in
      expect st (Sym "{");
      let variable = name st in
      if List.length (Ident.components variable) <> 1 then
        malformed (previous st) "a comprehension binder must be an unqualified variable";
      let variable = Ident.basename variable in
      expect st (Sym ":");
      let host = type_fragment session st Math_syntax.Type (take_until session st [Sym "|"]) in
      expect st (Sym "|");
      st.bound <- [variable, host];
      let body = term_fragment session st ~expected:(Ptycon ("prop", [])) (take_until session st [Sym "}"]) in
      expect st (Sym "}");
      expect st (Ident "via");
      let representation = Namespace.qualify st.scope (name st) in
      expect st Eof;
      let predicate = to_term session ~state:st (namer session parameters) (Pabs (Pvar (variable, host), body)) in
      Subtype_spec.{name = id; representation; parameters; predicate})

(** [quotient (at grade I) Q α = τ / R via q].  The relation is read at
    type [τ → τ → prop] with nothing bound, so a variable written in it
    stays free for the package to reject by name. *)
let read_quotient session ?scope text =
  let st = state_of session ?scope text in
  diagnose st (fun () ->
      expect st (Ident "quotient");
      (* The grade clause is read by the command splitter, which needs the
         bound before the proof runs; here it is consumed and discarded. *)
      (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
      (match ahead st 2 with
       | Sym "(" :: Ident "at" :: _ ->
           while peek st <> Sym ")" && peek st <> Eof do advance st done;
           expect st (Sym ")")
       | _ -> ()) [@warning "-4"];
      let id = Namespace.qualify st.scope (name st) in
      let rec parameters acc =
        match undotted_name (peek st), symbol_text (peek st) with
        | Some p, _ -> advance st; parameters (p :: acc)
        | None, Some "=" -> advance st; List.rev acc
        | None, _ -> wanted st "type parameters followed by “=”" in
      let parameters = parameters [] in
      let host = type_fragment session st Math_syntax.Type (take_until session st [Sym "/"]) in
      expect st (Sym "/");
      let prop = Ptycon ("prop", []) in
      let relation = term_fragment session st ~expected:(pfun host (pfun host prop)) (take_until session st [Ident "via"]) in
      expect st (Ident "via");
      let projection = Namespace.qualify st.scope (name st) in
      expect st Eof;
      let relation = to_term session ~state:st (namer session parameters) relation in
      Quotient_spec.{name = id; projection; parameters; relation})

type marks = { simp : bool; oracle : bool }

(* After a function's name, [[simp del]] keeps a fun's equations out of the
   simplifier, and [[oracle]] declares a def an untrusted oracle; nothing
   else takes an attribute list there, and a [def]'s equation never joins
   the simplifier in the first place. *)
let read_marks st ~keyword =
  if peek st <> Sym "[" then { simp = true; oracle = false }
  else if keyword = "def" then (
    advance st;
    (match word_text (peek st) with
     | Some "oracle" -> advance st
     | _ -> malformed (cursor st) "a def takes only the attribute [oracle], which declares it an untrusted oracle");
    expect st (Sym "]");
    { simp = true; oracle = true })
  else if keyword <> "fun" then
    malformed (cursor st) (keyword ^ " takes no attributes: only a fun's equations join the simplifier, and [simp del] after a fun's name keeps them out")
  else (
    advance st;
    (match word_text (peek st) with
     | Some "simp" -> advance st
     | _ -> malformed (cursor st) "a fun takes only the attribute [simp del], which keeps its equations out of the simplifier");
    (match word_text (peek st) with
     | Some "del" -> advance st
     | _ -> malformed (cursor st) "a fun's equations join the simplifier already; [simp del] is what keeps them out");
    expect st (Sym "]");
    { simp = false; oracle = false })

(* A locale fixes its own types' classes in its header, where every
   operation shares them. An operation's own type variable is quantified by
   that operation, and its constraint is the operation's to state: its
   dictionaries lead the operation's arguments, as they do outside a locale. *)
let own_constraints range fixed constraints =
  let fixed_types = List.concat_map Kernel.term_type_variables fixed in
  List.iter (fun (class_, variable) ->
      if List.exists (fun ty -> Syntax.destruct_type_variable ty = variable) fixed_types then
        refused range (Printf.sprintf "%s is a type of the locale: constrain it to %s in the locale header"
                    variable (Ident.to_string class_))) constraints

(* Functions defined together follow the first header, each after [and]
   with its own name and type and sharing the first's context; the
   equations of all of them follow one [where], each clause defining the
   function it applies. *)
let read_definitions session ?lexed ?scope ?(fixed = []) ?(termination = false) ?(partial = false) ?(single = false) ?on_members
    ~keyword text =
  let st = state_of session ?lexed ?scope ~avoid:fixed ~documentation:(Option.is_some on_members) text in
  diagnose st (fun () ->
      if partial then expect st (Ident "partial");
      let introduced = cursor st in
      expect st (Ident keyword);
      (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
      if termination then (
        match ahead st 2 with
        | Sym "(" :: Ident "at" :: _ ->
            while peek st <> Sym ")" && peek st <> Eof do advance st done;
            expect st (Sym ")")
        | _ -> ()) [@warning "-4"];
      (* A word of notation in scope reads as that notation wherever it is
         written, so the equations could never mention the function. *)
      let function_name () =
        (match word_text (peek st) with
         | Some word when Notation.is_literal (Notation.in_scope st.scope session.notation) word ->
             malformed (cursor st) (Printf.sprintf "%s: %s is a word of notation in scope and cannot name a definition" keyword word)
         | _ -> ());
        let written = name st in
        written, previous st in
      let written, named = function_name () in
      let marks = read_marks st ~keyword:(if partial then "partial " ^ keyword else keyword) in
      let id = Namespace.qualify st.scope written in
      expect st (Sym ":");
      let context_first = st.consumed in
      let constraints = read_class_context session st [ Ident "where" ] in
      own_constraints (read_since st context_first) fixed constraints;
      let inherited = List.map (fun v ->
          if not (Signature.admits_term session.signature v) then
            invalid_arg "Parser: a fixed parameter belongs to a different signature";
          let name, ty = Syntax.destruct_variable v in name, of_type ty) fixed in
      let context = List.map (fun (class_, variable) -> dictionary_binding variable class_) constraints @ inherited in
      let header_ty () = type_fragment session st Math_syntax.Type (take_until session st [Ident "where"; Ident "default"; Ident "and"; Sym ")"]) in
      let signature = header_ty () in
      declare_defaults session id signature (read_defaults session st);
      (* Where each function is named, by its canonical name. *)
      let names = ref [Ident.to_string id, named] in
      let rec others acc =
        if peek st <> Ident "and" then List.rev acc
        else (
          advance st;
          if keyword <> "fun" then
            refused (previous st) (keyword ^ " defines one constant; functions defined together are introduced with fun … and …");
          if single then refused (previous st) (keyword ^ " defines one constant here");
          member st (fun written -> {kind = Constant; name = Namespace.qualify st.scope (Ident.of_string written)});
          let written, named = function_name () in
          if peek st = Sym "[" then
            malformed (cursor st) "[simp del] is written once, after the first function's name, for all the functions defined together";
          let id = Namespace.qualify st.scope written in
          if List.exists (fun (_, other, _) -> Ident.to_string other = Ident.to_string id) acc then
            refused named ("the function " ^ Ident.to_string written ^ " is declared more than once");
          names := (Ident.to_string id, named) :: !names;
          expect st (Sym ":");
          let signature = header_ty () in
          declare_defaults session id signature (read_defaults session st);
          others ((written, id, signature) :: acc)) in
      let headers = others [ (written, id, signature) ] in
      let named id = List.assoc (Ident.to_string id) !names in
      expect st (Ident "where");
      (* Only a header documents a member; the equations that follow are read
         with none left to claim. *)
      Option.iter (fun on_members -> on_members (members st)) on_members;
      st.defining <- List.map (fun (written, id, signature) ->
          let canonical = Ident.to_string id in
          ([Ident.to_string written; canonical; Ident.basename id], canonical, signature, context)) headers;
      let read_clause () =
        (* Clause variables have independent inference environments; the
           function signature is shared by all clauses and recursive calls.
           The context is not a clause variable: every clause takes the
           same dictionaries, under the same names, which is what lets a
           constraint in the body resolve to one. *)
        st.frees <- context;
        st.bound <- inherited;
        let left = take_until session st [Sym "="] in
        let lhs = term_fragment session st ~lhs:true left in
        st.bound <- st.frees @ inherited;
        expect st (Sym "=");
        let rhs = parse_term session st ~expected:(pretype_of lhs) ~rest:(clauses_rest session st) () in
        pcomb session (pcomb session (pconst session ~range:(cursor st) "=") lhs) rhs, left in
      (* A function is called at the type of its header. When a clause fails
         to elaborate, it is read again with each recursive reference at an
         instance of the function's type of its own, to find out whether
         the failure is a call at another instance, polymorphic recursion,
         which no definition principle justifies: one function is defined
         at one type, so the family of instances a call needs cannot be
         specified. The function on the left of the equation is the one
         being defined, at the type of its header; a call on the right
         that cannot be at that type is named. Any other failure is the
         first reading's. *)
      let clause () =
        let start = st.consumed in
        let generic = List.exists (fun (_, _, ty, dictionaries) ->
            dictionaries = [] && user_tyvars session ty [] <> []) st.defining in
        try read_clause () with Rejected failure when generic ->
          st.consumed <- start;
          st.recursive_calls <- Some [];
          let probed = Fun.protect ~finally:(fun () -> st.recursive_calls <- None) (fun () ->
              match read_clause () with
              | _, left -> Some (left, Option.value st.recursive_calls ~default:[])
              | exception Rejected _ -> None) in
          let declared_at (_, declared, instance, _) = unifies session instance declared in
          let polymorphic = match probed with
            | None -> None
            | Some (left, calls) ->
                let defined, called = List.partition (fun (_, _, _, (range : Source.range)) ->
                    left.start <= range.start && range.stop <= left.stop) (List.rev calls) in
                if List.for_all declared_at defined then List.find_opt (fun call -> not (declared_at call)) called else None in
          match polymorphic with
          | Some (canonical, declared, instance, range) ->
              let show ty = show_pretype session (resolve session ty) in
              raise (Rejected (Diagnostic.error ~code:Diagnostic.Elaboration_type ~phase:Diagnostic.Elaboration range
                (Printf.sprintf "polymorphic recursion is not supported: %s is declared at %s but called here at %s; a recursive call is at the type of the header"
                   (Ident.basename (Ident.of_string canonical)) (show declared) (show instance))))
          | None -> raise (Rejected failure) in
      let rec clauses acc =
        let acc = clause () :: acc in
        if another_alternative st "“|” between function clauses" then clauses acc else List.rev acc in
      let clauses, sides = List.split (clauses []) in
      let used = List.fold_left (fun acc pt -> preterm_tyvars session pt acc)
          (List.fold_left (fun acc (_, _, signature) -> user_tyvars session signature acc) [] headers) clauses in
      let name = namer session used in
      let equations = List.map (to_term session ~state:st name) clauses in
      let undefined = match headers with
        | [ _ ] -> "the equations must define the function in the header"
        | _ -> "the equations must define the functions in the header" in
      (* Each clause defines the function it applies. *)
      let head (equation, left) = match Syntax.strip_applications (Syntax.left_side equation) with
        | head, _ when Kernel.is_variable head -> fst (Syntax.destruct_variable head)
        | _ -> refused left undefined in
      let sided = List.combine equations sides in
      (* An equation for a function the header does not declare is the
         mistake to report, before any declared function is found to lack
         equations of its own. *)
      let declared = List.map (fun (_, id, _) -> Ident.to_string id) headers in
      Option.iter (fun (_, left) -> refused left undefined)
        (List.find_opt (fun equation -> not (List.mem (head equation) declared)) sided);
      let specs = List.map (fun (written, id, signature) ->
          let own = List.filter_map (fun ((equation, _) as sided) ->
              if head sided = Ident.to_string id then Some equation else None) sided in
          if own = [] then refused (named id) ("no equation defines " ^ Ident.to_string written);
          let spec = checked (named id) (fun () -> Definition_spec.of_equations (Syntax.make_conjunctions own)) in
          (* The header states what the function does with its own
             arguments; the dictionaries its context asks for lead them,
             and the equations take those too, so the type to compare
             against is the one the context builds rather than the one
             that was written. *)
          let declared = List.fold_right (fun (_, dictionary) rest -> pfun dictionary rest) context signature in
          if spec.name <> id || not (Kernel.type_equal spec.signature (to_type session name declared)) then
            refused (named id) "the equations must define the function in the header";
          (* Which command introduces a constant is decided by its
             equations, not by whether it happens to recurse: matching on
             a constructor is what makes the equations compute, and
             computing is what earns a place in the simpset. A simple
             equation is a definition, and unfolding one is the reader's
             decision to make where they need it. *)
          let patterned = List.exists (fun (clause : Definition_spec.clause) ->
              List.exists (function Definition_spec.Constructor _ -> true | Variable _ -> false)
                clause.arguments) spec.clauses in
          if keyword = "def" && (patterned || List.length spec.clauses <> 1) then
            refused introduced "a definition matching on a constructor is introduced with fun, not def";
          if keyword = "fun" && not patterned && not termination && not partial then
            refused introduced "a definition without constructor patterns is introduced with def, not fun";
          { spec with context = List.map fst constraints }) headers in
      if List.length (List.concat_map (fun (spec : Definition_spec.t) -> spec.clauses) specs) <> List.length equations then
        refused (Source.range st.source (List.hd sides).start (List.nth sides (List.length sides - 1)).stop) undefined;
      specs, marks)

let read_definition session ?lexed ?scope ?fixed ?termination ?partial ~keyword text =
  match read_definitions session ?lexed ?scope ?fixed ?termination ?partial ~single:true ~keyword text with
  | [ spec ], marks -> spec, marks
  | _ -> Internal_error.violated "a single definition read several constants"

let read_cofun session ?lexed ?scope text =
  let st = state_of session ?lexed ?scope text in
  diagnose st (fun () ->
    expect st (Ident "cofun");
    (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
    (match ahead st 2 with
     | Sym "(" :: Ident "at" :: _ ->
         while peek st <> Sym ")" && peek st <> Eof do advance st done;
         expect st (Sym ")")
     | _ -> ()) [@warning "-4"];
    let written = name st in
    let id = Namespace.qualify st.scope written in
    expect st (Sym ":");
    let signature = parse_ty session st in
    expect st (Ident "where");
    let canonical = Ident.to_string id in
    st.defining <- [ ([Ident.to_string written;canonical;Ident.basename id], canonical, signature, []) ];
    (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
    let rec spine args (tree : Math_syntax.term) = (match tree.node with
      | Notated (_,_,inner) -> spine args inner
      | Application (f,x) -> spine (x :: args) f
      | _ -> tree,args) [@warning "-4"] in
    let rec patterns ty = function
      | [] -> [],ty
      | pattern :: rest ->
          let domain = fresh session () and range = fresh session () in
          unify session ty (pfun domain range);
          let pattern = elaborate_pattern session st domain pattern in
          let rest,result = patterns range rest in pattern :: rest,result in
    (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
    let declared (head : Math_syntax.term) = (match head.node with
      | Name name -> List.mem (Ident.to_string name) [Ident.to_string written;canonical;Ident.basename id]
      | _ -> false) [@warning "-4"] in
    (* An equation either observes the function, [view (f x) = …], or, in
       constructor form, says what the function is, [f x = More …]. *)
    let parse_lhs range =
      (* The category asked for fixes which kind of tree comes back. *)
      select session st ~range ~equal:(=) ((function
        | Math_syntax.Term_tree tree ->
            let observer,args = spine [] tree in
            let names = namer session (user_tyvars session signature []) in
            if declared observer then
              let inputs,result = patterns signature args in
              ((None,inputs,[],result),
               (None,List.map (to_pattern session ~lenient:true ~state:st names) inputs,to_type session names result))
            else
            let value,indices = match args with
              | value :: indices -> value,indices
              | [] -> malformed tree.range "cofun: expected an observation of the function" in
            let head,args = spine [] value in
            if not (declared head) then
              refused head.range "cofun: each equation must observe the function declared in its header";
            let inputs,result = patterns signature args in
            let observer = elaborate_term session st observer in
            let observed = pcomb session observer (Pvar ("_copattern_result",result)) in
            let indices,result = patterns (pretype_of observed) indices in
            ((Some observer,inputs,indices,result),
             (Some (to_term session ~lenient:true ~state:st names observer),
              List.map (to_pattern session ~lenient:true ~state:st names) (inputs @ indices),to_type session names result))
        | Math_syntax.Type_tree _ -> Internal_error.violated "a term category parsed as a type"))
      (syntax session st Math_syntax.Term range) in
    let rec clauses acc =
      st.frees <- []; st.bound <- [];
      let observer,inputs,indices,result = parse_lhs (take_until session st [Sym "=";Ident "when"]) in
      st.bound <- List.concat_map (pattern_bindings session) (inputs @ indices);
      let guard = if peek st = Ident "when" then (
        advance st;
        let guard = term_fragment session st (take_until session st [Sym "="]) in
        check_boolean session (pretype_of guard);
        Some guard) else None in
      expect st (Sym "=");
      let rhs = parse_term session st ~expected:result ~rest:(clauses_rest session st) () in
      let acc = (observer,inputs,indices,guard,rhs) :: acc in
      if another_alternative st "“|” between observation clauses" then clauses acc else List.rev acc in
    let clauses = clauses [] in
    let used = List.fold_left (fun used (observer,inputs,indices,guard,right) ->
        List.fold_left (fun used term -> preterm_tyvars session term used)
          (preterm_tyvars session right (Option.fold ~none:used ~some:(fun observer -> preterm_tyvars session observer used) observer))
          (List.concat_map pattern_terms (inputs @ indices) @ Option.to_list guard))
        (user_tyvars session signature []) clauses in
    let names = namer session used in
    let signature = to_type session names signature in
    let function_ = make_variable (canonical,signature) in
    {Corec_spec.name=id;signature;
     clauses=List.map (fun (observer,inputs,indices,guard,right) ->
       let inputs = List.map (to_pattern session ~state:st names) inputs in
       let indices = List.map (to_pattern session ~state:st names) indices in
       let representative pattern = Definition_spec.pattern_term (Match_spec.representative pattern) in
       let value = Syntax.make_applications (function_,List.map representative inputs) in
       let left = match observer with
         | Some observer -> Syntax.make_applications (to_term session ~state:st names observer,value :: List.map representative indices)
         | None -> value in
       {Corec_spec.left;
        right=to_term session ~state:st names right;patterns=inputs @ indices;
        guard=Option.map (to_term session ~state:st names) guard}) clauses})

let read_match_definition session ?lexed ?scope ?(fixed = []) ?(termination = false) ?(partial = false) text =
  let st = state_of session ?lexed ?scope ~avoid:fixed text in
  diagnose st (fun () ->
      if partial then expect st (Ident "partial");
      expect st (Ident "fun");
      (if termination then
         (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
         (match ahead st 2 with
         | Sym "(" :: Ident "at" :: _ ->
             while peek st <> Sym ")" && peek st <> Eof do
               advance st
             done;
             expect st (Sym ")")
         | _ -> ()) [@warning "-4"]);
      let written = name st in
      let simp = (read_marks st ~keyword:(if partial then "partial fun" else "fun")).simp in
      let id = Namespace.qualify st.scope written in
      expect st (Sym ":");
      let context_first = st.consumed in
      let constraints = read_class_context session st [ Ident "where" ] in
      own_constraints (read_since st context_first) fixed constraints;
      let inherited =
        List.map
          (fun v ->
            let n, t = Syntax.destruct_variable v in
            (n, of_type t))
          fixed
      in
      let context = List.map (fun (c, v) -> dictionary_binding v c) constraints @ inherited in
      let signature = type_fragment session st Math_syntax.Type (take_until session st [Ident "where"; Ident "default"; Ident "and"; Sym ")"]) in
      if peek st = Ident "and" then
        refused (cursor st) "functions defined together match constructors only, without guards, alternatives, aliases or literals";
      declare_defaults session id signature (read_defaults session st);
      expect st (Ident "where");
      let canonical = Ident.to_string id in
      st.defining <-
        [ ([ Ident.to_string written; canonical; Ident.basename id ], canonical, signature, context) ];
      let parse_lhs range =
        select session st ~range
          ~equal:(fun (ps, t) (qs, u) -> List.equal Match_spec.equal ps qs && Kernel.type_equal t u)
          (* The category asked for fixes which kind of tree comes back. *)
          ((function
            | Math_syntax.Term_tree tree ->
                let rec spine args (tm : Math_syntax.term) =
                  (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
                  (match tm.node with
                  | Notated (_, _, tm) -> spine args tm
                  | Application (f, x) -> spine (x :: args) f
                  | _ -> (tm, args)) [@warning "-4"]
                in
                let head, args = spine [] tree in
                (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
                (match head.node with
                | Name n
                  when List.mem (Ident.to_string n) [ Ident.to_string written; canonical; Ident.basename id ]
                  ->
                    ()
                | _ -> refused head.range "the left side must apply the function in the header") [@warning "-4"];
                let rec patterns ty = function
                  | [] -> ([], ty)
                  | p :: ps ->
                      let a = fresh session () and b = fresh session () in
                      unify session ty (pfun a b);
                      let p = elaborate_pattern session st a p in
                      let ps, result = patterns b ps in
                      (p :: ps, result)
                in
                let ps, result = patterns signature args in
                let name = namer session (user_tyvars session signature []) in
                ((ps, result), (List.map (to_pattern session ~lenient:true ~state:st name) ps, to_type session name result))
            | Math_syntax.Type_tree _ -> Internal_error.violated "a term category parsed as a type"))
          (syntax session st Math_syntax.Term range)
      in
      let rec clauses acc =
        st.frees <- [];
        st.bound <- context;
        let lhs = take_until session st [ Sym "="; Ident "when" ] in
        let ps, result = parse_lhs lhs in
        st.bound <- List.concat_map (pattern_bindings session) ps @ context;
        let guard =
          if peek st = Ident "when" then (
            advance st;
            let guard_range=take_until session st [ Sym "=" ] in
            let g = term_fragment session st guard_range in
            check_boolean session (pretype_of g);
            Some g)
          else None
        in
        expect st (Sym "=");
        let body = parse_term session st ~expected:result ~rest:(clauses_rest session st) () in
        let ps = List.map (fun (n, t) -> PPvariable (Pvar (n, t))) context @ ps in
        let acc = (ps, guard, body) :: acc in
        if another_alternative st "a bar between function clauses" then clauses acc else List.rev acc
      in
      let clauses = clauses [] in
      let used =
        List.fold_left
          (fun used (ps, g, b) ->
            List.fold_left
              (fun used t -> preterm_tyvars session t used)
              (preterm_tyvars session b used)
              (List.concat_map pattern_terms ps @ Option.to_list g))
          (user_tyvars session signature []) clauses
      in
      let name = namer session used in
      let signature = List.fold_right (fun (_, d) ty -> pfun d ty) context signature |> to_type session name in
      let clauses =
        List.map
          (fun (ps, g, b) ->
            {
              Match_spec.arguments = List.map (to_pattern session ~state:st name) ps;
              guard = Option.map (to_term session ~state:st name) g;
              body = to_term session ~state:st name b;
            })
          clauses
      in
      { Match_spec.name = id; signature; clauses; context = List.map fst constraints }, simp)

(* The functions a [fun] declares, and the token ranges of its clauses'
   left sides: from the name of one of them after [where] or a bar, both
   outside parentheses, to the [=] outside them. *)
let clause_sides lexed =
  let tokens = lexed.tokens in
  let count = Array.length tokens in
  let spelling i = Lexer.spelling tokens.(i) in
  (* The parenthesis depth before each token. *)
  let depth = Array.make (count + 1) 0 in
  for i = 0 to count - 1 do
    depth.(i + 1) <- depth.(i) + (match spelling i with "(" -> 1 | ")" -> -1 | _ -> 0)
  done;
  let outside i = depth.(i) = 0 in
  match List.find_opt (fun i -> spelling i = "fun") (List.init (min count 2) Fun.id) with
  | None -> [], []
  | Some keyword when keyword + 1 >= count -> [], []
  | Some keyword ->
      let rec names i found =
        if i >= count || (outside i && spelling i = "where") then List.rev found, i
        else if outside i && spelling i = "and" && i + 1 < count then names (i + 2) (spelling (i + 1) :: found)
        else names (i + 1) found in
      let names, where = names (keyword + 2) [ spelling (keyword + 1) ] in
      let rec side_end i = if i >= count || (outside i && spelling i = "=") then i else side_end (i + 1) in
      let rec sides i found =
        if i >= count then List.rev found
        else if outside i && List.mem (spelling i) names && List.mem (spelling (i - 1)) [ "where"; "|" ] then
          let last = side_end (i + 1) in
          sides last ((i + 1, last) :: found)
        else sides (i + 1) found in
      names, if where >= count then [] else sides (where + 1) []

(* Whether a clause's left side has a literal argument, which only a rich
   definition reads. *)
let literal_arguments lexed =
  List.exists (fun (first, last) ->
      List.exists (fun i ->
          (* Only this kind of token matters here. *)
          (match lexed.tokens.(i).kind with
           | Lexer.Numeral _ | String _ | Character _ -> true
           | _ -> false) [@warning "-4"]) (List.init (last - first) (fun k -> first + k)))
    (snd (clause_sides lexed))

(* Whether a definition needs the rich reader: an alias, a guard, an
   alternative inside parentheses, a pattern alias or a literal argument.
   The rich reader reads one function. A group of functions defined
   together is read by the plain one unless the left sides of its clauses
   need the rich one; there a [case] in a body, whose alternatives are
   written inside parentheses, is an ordinary term. *)
let rich_definition session lexed =
  let names, sides = clause_sides lexed in
  let considered = if List.length names > 1 then fun i -> List.exists (fun (first, last) -> first <= i && i < last) sides
    else fun _ -> true in
  let tokens = List.filteri (fun i _ -> considered i) (Array.to_list lexed.tokens) in
  let depth = ref 0 in
  let bars = List.exists (fun token -> match Lexer.spelling token with
      | "(" -> incr depth; false
      | ")" -> decr depth; false
      | "|" -> !depth > 0
      | _ -> false) in
  List.exists (fun token -> List.mem (Lexer.spelling token) [ "as"; "when" ]) tokens
  || List.exists (fun token -> Pattern_alias.mem (Lexer.spelling token) session.context.patterns) tokens
  || bars tokens
  || List.exists
       (fun token ->
         List.exists
           (fun (name, _) ->
             Lexer.spelling token = name
             || Lexer.spelling token = Ident.basename (Ident.of_string name)
             || String.ends_with ~suffix:("." ^ Ident.basename (Ident.of_string name)) (Lexer.spelling token))
           (Pattern_alias.bindings session.context.patterns))
       tokens
  || literal_arguments lexed

let read_function session ?lexed ?scope ?fixed ?(termination = false) ?on_members text =
  let lexed = match lexed with
    | Some l -> l
    | None -> lex ~cancelled:session.cancelled ~scope:(Option.value ~default:Namespace.empty scope) session.notation text in
  if rich_definition session lexed then
    let spec, simp = read_match_definition session ~lexed ?scope ?fixed ~termination text in
    Command.Match_function {spec; simp}
  else
    match read_definitions session ~lexed ?scope ?fixed ~termination ?on_members ~keyword:"fun" text with
    | [ spec ], {simp; _} -> Command.Function {spec; simp}
    | specs, {simp; _} -> Command.Mutual_function {specs; simp}

(* [partial fun]: the equations of a [fun], read as rich ones, with no
   termination proof and no attribute, since they do not compute. *)
let read_partial_function session ?lexed ?scope ?fixed text =
  let lexed = match lexed with
    | Some l -> l
    | None -> lex ~cancelled:session.cancelled ~scope:(Option.value ~default:Namespace.empty scope) session.notation text in
  if rich_definition session lexed then fst (read_match_definition session ~lexed ?scope ?fixed ~partial:true text)
  else Match_spec.of_definition (fst (read_definition session ~lexed ?scope ?fixed ~partial:true ~keyword:"fun" text))

let read_pattern_alias session ?lexed ?scope text =
  let st = state_of session ?lexed ?scope text in
  diagnose st (fun () ->
      expect st (Ident "pattern");
      let id = Namespace.qualify st.scope (name st) in
      let rec parameters acc =
        let token = peek st in
        match word_text token, symbol_text token with
        | Some n, _ when not (String.contains n '.') -> advance st; parameters (n :: acc)
        | _, Some ":" -> advance st; List.rev acc
        | _ -> wanted st "pattern parameters followed by a colon"
      in
      let parameters = parameters [] in
      let ty = type_fragment session st Math_syntax.Type (take_until session st [ Sym "=" ]) in
      expect st (Sym "=");
      let range = take_until session st [] in
      let pp =
        select session st ~range ~equal:Match_spec.equal
          (* The category asked for fixes which kind of tree comes back. *)
          ((function
            | Math_syntax.Term_tree p ->
                let p = elaborate_pattern session st ty p in
                (p, to_pattern session ~lenient:true ~state:st (namer session (user_tyvars session ty [])) p)
            | Math_syntax.Type_tree _ -> Internal_error.violated "a pattern category parsed as a type"))
          (syntax session st Math_syntax.Match_pattern range)
      in
      expect st Eof;
      let name = namer session (user_tyvars session ty []) in
      let pattern = to_pattern session ~state:st name pp in
      let variables =
        Match_spec.variables pattern |> List.filter (fun (n, _) -> not (String.starts_with ~prefix:"_·" n))
      in
      if List.sort String.compare parameters <> List.sort String.compare (List.map fst variables) then
        refused range "a pattern alias must bind each declared parameter exactly once and no other names";
      List.iter
        (fun term ->
          List.iter
            (fun v ->
              if
                not
                  (List.exists
                     (fun binding -> Kernel.term_equal (make_variable binding) v)
                     (Match_spec.all_variables pattern))
              then refused range ("pattern alias contains an uncaptured variable " ^ fst (Syntax.destruct_variable v)))
            (free_variables term))
        (Match_spec.terms pattern);
      let result = make_variable ("_·alias_result", to_type session name ty) in
      (* A pattern no case analysis accepts is refused where it is written. *)
      (try
         Match_validate.validate session.context ~fixed:[ result ]
           {
             Match_spec.name = id;
             signature = Syntax.make_function_type (to_type session name ty, to_type session name ty);
             clauses = [ { arguments = [ pattern ]; guard = None; body = result } ];
             context = [];
           }
       with Refusal.Refused {reason = message; _} -> refused range message);
      {
        Pattern_alias.name = id;
        parameters = List.map (fun n -> (n, List.assoc n variables)) parameters;
        pattern;
        range = text;
      })

(** The implicit parameters of a specification in the order they are
    quantified: those the specified constant is applied to, in the order
    of its arguments at its applications met left to right, then the rest
    in order of first occurrence.  [∀a b. P (c a b)] is then the shape of
    the unique-choice lemmas that discharge the obligation. *)
let specification_parameters defined parameters body =
  let rec arguments bound acc tm =
    match tm with
    | Kernel.Variable _ | Kernel.Constant _ -> acc
    | Kernel.Abstraction (v, b, _) -> arguments (v :: bound) acc b
    | Kernel.Application _ ->
        let head, args = Syntax.strip_applications tm in
        let acc = if Syntax.term_member head [ defined ] then
            List.fold_left (fun acc arg ->
                if is_variable arg && Syntax.term_member arg parameters && not (Syntax.term_member arg (List.map Kernel.var_term bound))
                   && not (Syntax.term_member arg acc) then arg :: acc else acc) acc args
          else acc in
        let acc = match head with Kernel.Abstraction _ -> arguments bound acc head | Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ -> acc in
        List.fold_left (arguments bound) acc args in
  let leading = List.rev (arguments [] [] body) in
  leading @ List.filter (fun v -> not (Syntax.term_member v leading)) parameters

let read_specification session ?scope text =
  let st = state_of session ?scope text in
  diagnose st (fun () ->
      expect st (Ident "specification");
      let named = cursor st in
      let written = name st in
      if peek st = Sym "[" then ignore (read_attributes st);
      let id = Namespace.qualify st.scope written in
      expect st (Sym ":");
      let constraints = read_class_context session st [ Ident "where" ] in
      let context = List.map (fun (class_, variable) -> dictionary_binding variable class_) constraints in
      let signature = parse_header_ty session st in
      declare_defaults session id signature (read_defaults session st);
      let declared = List.fold_right (fun (_, dictionary) rest -> pfun dictionary rest) context signature in
      expect st (Ident "where");
      let canonical = Ident.to_string id in
      st.defining <- [ ([Ident.to_string written; canonical; Ident.basename id], canonical, signature, context) ];
      st.frees <- context;
      st.bound <- context;
      let body = parse_term session st ~expected:(Ptycon ("prop", [])) () in
      expect st Eof;
      let names = namer session (preterm_tyvars session body (user_tyvars session declared [])) in
      let defined = make_variable (canonical, to_type session names declared) in
      let variable = make_variable (Ident.basename id, to_type session names declared) in
      let body = to_term session ~state:st names body in
      let statement = Statement.make ~fixed:[defined] body in
      let body = Syntax.make_iterated_forall (specification_parameters defined statement.Statement.parameters body, body)
        |> substitute [variable, to_variable defined] in
      let spec = Specification_spec.{name = id; context = List.map fst constraints; predicate = make_abstraction (variable, body)} in
      ignore (checked named (fun () -> Specification_spec.goal session.classes spec));
      spec)

(** Explicit parameters stay fixed; other free rule variables are bound
    implicitly within each rule, independently of the other rules. *)
let read_relation session ?lexed ?scope ?on_members text =
  let st = state_of session ?lexed ?scope ~documentation:(Option.is_some on_members) text in
  diagnose st (fun () ->
      let kind = match word_text (peek st) with
        | Some "inductive" -> advance st; Relation_spec.Inductive
        | Some "coinductive" -> advance st; Relation_spec.Coinductive
        | _ -> wanted st "“inductive” or “coinductive”" in
      let written = name st in
      let id = Namespace.qualify st.scope written in
      let rec parameters acc =
        if peek st <> Sym "(" then List.rev acc
        else (
          advance st;
          let parameter = name st in
          if List.length (Ident.components parameter) <> 1 then
            malformed (previous st) "a parameter must be an unqualified variable";
          expect st (Sym ":");
          let ty = parse_ty session st in
          expect st (Sym ")");
          parameters ((Ident.to_string parameter, ty) :: acc)) in
      let explicit = parameters [] in
      expect st (Sym ":");
      let constraints = read_class_context session st [ Ident "where" ] in
      (* The dictionaries a constraint asks for are parameters like the
         written ones, and lead them, as they lead a definition's
         arguments: the rules are stated once for every instance, so the
         relation itself never takes them, and a recursive occurrence is
         the relation at the dictionaries that entered it. *)
      let parameters = List.map (fun (class_, variable) -> dictionary_binding variable class_) constraints @ explicit in
      let relation_ty () = type_fragment session st Math_syntax.Type (take_until session st [Ident "where"; Ident "and"; Sym ")"]) in
      let signature = relation_ty () in
      (* Relations defined together follow the first, each with its own
         type, and take the parameters and context written for the
         first. *)
      let rec others acc =
        if peek st <> Ident "and" then acc
        else (
          advance st;
          member st (fun written -> {kind = Constant; name = Namespace.qualify st.scope (Ident.of_string written)});
          let written = name st in
          let named = previous st in
          if peek st = Sym "(" then
            malformed (cursor st) "the parameters of relations defined together are written once, after the first relation's name";
          expect st (Sym ":");
          let id = Namespace.qualify st.scope written in
          if List.exists (fun (_, other, _) -> Ident.to_string other = Ident.to_string id) acc then
            refused named ("the relation " ^ Ident.to_string written ^ " is declared more than once");
          let signature = relation_ty () in
          others ((written, id, signature) :: acc)) in
      let headers = List.rev (others [ (written, id, signature) ]) in
      expect st (Ident "where");
      st.defining <- List.map (fun (written, id, signature) ->
          let canonical = Ident.to_string id in
          ([Ident.to_string written; canonical; Ident.basename id], canonical, signature, [])) headers;
      st.bound <- parameters;
      let rec rules acc =
        let labelled = Pragma.starts st.lexed.tokens st.consumed
                       || (match ahead st 2 with Ident _ :: Sym ":" :: _ -> true | _ -> false) [@warning "-4"] in
        let label =
          if labelled then (
              let record = member st in
              let written = name st in
              if List.length (Ident.components written) <> 1 then
                malformed (previous st) "a relation rule's name must be unqualified";
              let label = Ident.basename written in
              if Keywords.reserved_label label then
                malformed (previous st) (Keywords.misuse label "label a relation rule");
              expect st (Sym ":");
              Some (label, record))
          else None in
        st.frees <- [];
        let rule = parse_term session st ~expected:(Ptycon ("prop", [])) ~rest:(rules_rest session st) () in
        let acc = (label, rule) :: acc in
        if another_alternative st "“|” between rules" then rules acc else List.rev acc in
      let labels, rules = List.split (rules []) in
      let used = List.fold_left (fun acc tm -> preterm_tyvars session tm acc)
          (List.fold_left (fun acc (_, ty) -> user_tyvars session ty acc)
             (List.fold_left (fun acc (_, _, signature) -> user_tyvars session signature acc) [] headers) parameters) rules in
      let namer = namer session used in
      let relations = List.map (fun (_, name, signature) -> { Relation_spec.name; signature = to_type session namer signature }) headers in
      let parameters = List.map (fun (n, ty) -> (n, to_type session namer ty)) parameters in
      let fixed = List.map (fun (relation : Relation_spec.relation) ->
          make_variable (Ident.to_string relation.name, relation.signature)) relations @ List.map make_variable parameters in
      let rules = List.map2 (fun label rule ->
          let statement = Statement.conclusion (Statement.make ~fixed (to_term session ~state:st namer rule)) in
          Option.iter (fun (_, record) ->
              let _, body = Syntax.strip_forall statement in
              let _, result = Syntax.strip_implications body in
              let head, _ = Syntax.strip_applications result in
              if is_variable head then
                let owner = Ident.of_string (to_variable head).var_name in
                record (fun written -> {Documentation.kind = Fact; name = Generated_name.member written owner})) label;
          {Relation_spec.label = Option.map fst label; statement}) labels rules in
      Option.iter (fun on_members -> on_members (members st)) on_members;
      { Relation_spec.kind; relations; context = List.map fst constraints; parameters; rules })
