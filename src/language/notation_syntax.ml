[@@@warning "+4"]

type reference = Constant of string | Type_constructor of string | Type_alias of string * Kernel.simple_type list option | Notation of string

(** Pattern literals are quoted individually. The expansion uses the ordinary
    mathematical grammar and is converted into a validated structured template.
    What the expansion's names and literals resolve to is added to [found],
    the newest first. *)
let declaration ?cancelled ?(fixed = []) ~found context ~scope input =
  let refer range reference = found := (range, reference) :: !found in
  let source = input.Source.source in
  let tokens = Lexer.scan ?cancelled input in
  let count = Array.length tokens in
  let cursor = ref 0 in
  (* A rejection is located at the token at fault: the next one for what
     should have come next, the one just read for what it says. *)
  let here () = if !cursor < count then tokens.(!cursor).range else Source.range source input.stop input.stop in
  let previous () = if !cursor > 0 then tokens.(!cursor - 1).range else here () in
  let reject ?(causes = []) range message =
    raise (Diagnostic.Rejected {(Diagnostic.error ~code:Diagnostic.Notation_invalid ~phase:Diagnostic.Declaration range message)
                                with causes}) in
  let fail_at range message = reject range message in
  let fail message = fail_at (here ()) message in
  let spelling () = if !cursor < count then Lexer.spelling tokens.(!cursor) else "" in
  let expect text = if spelling () <> text then fail ("expected " ^ text) else incr cursor in
  let identifier () =
    if !cursor = count then fail "expected an identifier";
    match Lexer.name_text tokens.(!cursor).kind with
    | Some name -> incr cursor; Ident.of_string name
    | None -> fail "expected an identifier" in
  let slot () =
    let name = identifier () in
    if List.length (Ident.components name) <> 1 then fail_at (previous ()) "a slot needs a simple name";
    Ident.basename name in
  let number () =
    match if !cursor < count then Lexer.numeral_text tokens.(!cursor).kind else None with
    | Some digits ->
        (match int_of_string_opt digits with Some n -> incr cursor; n | None -> fail "precedence is too large")
    | None -> fail "expected a precedence number" in
  (* A declaration's own precedence, after [at]. *)
  let precedence () =
    let precedence = number () in
    if precedence < 0 || precedence > Mixfix.atom_precedence || precedence = Mixfix.application_precedence then
      fail_at (previous ()) "precedence must be 0..999 or 1001 (an atom)";
    precedence in
  let production = spelling () = "syntax" in
  if production then incr cursor else expect "notation";
  (* [(input)] declarations are only read, [(output)] ones only printed. *)
  let mode = if spelling () = "(" && !cursor + 2 < count && Lexer.spelling tokens.(!cursor + 2) = ")" then (
      let word = Lexer.spelling tokens.(!cursor + 1) in
      let mode = match word with
        | "input" -> Mixfix.Input | "output" -> Mixfix.Output
        | _ -> fail_at tokens.(!cursor + 1).range ("expected input or output, not " ^ word) in
      cursor := !cursor + 3; mode) else Mixfix.Both in
  let breaks = ref [] in
  let glued = ref [] in
  let type_notation = spelling () = "type" in
  if type_notation then incr cursor;
  let name = Namespace.qualify scope (identifier ()) in
  let name_range = previous () in
  (* Where each pattern item was written, in the pattern's order, so that a
     rejected item is reported where it is. *)
  let item_ranges = ref [] in
  let made make =
    try make () with Mixfix.Invalid {item; message} ->
      let range = match item with
        | Some index when index < List.length !item_ranges -> List.nth !item_ranges index
        | _ -> name_range in
      reject range message in
  expect ":";
  (* The productions and categories in scope, by canonical name; a category
     exists once it has a production. *)
  let visible = Notation.mixfixes (Notation.in_scope scope context.Syntax_context.notation) in
  let productions = List.filter_map (fun declaration -> Option.map (fun category ->
      Ident.to_string declaration.Mixfix.name, (category, declaration)) (Mixfix.production_category declaration)) visible in
  (* The categories other than [binder] whose productions are patterns. *)
  let pattern_categories = List.sort_uniq compare (List.filter_map (fun declaration ->
      match Mixfix.pattern_parts declaration with
      | Some (category, _, _) when category <> "binder" -> Some category
      | Some _ | None -> None) visible) in
  let resolve_among range names what ident =
    match Namespace.resolve scope ~exists:(fun name -> List.mem name names) ident with
    | Some resolved -> Ident.to_string resolved
    | None -> fail_at range ("unknown " ^ what ^ " " ^ Ident.to_string ident) in
  (* A production names its category: one in scope, or a new one in the
     current namespace. *)
  let category_range = ref name_range in
  let own_category = if not production then None else (
      let ident = identifier () in
      category_range := previous ();
      let known = List.map (fun (_, (category, _)) -> category) productions @ pattern_categories in
      (* The core category [binder] takes patterns wherever a variable is bound. *)
      let category = if ident = Ident.make ["binder"] then "binder" else
        match Namespace.resolve scope ~exists:(fun name -> List.mem name known) ident with
        | Some resolved -> Ident.to_string resolved
        | None -> Ident.to_string (Namespace.qualify scope ident) in
      if spelling () = "::=" then incr cursor else (expect ":"; expect ":"; expect "=");
      Some category) in
  let category_named ident =
    let known = List.map (fun (_, (category, _)) -> category) productions @ pattern_categories
      @ Option.to_list own_category in
    resolve_among (previous ()) known "syntax category" ident in
  let quoted () =
    match if !cursor < count then Lexer.string_text tokens.(!cursor).kind else None with
    | Some text -> incr cursor; text
    | None -> fail "expected a quoted literal" in
  (* A literal is one or more quoted spellings separated by [|]. *)
  let spellings () =
    let first = quoted () in
    let rec more acc = if spelling () = "|" then (incr cursor; more (quoted () :: acc)) else List.rev acc in
    more [first] in
  let next_kind offset = if !cursor + offset < count then Some tokens.(!cursor + offset).Lexer.kind else None in
  let next_name offset = Option.bind (next_kind offset) Lexer.name_text in
  let next_string offset = Option.bind (next_kind offset) Lexer.string_text in
  let scopes = ref [] in
  (* Case analysis is not a notation: each datatype derives its eliminator
     [T.case] and the [case … of] syntax over its constructors. *)
  if (not production) && spelling () = "cases" && Option.is_some (next_name 1) then
    fail "case analysis is not declared as notation: every datatype derives its eliminator T.case, \
          with case … of over its constructors"
  else
  let shorthand = match next_name 0, next_string 1 with
    | Some ("infixl" | "infixr" | "infix" | "prefix" | "postfix" | "binder" as form), Some _ ->
        incr cursor; Some form
    | _ -> None in
  let pattern, precedence = match shorthand with
    | _ when production && shorthand <> None -> fail "a production has no shorthand"
    | Some form ->
        let first = previous () in
        (* The operator is one or more literals, as [UNION ALL] is two. *)
        let rec literals acc =
          if Option.is_some (next_string 0) then literals (Mixfix.Literal (spellings ()) :: acc) else List.rev acc in
        let operator = literals [] in
        let written = Source.range source first.start (previous ()).stop in
        let precedence = if form = "binder" then 0 else (expect "at"; precedence ()) in
        let pattern = match form with
          | "infixl" -> Mixfix.Argument ("left", precedence) :: operator @ [Argument ("right", precedence + 1)]
          | "infixr" -> Mixfix.Argument ("left", precedence + 1) :: operator @ [Argument ("right", precedence)]
          | "infix" -> Mixfix.Argument ("left", precedence + 1) :: operator @ [Argument ("right", precedence + 1)]
          | "prefix" -> operator @ [Mixfix.Argument ("operand", precedence)]
          | "postfix" -> Mixfix.Argument ("operand", precedence) :: operator
          | _ -> operator @ [Mixfix.Binders "variables"; Literal ["."]; Argument ("body", 0)] in
        item_ranges := List.map (fun _ -> written) pattern;
        pattern, precedence
    | None ->
        let pattern = ref [] in
        (* [over a b] after a binder slot names the argument slots in its
           scope: names up to one that begins a slot, as [s:7] does. *)
        let over binder =
          if spelling () = "over" then (
            incr cursor;
            let rec names acc = match next_name 0 with
              | Some name when next_kind 1 <> Some (Lexer.Symbol ":")
                               && name <> "binder" && name <> "binders" -> incr cursor; names (name :: acc)
              | _ -> List.rev acc in
            match names [] with
            | [] -> fail "expected the slots in the binder's scope"
            | scoped -> scopes := (binder, scoped) :: !scopes) in
        while !cursor < count && spelling () <> "at" && not (production && spelling () = "binding") do
          if spelling () = "/" then (incr cursor; breaks := List.length !pattern :: !breaks) else
          (* [glued] before a literal writes it against the item before it,
             as the [ of f[A]. *)
          if spelling () = "glued" && Option.is_some (next_string 1)
          then (incr cursor; glued := List.length !pattern :: !glued) else
          let first = here () in
          let item = if Option.is_some (next_string 0) then Mixfix.Literal (spellings ()) else
            match next_name 0, next_name 1 with
            | Some "binder", Some _ -> incr cursor; let name = slot () in over name; Mixfix.Binder name
            | Some "binders", Some _ -> incr cursor; let name = slot () in over name; Mixfix.Binders name
            | Some _, _ ->
                let name = slot () in
                expect ":";
                if spelling () = "numeral" then (incr cursor; Mixfix.Numeral name) else
                if spelling () = "character" then (incr cursor; Mixfix.Character name) else
                if spelling () = "string" then (incr cursor; Mixfix.Text name) else
                if Option.is_some (next_name 0) then
                  Mixfix.Category (name, category_named (identifier ())) else
                let precedence = number () in
                if spelling () <> "separated" then Mixfix.Argument (name, precedence)
                else (expect "separated"; expect "by"; Mixfix.Sequence (name, precedence, spellings ()))
            | None, _ -> fail "expected a quoted literal, an argument slot, binder or binders" in
          item_ranges := Source.range source first.start (previous ()).stop :: !item_ranges;
          pattern := item :: !pattern
        done;
        item_ranges := List.rev !item_ranges;
        if production then List.rev !pattern, Mixfix.atom_precedence else (
        expect "at";
        let precedence = precedence () in
        List.rev !pattern, precedence) in
  (* A literal in backticks, as ["`coprime`"], is the one spelling of an
     infix shorthand's operator, whose expansion must be the name it
     encloses (checked with the expansion): the declaration gives that
     operator its precedence, associativity and printed display, never
     another meaning. *)
  let backticked_operator =
    let backticked index item = match Mixfix.literal_spellings item with
      | Some texts when List.exists (fun text -> Option.is_some (Lexer.backticked text)) texts -> Some (index, texts)
      | Some _ | None -> None in
    match List.filter_map Fun.id (List.mapi backticked pattern), shorthand, pattern with
    | [], _, _ -> None
    | [1, [text]], Some ("infix" | "infixl" | "infixr"), [_; _; _] when not type_notation ->
        Option.map Ident.of_string (Lexer.backticked text)
    | (index, _) :: _, _, _ ->
        fail_at (Option.value (List.nth_opt !item_ranges index) ~default:name_range)
          "a name in backticks is only the one spelling of an infix, infixl or infixr term operator, \
           as in infix \"`coprime`\" at 6 = coprime" in
  (* [preferred] after the precedence settles an ambiguity in favour of this
     declaration's reading; see {!Mixfix.t}. *)
  let preferred = spelling () = "preferred" in
  if preferred then (
    if production then fail "a production cannot be preferred";
    incr cursor);
  (* A production of [binder] is a pattern, as is one of another category
     that says what binding a body means; a category's productions are
     either all patterns or all terms. *)
  let binding = match own_category with
    | Some category when category = "binder" || spelling () = "binding" ->
        if category <> "binder" && List.exists (fun (_, (other, _)) -> other = category) productions then
          fail_at !category_range ("the productions of " ^ category ^ " are terms, so this one cannot bind");
        expect "binding";
        let body = slot () in
        expect "=";
        if !cursor = count then fail "expected what binding the body means";
        Some body
    | Some category when List.mem category pattern_categories ->
        fail_at !category_range ("the productions of " ^ category ^ " are patterns, so this one needs a binding")
    | Some _ | None -> None in
  (* A pattern's category slot reads another pattern, and only a pattern's
     does. *)
  List.iteri (fun index item -> Option.iter (fun category ->
      let binds = List.mem category pattern_categories
                  || (binding <> None && Some category = own_category) in
      let range = List.nth !item_ranges index in
      if binding <> None && not binds then
        fail_at range ("the productions of " ^ category ^ " are terms, so a pattern cannot read one")
      else if binding = None && binds then
        fail_at range ("the productions of " ^ category ^ " are patterns, so only a pattern can read one"))
      (Mixfix.slot_category item)) pattern;
  match own_category, binding with
  | Some category, None -> made (fun () -> Mixfix.make ~mode ~breaks:!breaks ~glued:!glued ~name ~pattern ~precedence ~expansion:(Production category) ())
  | _ ->
  let translated = spelling () = "where" in
  if not translated && binding = None then expect "=";
  if !cursor = count then fail "expected an expansion";
  let range = Source.range source tokens.(!cursor).range.start input.stop in
  (* A shorthand's operands are not named in its expansion, which is the
     operator alone. *)
  let parameters = ref (if shorthand <> None then [] else
      Option.to_list binding @ List.filter_map Mixfix.argument_slot pattern) in
  (* A translation calls itself and translated notation already in scope. *)
  let callables = Ident.to_string name :: List.filter_map (fun declaration ->
      if Mixfix.is_translation declaration then Some (Ident.to_string declaration.Mixfix.name) else None) visible in
  let callable (ident : Ident.t) =
    if translated && not (List.mem (Ident.to_string ident) !parameters) then
      if ident = Ident.make [Ident.basename name] || Ident.to_string ident = Ident.to_string name then
        Some (Ident.to_string name)
      else Namespace.resolve scope ~exists:(fun candidate -> List.mem candidate callables) ident
           |> Option.map Ident.to_string
    else None in
  let constant range name =
    if Option.is_none (Kernel.constant_type_opt context.Syntax_context.signature name) then
      fail_at range ("unknown constant " ^ name);
    refer range (Constant name);
    Mixfix.Constant name in
  let resolve range name =
    match List.find_opt (fun variable -> fst (Syntax.destruct_variable variable) = Ident.to_string name) fixed with
    | Some value -> Mixfix.Captured (Mixfix.scoped_capture value)
    | None ->
        let exists name = Term_alias.mem name context.aliases ||
          Option.is_some (Kernel.constant_type_opt context.signature name) in
        match Namespace.resolve scope ~exists name with
        | Some name ->
            let name = Ident.to_string name in
            (match Term_alias.find name context.aliases with
             | Some value -> refer range (Constant name); Mixfix.Captured (Mixfix.scoped_capture value)
             | None -> constant range name)
        | None -> fail_at range ("unknown constant, fixed parameter or slot " ^ Ident.to_string name) in
  (* An explicit type can refer to fixed locale parameters. A constant
     written outside their scope retains its own scheme in nested notation,
     even when the surrounding locale uses the same type variable names. *)
  let fixed_types = List.concat_map Kernel.term_type_variables fixed in
  let rec kernel_type (typ : Math_syntax.typ) = match typ.type_node with
    | Type_notated (_, _, inner) -> kernel_type inner
    | Type_variable name -> Kernel.make_type_variable name
    | Type_constructor (name, arguments) ->
        Kernel.make_type context.signature (name, List.map kernel_type arguments)
    | Type_name (name, arguments) ->
        let exists name = Type_alias.mem name context.type_aliases ||
          Option.is_some (Kernel.type_arity_opt context.signature name) in
        (match Namespace.resolve scope ~exists name with
         | Some resolved ->
             let name = Ident.to_string resolved in
             let arguments = List.map kernel_type arguments in
             (match Type_alias.find name context.type_aliases with
              | Some entry -> refer typ.range (Type_alias (name, Some arguments)); Type_alias.instantiate entry arguments
              | None -> refer typ.range (Type_constructor name); Kernel.make_type context.signature (name, arguments))
         | None -> fail_at typ.range ("unknown type constructor " ^ Ident.to_string name))
    | Type_sorted _ -> fail_at typ.range "a typed constant cannot constrain a type variable" in
  (* A variable the expansion binds that is no binder slot is the notation's
     own: [locals] are those in scope, which a name refers to before any
     constant. *)
  let rec convert locals (term : Math_syntax.term) =
    let expansion = convert locals in
    let refused found =
      fail_at term.range ("an expansion may contain only slots, constants, typed constants, fixed parameters, named views, \
                           notation, applications and abstractions, not " ^ found) in
    match term.node with
    | Notated (notation, literals, inner) ->
        List.iter (fun range -> refer range (Notation notation)) literals;
        convert locals inner
    | Name name when List.length (Ident.components name) = 1 && List.mem (Ident.basename name) !parameters ->
        Mixfix.Parameter (Ident.basename name)
    | Name name when List.length (Ident.components name) = 1 && List.mem (Ident.basename name) locals ->
        Mixfix.Local (Ident.basename name)
    | Bound name when List.mem name locals -> Mixfix.Local name
    | Bound _ -> fail_at term.range "a notation's bound variable escapes its abstraction"
    | Name name -> resolve term.range name
    | Raw_constant written ->
        let exists name = Option.is_some (Kernel.constant_type_opt context.signature name) in
        (match Namespace.resolve scope ~exists written with
         | None -> fail_at term.range ("no constant named " ^ Ident.to_string written)
         | Some name ->
             let name = Ident.to_string name in
             refer term.range (Constant name);
             Mixfix.Captured (Mixfix.constant_scheme (Kernel.make_constant context.signature (name, []))))
    | Constant name -> constant term.range name
    | Captured value -> Mixfix.Captured value
    | Typed_constant (name, ty) ->
        (try
           let ty = kernel_type ty in
           let value = Kernel.make_constant_at_type context.signature (name, ty) in
           let capture = if List.exists (fun t -> Syntax.type_member t fixed_types) (Kernel.type_variables ty)
             then Mixfix.scoped_capture value else Mixfix.constant_scheme value in
           refer term.range (Constant name); Mixfix.Captured capture
         with Refusal.Refused {reason = message; _} -> fail_at term.range message)
    | Application ({node = Application ({node = Application ({node = Name name; _}, cons); _}, nil); _},
                   {node = Name slot; _}) when Ident.components name = ["fold"] ->
        Mixfix.Fold (expansion cons, expansion nil, Ident.to_string slot)
    | Application ({node = Application ({node = Application ({node = Application ({node = Name name; _}, one); _}, bit0); _}, bit1); _},
                   {node = Name slot; _}) when Ident.components name = ["binary"] ->
        Mixfix.Binary (expansion one, expansion bit0, expansion bit1, Ident.to_string slot)
    | Application ({node = Application ({node = Application ({node = Application ({node = Name name; _}, zero); _}, one); _}, positive); _},
                   {node = Name slot; _}) when Ident.components name = ["scalar"] ->
        Mixfix.Scalar (expansion zero, expansion one, expansion positive, Ident.to_string slot)
    | Application ({node = Application ({node = Application ({node = Application ({node = Name name; _}, cons); _}, nil); _}, element); _},
                   {node = Name slot; _}) when Ident.components name = ["characters"] ->
        Mixfix.Characters (expansion cons, expansion nil, expansion element, Ident.to_string slot)
    | Application (f, x) ->
        (* Only an application spine headed by a callable name is a call. *)
        let[@warning "-4"] rec call (term : Math_syntax.term) arguments = match term.node with
          | Application (f, x) -> call f (x :: arguments)
          | Name ident -> Option.map (fun callee -> term.range, callee, arguments) (callable ident)
          | _ -> None in
        (match call term [] with
         | Some (range, callee, arguments) ->
             refer range (Notation callee);
             Mixfix.Call (callee, List.map expansion arguments)
         | None -> Mixfix.Application (expansion f, expansion x))
    | Abstraction (variables, body) ->
        let introduced = List.map (fun (variable : Math_syntax.binder) -> variable.name) variables in
        List.fold_right (fun (variable : Math_syntax.binder) body ->
            if variable.annotation <> None then fail_at variable.range "binder types belong at the use site";
            Mixfix.Abstraction (variable.name, body)) variables (convert (introduced @ locals) body)
    | Abbreviation _ -> refused "a term abbreviation"
    | Variable _ -> refused "an explicit variable"
    | Explicit_abstraction _ -> refused "an explicit abstraction"
    | Case _ -> refused "a case expression"
    | Pattern_or _ | Pattern_as _ | Pattern_when _ | Ascription _ -> refused "a type ascription"
    | Choice _ -> Internal_error.violated "a reading of a notation's expansion has a choice" in
  (* A variable the expansion binds that is no binder slot is the notation's
     own, and a name refers to it before any constant. *)
  let expansion = convert [] in
  let type_constructor range name arguments = match Type_alias.find name context.type_aliases with
    | Some entry ->
        if List.length arguments <> List.length entry.parameters then
          fail_at range (Printf.sprintf "type alias %s expects %d arguments, got %d"
                           name (List.length entry.parameters) (List.length arguments));
        let substitution = List.combine entry.parameters arguments in
        let rec expand = function
          | Kernel.Type_variable parameter -> List.assoc parameter substitution
          | Type_application (constructor, arguments, _) -> Mixfix.Type_constructor (constructor.name, List.map expand arguments) in
        expand entry.body
    | None ->
    (match Kernel.type_arity_opt context.signature name with
     | Some arity when arity <> List.length arguments ->
         fail_at range (Printf.sprintf "type constructor %s takes %d argument%s, not %d"
                          name arity (if arity = 1 then "" else "s") (List.length arguments))
     | Some _ -> ()
     | None -> fail_at range ("unknown type constructor " ^ name));
    Mixfix.Type_constructor (name, arguments) in
  (* The numeral slots of the pattern, which only [binary] may use. *)
  let numeral_slots = List.filter_map Mixfix.numeral_slot pattern in
  (* [operands] are the slots a shorthand appends to its type constructor. *)
  let rec type_expansion ?(operands = []) (typ : Math_syntax.typ) = match typ.type_node with
    | Type_notated (notation, literals, inner) ->
        List.iter (fun range -> refer range (Notation notation)) literals;
        type_expansion ~operands inner
    | Type_name (name, [base; double; successor; {type_node = Type_name (slot, []); _}])
      when Ident.components name = ["binary"] && List.length (Ident.components slot) = 1
           && List.mem (Ident.basename slot) numeral_slots ->
        if operands <> [] then fail_at typ.range "a type numeral takes no operands";
        (* Each digit constructor is named as a type constructor, of the
           arity its role needs. *)
        let named arity (part : Math_syntax.typ) = match part.type_node with
          | Type_name (constructor, []) ->
              let exists name = Option.is_some (Kernel.type_arity_opt context.signature name) in
              (match Namespace.resolve scope ~exists constructor with
               | Some resolved ->
                   let resolved = Ident.to_string resolved in
                   (match Kernel.type_arity context.signature resolved with
                    | actual when actual <> arity ->
                        fail_at part.range (Printf.sprintf "type constructor %s takes %d argument%s, but %s needs %d"
                                              resolved actual (if actual = 1 then "" else "s")
                                              (if arity = 0 then "the base of a numeral" else "a digit") arity)
                    | _ -> refer part.range (Type_constructor resolved); resolved)
               | None -> fail_at part.range ("unknown type constructor " ^ Ident.to_string constructor))
          | Type_name (_, _ :: _) | Type_notated _ | Type_constructor _ | Type_variable _ | Type_sorted _ ->
              fail_at part.range "expected the name of a type constructor" in
        let base = named 0 base in
        let double = named 1 double in
        let successor = named 1 successor in
        Mixfix.Type_binary (base, double, successor, Ident.basename slot)
    | Type_name (name, arguments) when List.length (Ident.components name) = 1
        && List.mem (Ident.basename name) !parameters ->
        if arguments <> [] || operands <> [] then fail_at typ.range "a type argument slot cannot take arguments";
        Mixfix.Type_parameter (Ident.basename name)
    | Type_name (name, arguments) ->
        let exists name = Type_alias.mem name context.type_aliases ||
          Option.is_some (Kernel.type_arity_opt context.signature name) in
        let resolved = match Namespace.resolve scope ~exists name with
          | Some name -> Ident.to_string name
          | None -> fail_at typ.range ("unknown type constructor or slot " ^ Ident.to_string name) in
        refer typ.range (if Type_alias.mem resolved context.type_aliases then Type_alias (resolved, None) else Type_constructor resolved);
        type_constructor typ.range resolved (List.map (fun ty -> type_expansion ty) arguments @ operands)
    | Type_constructor (name, arguments) ->
        refer typ.range (Type_constructor name);
        type_constructor typ.range name (List.map (fun ty -> type_expansion ty) arguments @ operands)
    | Type_variable name ->
        if List.mem name !parameters && operands = [] then Mixfix.Type_parameter name
        else fail_at typ.range ("a type expansion cannot introduce the variable " ^ name)
    | Type_sorted _ -> fail_at typ.range "a type expansion cannot constrain a type variable" in
  (* A shorthand applies its operator to its operand slots, or, for a binder,
     to the abstraction of its body over the bound variables. Every shorthand
     but a postfix or backticked one writes its operator alone in parentheses,
     as [(+)] or [(¬)]: a postfix literal may spell another operator's section,
     as the factorial's [!] would the universal quantifier's [(!)], and a
     backticked name alone is already its function. *)
  let operands = List.filter_map Mixfix.argument_slot pattern in
  let term_expansion tree =
    let operator = expansion tree in
    match shorthand with
    | None -> operator, None
    | Some "binder" ->
        Mixfix.Application (operator, Mixfix.Abstraction ("variables", Mixfix.Parameter "body")),
        Some operator
    | Some form ->
        let applied = List.fold_left (fun f slot -> Mixfix.Application (f, Mixfix.Parameter slot)) operator operands in
        match backticked_operator with
        | None -> applied, (if form = "postfix" then None else Some operator)
        | Some enclosed ->
            (* The enclosed name is resolved as the expansion's names are,
               without recording a reference at the literal. A backticked
               operator has no section: the name alone is its function. *)
            let range = Option.value (List.nth_opt !item_ranges 1) ~default:name_range in
            let before = !found in
            let named = expansion {Math_syntax.node = Name enclosed; range} in
            found := before;
            let same = match named, operator with
              | Mixfix.Constant left, Mixfix.Constant right -> String.equal left right
              | Captured left, Captured right -> Mixfix.equal_capture left right
              | (Constant _ | Captured _ | Parameter _ | Application _ | Abstraction _ | Local _ | Fold _ | Binary _
                | Scalar _ | Characters _ | Call _), _ -> false in
            if not same then
              fail_at range (Printf.sprintf "an operator in backticks applies the name it encloses, so the expansion of `%s` is %s itself"
                               (Ident.to_string enclosed) (Ident.to_string enclosed));
            applied, None in
  let type_expansion (tree : Math_syntax.typ) = match shorthand with
    | None -> type_expansion tree
    | Some "binder" -> fail_at name_range "a type notation cannot be a binder"
    | Some _ -> type_expansion ~operands:(List.map (fun slot -> Mixfix.Type_parameter slot) operands) tree in
  (* [where] clauses separated by bars, each [notation arguments = body].
     A body may use notation that spells a bar, so a bar separates only where
     the body before it reads and the clauses after it do, as
     {!Alternatives} describes. *)
  let equations read =
    let first = !cursor + 1 in
    let spelled i = if i < count then Some (Lexer.spelling tokens.(i)) else None in
    let bar i = spelled i = Some "|" in
    let complete = Alternatives.memo (fun i e -> e > i &&
        match Math_syntax.parse_term ?cancelled (Notation.in_scope scope context.Syntax_context.notation)
                (Source.range source tokens.(i).range.start tokens.(e - 1).range.stop) with
        | Ok _ -> true
        | Error diagnostic when diagnostic.exhausted -> raise (Diagnostic.Rejected diagnostic)
        | Error _ -> false) in
    let ends = Alternatives.ends ?cancelled ~spelling:spelled ~stops:[] in
    let body_start i = let e = Alternatives.stop ?cancelled ~spelling:spelled ~stops:["="; "|"] i in
      if spelled e = Some "=" then Some (e + 1) else None in
    let piece i k = match body_start i with
      | Some j -> Alternatives.term ~ends ~complete j k
      | None -> false in
    let rest = Alternatives.alternatives ~bar ~stop:count piece in
    let rec split start acc =
      let stop = match body_start start with
        | None -> List.hd (ends start)
        | Some j -> (match Alternatives.extent ~ends ~complete ~bar ~rest j with
            | Some e -> e
            | None -> List.hd (ends j)) in
      if bar stop then split (stop + 1) ((start, stop) :: acc) else List.rev ((start, count) :: acc) in
    let clauses = split first [] in
    let slots = Mixfix.value_slots pattern in
    let equations = List.map (fun (start, stop) ->
        let clause = if start >= stop then here ()
          else Source.range source tokens.(start).range.start tokens.(stop - 1).range.stop in
        let fail message = fail_at clause message in
        let rec equals index depth =
          if index >= stop then fail "expected = in an equation"
          else match Lexer.spelling tokens.(index) with
            | "=" when depth = 0 -> index
            | "(" -> equals (index + 1) (depth + 1)
            | ")" -> equals (index + 1) (depth - 1)
            | _ -> equals (index + 1) depth in
        let middle = equals start 0 in
        if middle + 1 >= stop then fail "expected an equation body";
        (match Lexer.name_text tokens.(start).kind with
         | Some head when head = Ident.basename name || head = Ident.to_string name -> ()
         | Some _ | None -> fail_at tokens.(start).range ("an equation begins with the notation's name " ^ Ident.basename name));
        let rec arguments index acc =
          if index >= middle then List.rev acc
          else match Lexer.name_text tokens.(index).kind, Lexer.symbol_text tokens.(index).kind with
            | Some variable, _ -> arguments (index + 1) (Mixfix.Variable variable :: acc)
            | None, Some "(" ->
                let close = let rec go i = if i >= middle then fail_at tokens.(index).range "unclosed pattern"
                                  else if Lexer.spelling tokens.(i) = ")" then i else go (i + 1) in go index in
                let words = List.init (close - index - 1) (fun offset -> match Lexer.name_text tokens.(index + 1 + offset).kind with
                    | Some word -> word
                    | None -> fail_at tokens.(index + 1 + offset).range "a pattern is a production and variables") in
                (match words with
                 | production :: variables ->
                     let production = resolve_among tokens.(index + 1).range (List.map fst productions) "production"
                         (Ident.of_string production) in
                     arguments (close + 1) (Mixfix.Construct (production, variables) :: acc)
                 | [] -> fail_at tokens.(index).range "an empty pattern")
            | None, _ -> fail_at tokens.(index).range "an equation's arguments are variables and parenthesised productions" in
        let arguments = arguments (start + 1) [] in
        if List.length arguments <> List.length slots then fail "an equation takes each argument slot";
        (* Each variable is a term or syntax of a category. *)
        let production_slots production = match List.assoc_opt production productions with
          | Some (_, declaration) -> Mixfix.value_slots declaration.Mixfix.pattern
          | None -> fail ("unknown production " ^ production) in
        let kind = Mixfix.slot_category in
        let kinds = List.concat (List.mapi (fun index (argument, slot) -> match argument, kind slot with
            | Mixfix.Variable variable, category -> [variable, category, index, false]
            | Construct (production, variables), Some category ->
                (match List.assoc_opt production productions with
                 | Some (actual, _) when actual = category -> ()
                 | _ -> fail ("production " ^ production ^ " is not of the category " ^ category));
                let inner = production_slots production in
                if List.length inner <> List.length variables then fail ("production " ^ production ^ " has "
                  ^ string_of_int (List.length inner) ^ " slots");
                List.map2 (fun variable slot -> variable, kind slot, index, true) variables inner
            | Construct _, None -> fail "only a category slot is matched against a production") (List.combine arguments slots)) in
        parameters := List.map (fun (variable, _, _, _) -> variable) kinds;
        let range = Source.range source tokens.(middle + 1).range.start tokens.(stop - 1).range.stop in
        let body = match read "an equation body" Math_syntax.Term range with
          | [Math_syntax.Term_tree tree] -> convert [] tree
          | [] -> fail_at range "an equation body does not read"
          | ([Type_tree _] | _ :: _ :: _) as trees -> fail_at range (Math_syntax.ambiguous "ambiguous equation body" trees) in
        let fail message = fail_at range message in
        (* Syntax is passed to calls only, each of the callee's kind, and a
           call of this notation passes syntax the equation took apart. *)
        let callee_slots callee =
          if callee = Ident.to_string name then slots
          else match List.find_opt (fun declaration -> Ident.to_string declaration.Mixfix.name = callee) visible with
            | Some declaration -> Mixfix.value_slots declaration.pattern
            | None -> fail ("unknown notation " ^ callee) in
        let variable_kind variable = match List.find_opt (fun (name, _, _, _) -> name = variable) kinds with
          | Some (_, kind, origin, inner) -> kind, origin, inner
          | None -> fail ("unbound equation variable " ^ variable) in
        let rec check = function
          | Mixfix.Parameter variable ->
              let kind, _, _ = variable_kind variable in
              if kind <> None then fail ("syntax " ^ variable ^ " is used as a term")
          | Call (callee, passed) ->
              let expected = callee_slots callee in
              if List.length passed <> List.length expected then fail ("the call of " ^ callee ^ " passes the wrong number of arguments");
              let passed = List.map2 (fun argument slot -> match Mixfix.parameter_name argument with
                  | Some variable ->
                      let actual, _, _ = variable_kind variable in
                      if actual <> kind slot then fail ("the call of " ^ callee ^ " passes " ^ variable ^ " in the wrong slot");
                      variable
                  | None -> fail "a call passes equation variables") passed expected in
              (* Category sizes decrease lexicographically in slot order.
                 A child in an unrelated slot is no decrease: duplicating or
                 rotating the other arguments can otherwise reproduce the call. *)
              let rec smaller index = function
                | variable :: passed, slot :: expected ->
                    if kind slot = None then smaller (index + 1) (passed, expected)
                    else let _, origin, inner = variable_kind variable in
                      origin = index && (inner || smaller (index + 1) (passed, expected))
                | _ -> false in
              if callee = Ident.to_string name && not (smaller 0 (passed, expected)) then
                fail "a translation calls itself only on syntax its equation took apart"
          | Application (f, x) -> check f; check x
          | Abstraction (_, body) -> check body
          | Constant _ | Captured _ | Local _ -> ()
          | Fold _ | Binary _ | Scalar _ | Characters _ ->
              fail "a translation has no sequence, numeral, character or string templates" in
        check body;
        {Mixfix.arguments; body}) clauses in
    (* Bound the Cartesian product before allocating any combinations. *)
    let poll () =
      Option.iter (fun cancelled -> if cancelled () then raise Control_exception.Cancelled) cancelled;
      Work_budget.step () in
    let choices = List.filter_map (fun (index, slot) -> Option.map (fun category ->
        let members = List.filter_map (fun (production, (actual, _)) ->
            poll ();
            if actual = category then Some production else None) productions in
        index, members) (Mixfix.slot_category slot)) (List.mapi (fun index slot -> index, slot) slots) in
    let limit = 4096 in
    if not (List.exists (fun (_, members) -> members = []) choices) then
      ignore (List.fold_left (fun count (_, members) ->
          let size = List.length members in
          if count > limit / size then fail_at name_range "too many combinations of productions to check";
          count * size) 1 choices);
    (* Visit each combination without retaining the product in memory. *)
    let rec check combination = function
      | [] ->
          poll ();
          if not (List.exists (fun (equation : Mixfix.equation) ->
              List.for_all (fun (index, production) -> match List.nth equation.arguments index with
                  | Mixfix.Variable _ -> true
                  | Construct (matched, _) -> matched = production) combination) equations) then
            fail_at name_range ("no equation translates " ^ String.concat ", " (List.map snd combination))
      | (index, members) :: rest ->
          List.iter (fun production ->
              poll ();
              check (combination @ [index, production]) rest) members in
    check [] choices;
    equations in
  (* A part of the declaration that does not read is reported where it is,
     with the reason the mathematical grammar gives as its cause. *)
  let read what tree_category range =
    match Math_syntax.parse ?cancelled (Notation.in_scope scope context.notation) tree_category range with
    | Ok trees -> trees
    | Error diagnostic when diagnostic.exhausted -> raise (Diagnostic.Rejected diagnostic)
    | Error diagnostic -> reject ~causes:[diagnostic] range (what ^ " does not read") in
  if translated then
    made (fun () -> Mixfix.make ~mode ~breaks:!breaks ~glued:!glued ~preferred ~name ~pattern ~precedence ~expansion:(Equations (equations read)) ())
  else
  match binding with
  | Some body ->
      (match read "the meaning of a pattern" Math_syntax.Term range with
       | [Math_syntax.Term_tree tree] ->
           made (fun () -> Mixfix.make ~mode ~breaks:!breaks ~glued:!glued ~preferred ~name ~pattern ~precedence ~expansion:(Pattern {category = Option.get own_category; body; template = expansion tree}) ())
       | [] -> fail_at range "the meaning of a pattern does not read"
       | ([Type_tree _] | _ :: _ :: _) as trees -> fail_at range (Math_syntax.ambiguous "ambiguous meaning of a pattern" trees))
  | None ->
  let category = if type_notation then Math_syntax.Type else Math_syntax.Term in
  let trees = read "the expansion" category range in
  (* Each reading of the expansion is a candidate; exactly one must make a
     declaration. *)
  let before = !found in
  let candidates, failures = List.fold_left (fun (candidates, failures) tree ->
      found := before;
      match made (fun () ->
          let expansion = match tree with
            | Math_syntax.Term_tree tree ->
                let template, operator = term_expansion tree in
                Mixfix.term_expansion ?operator ~scope:(List.rev !scopes) template
            | Type_tree tree ->
                (match List.rev !scopes with
                 | (binder, _) :: _ -> raise (Mixfix.Invalid {item = None; message = "notation " ^ Ident.to_string name ^ ": only a binder slot has a scope, not " ^ binder})
                 | [] -> Mixfix.Type (type_expansion tree)) in
          Mixfix.make ~mode ~breaks:!breaks ~glued:!glued ~preferred ~name ~pattern ~precedence ~expansion ()) with
      | notation -> (notation, !found) :: candidates, failures
      | exception Diagnostic.Rejected diagnostic -> candidates, diagnostic :: failures) ([], []) trees in
  let distinct = List.fold_left (fun distinct (candidate, references) ->
      if List.exists (fun (other, _) -> Mixfix.equal candidate other) distinct then distinct
      else (candidate, references) :: distinct) [] candidates in
  match distinct, List.rev failures with
  | [one, references], _ -> found := references; one
  | [], first :: _ -> raise (Diagnostic.Rejected first)
  | [], [] -> fail_at range "invalid expansion"
  | _ -> fail_at range (Math_syntax.ambiguous "ambiguous expansion" trees)

let parse ?cancelled ?fixed ?(on_reference = fun _ _ -> ()) context ~scope input =
  Callback_guard.protect_option cancelled @@ fun cancelled ->
  let found = ref [] in
  let notation = declaration ?cancelled ?fixed ~found context ~scope input in
  List.iter (fun (range, reference) -> on_reference range reference) (List.rev !found);
  notation
