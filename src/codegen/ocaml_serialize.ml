[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Ocaml_ir

let serialize ?control ?on_event:_ (settings : Ocaml_backend.settings) ~linker program =
  let control = Search_control.resolve control in
  Ocaml_check.require program;
  (* A reference to a source constructor names its target spelling, such as
     [None] for the absent value of a native option. *)
  let linker = constructor_linker linker program.constructor_links in
  let array_representation = if program.in_place then Ocaml_array.Linear else Ocaml_array.Persistent in
  let notices = ref [] and current_modules = ref [] and current_printed = ref [] and pieces = ref [] in
  (* The calls of the definition being written that are marked as not tail
     calls. *)
  let not_tail = ref [] in
  let qualified = qualified program.multiple in
  let module_paths = ref Names.empty in
  let type_names = ref Names.empty and value_names = ref Names.empty and constructor_names = ref Names.empty in
  let register names (destination : Layout.destination) =
    Search_control.step control;
    names := Names.add (qualified destination) !names in
  (* A declaration in an early part of a module is reached through that
     part's printed path from outside the module, before the module itself
     exists, and from any other part of it that does not include it. Types
     and values are relocated apart: OCaml keeps their namespaces apart, so
     a type and a value of one module may share a name and lie in different
     parts. A constructor, capitalised, never shares a value's name. *)
  let type_relocations = ref Native_names.empty and value_relocations = ref Native_names.empty in
  let current_part = ref None in
  (* The aliases of modules that nested modules of the same name hide, by
     the hidden module's path and how many pieces of it are printed: each is
     declared in the module, the scope, where the hidden one is in reach,
     before the module whose body uses it; and those a unit has declared so
     far. An alias names the hidden module as printed when it is declared, so
     a later piece that extends that module needs an alias of its own. *)
  let unit_prefix = ref [] and unit_modules = ref Names.empty in
  let aliases = ref Native_names.empty and declared_aliases = ref Names.empty in
  (* The aliases a unit names, each with the printed path of the piece of
     its scope it is declared in; and, while its interface is written, those
     its implementation named. The interface declares only the public
     pieces, numbered as the implementation numbers them, so it meets fewer
     hidden modules: it takes the implementation's name for the alias of the
     same module in the same printed piece, and never another alias's name,
     which a piece the implementation includes may already declare. *)
  let named = ref [] and implementation_aliases = ref [] in
  let printed_pieces = ref Native_names.empty in
  let work_hook = ref None in
  let module_alias scope name =
    let hidden = String.concat "." (scope @ [name]) in
    let key = hidden ^ "#" ^ string_of_int (Option.value ~default:0 (Native_names.find_opt hidden !printed_pieces)) in
    match Native_names.find_opt key !aliases with
    | Some (_, _, alias) -> alias
    | None ->
        let base = "Root_" ^ String.uncapitalize_ascii name in
        let taken alias = Names.mem alias !unit_modules
          || Native_names.exists (fun _ (_, _, other) -> String.equal other alias) !aliases in
        let piece = List.filteri (fun index _ -> index < List.length scope) !current_printed in
        let implementation = List.find_map (fun (other_piece, other_name, alias) ->
            if other_piece = piece && String.equal other_name name && not (taken alias) then Some alias else None)
            !implementation_aliases in
        let rec fresh index = let alias = if index = 0 then base else base ^ "_" ^ string_of_int index in
          if taken alias || List.exists (fun (_, _, other) -> String.equal other alias) !implementation_aliases
          then fresh (index + 1) else alias in
        let alias = match implementation with Some alias -> alias | None -> fresh 0 in
        aliases := Native_names.add key (scope, name, alias) !aliases;
        named := (piece, name, alias) :: !named;
        alias in
  let root_alias name = module_alias !unit_prefix name in
  let rec starts prefix path = match prefix, path with
    | [], _ -> true
    | x :: prefix, y :: path -> String.equal x y && starts prefix path
    | _ :: _, [] -> false in
  let reference names relocations name =
    Search_control.step control;
    let path = String.split_on_char '.' name in
    let basename = Internal_error.head (List.rev path) in
    let modules = List.rev (Internal_error.tail (List.rev path)) in
    let relocated, modules = match Native_names.find_opt name !relocations with
      | Some (logical, part) when not (starts logical !current_modules) ||
                                  Option.fold ~none:false ~some:((<>) part) !current_part ->
          true, part @ List.filteri (fun index _ -> index >= List.length logical) modules
      | _ -> false, modules in
    let rec shared prefix source target = match source, target with
      | x :: xs, y :: ys when String.equal x y -> shared (prefix @ [x]) xs ys
      | _, target -> prefix, target in
    let common, suffix = shared [] (if relocated then !current_printed else !current_modules) modules in
    let suffix = suffix @ [basename] in
    let first = Internal_error.head suffix in
    let occupied = if List.length suffix = 1 then !names else !module_paths in
    let rec shadows scope =
      if scope = common then false
      else Names.mem (String.concat "." (scope @ [first])) occupied ||
        shadows (List.rev (Internal_error.tail (List.rev scope))) in
    if relocated || not (shadows !current_modules) then String.concat "." suffix
    (* A module that a nested module of the same name hides is reached
       through an alias declared beside it, in the innermost module the
       reference shares with it, before the module whose body uses it. *)
    else if starts !unit_prefix common && List.length suffix > 1
            && List.nth_opt !current_modules (List.length common) <> Some first then
      String.concat "." (module_alias common first :: Internal_error.tail suffix)
    else refuse Problem.FunctionalLayoutShadow
      ("OCaml reference to " ^ name ^ " is shadowed in module " ^ String.concat "." !current_modules ^
       "; rename the shadowing declaration or choose another module placement") in
  let type_reference name = reference type_names type_relocations name
  and value_reference name = reference value_names value_relocations name
  and constructor_reference name = reference constructor_names value_relocations name in
  let scope = ref (Target_path.scope Ocaml ~declared:[]) in
  let spell namespace path = Target_path.render !scope (Target_path.path namespace path) in
  let word_spell path = Target_path.render !scope path in
  let rec ty outer = function
    | Unsigned storage -> Ocaml_word.ocaml_type ~spell:word_spell storage
    | External_type ["bool"] -> spell Type ["Stdlib"; "Bool"; "t"]
    | External_type ["string"] -> spell Type ["Stdlib"; "String"; "t"]
    | External_type path -> spell Type path
    | Variable name -> "'" ^ name
    | Named (name, []) -> type_reference name
    | Named (name, [parameter]) -> ty 91 parameter ^ " " ^ type_reference name
    | Named (name, parameters) -> "(" ^ String.concat ", " (List.map (ty 0) parameters) ^ ") " ^ type_reference name
    | Arrow (domain, range) -> let text = ty 11 domain ^ " -> " ^ ty 10 range in if outer > 10 then "(" ^ text ^ ")" else text in
  (* A label is written in the module of its record, as its type is, so it
     never relies on type-directed selection from out of scope. *)
  let label annotation field = match annotation with
    | Named (name, _) ->
        let path = String.split_on_char '.' (type_reference name) in
        String.concat "." (List.rev (field :: Internal_error.tail (List.rev path)))
    | Variable _ | Arrow _ | External_type _ | Unsigned _ -> field in
  let constructor = function Named_constructor name -> constructor_reference name | Boolean_literal value -> string_of_bool value
    | Option_constructor present -> if present then "Some" else "None"
    | Record_constructor _ | Tuple_constructor | List_constructor _ -> Internal_error.violated "a constructor of this form is written only as a pattern or an expression of its own" in
  let open Pretty in
  (* The layout follows ocamlformat's default profile, so generated code is
     already in the form its readers' tools would give it. *)
  (* Lines broken inside parentheses are indented from the parenthesis, and
     a closing parenthesis may overrun the margin after a group within it
     that ends the line, as ocamlformat lets it, though not in the group
     that contains it. *)
  let parens document = text "(" ^^ align (closed_by ")" document) in
  (* A qualified name too wide for its line breaks as ocamlformat breaks
     one, whose every prefix is a box of its own: before each component that
     would end past the margin, and so before every later one, each starting
     a line at the column of the name. A name leading the first item of a
     broken tuple may end [slack] columns past the margin, as ocamlformat
     does not count the space after the tuple's parenthesis for it. *)
  let longident ?(slack = 0) name = match String.split_on_char '.' name with
    | [] | [_] -> text name
    | first :: rest ->
        choose (fun ~indent:_ ~column ~margin ->
            let margin = margin + slack in
            let rec fitting width = function
              | component :: rest when column + width + 1 + String.length component <= margin ->
                  let earlier, later = fitting (width + 1 + String.length component) rest in
                  component :: earlier, later
              | later -> [], later in
            match fitting (String.length first) rest with
            | _, [] -> text name
            | earlier, later -> align (text (String.concat "." (first :: earlier)) ^^
                concat (List.map (fun component -> hardline ^^ text ("." ^ component)) later))) in
  (* Broken, a tuple closes after its last item when its parenthesis then
     ends with a column to spare, and otherwise on a line of its own under its
     opening parenthesis: ocamlformat decides so from the column alone,
     whatever follows the parenthesis on its line. The tuple breaks with the
     enclosing group; it is a group of its own as {!tuple}. *)
  let tuple_breaks items = match List.rev items with
    | [] -> text "()"
    | last :: earlier ->
        let closing = choose (fun ~indent:_ ~column ~margin ->
            if column + 3 <= margin then text " )" else nest (-2) (hardline ^^ text ")")) in
        align (if_broken (text "( ") (text "(") ^^
          nest 2 (concat (List.map (fun item -> item ^^ closer "," ^^ space) (List.rev earlier)) ^^
            last ^^ if_broken closing (overhang ")"))) in
  let tuple items = group (tuple_breaks items) in
  (* A type too wide for its line breaks as ocamlformat breaks it: a type
     constructor moves under its arguments, several of which then break as a
     tuple, and an arrow breaks after each [->], a parenthesised one
     continuing at the column of its parenthesis. A group, as in
     ocamlformat, fits without room for a closing parenthesis or an arrow
     ending its line. The first argument of a broken tuple of arguments
     stays on one line when it ends a column past the margin, as
     ocamlformat does not count the space after the parenthesis for it. A
     qualified type name breaks as a value's does. *)
  let rec type_document outer value = match[@warning "-4"] value with
    | Named (name, []) -> longident (type_reference name)
    | Named (name, first :: rest) ->
        let arguments = match rest with
          | [] -> type_document 91 first
          | _ :: _ -> tuple_breaks (slack 1 (type_document 0 first) :: List.map (type_document 0) rest) in
        group (align (arguments ^^ space ^^ longident (type_reference name)))
    | Arrow _ ->
        let rec arrows = function
          | Arrow (domain, range) -> type_document 11 domain :: arrows range
          | (Variable _ | Named _ | External_type _ | Unsigned _) as range -> [type_document 10 range] in
        let document = group (separate (overhang " ->" ^^ space) (arrows value)) in
        if outer > 10 then align (text "(" ^^ closed_by ")" document) else document
    | _ -> text (ty outer value) in
  (* A binder the body never reads, or one a later binder shadows, is a wildcard. *)
  let unused_among used fields =
    snd (List.fold_right (fun field (later, fields) -> Names.add field later,
        (if Names.mem field used && not (Names.mem field later) then field else "_") :: fields) fields (Names.empty, [])) in
  let unused body fields = unused_among (local_uses body) fields in
  let pattern form fields = match form with
    | Record_constructor (names, annotation) -> "({ " ^ String.concat "; " (List.map2 (fun name field ->
        if name = field then label annotation name else label annotation name ^ " = " ^ field) names fields) ^
        " } : " ^ ty 0 annotation ^ ")"
    | Tuple_constructor -> (match fields with [] -> "()" | _ -> String.concat ", " fields)
    | List_constructor false -> "[]"
    | List_constructor true -> (match fields with [head; tail] -> head ^ " :: " ^ tail | _ -> Internal_error.violated "a cons pattern has a head and a tail")
    | Named_constructor _ | Boolean_literal _ | Option_constructor _ -> constructor form ^ (match fields with [] -> "" | [field] -> " " ^ field | _ -> " (" ^ String.concat ", " fields ^ ")") in
  (* The operands of a chain of conses, its last tail among them; whether
     the chain is a list literal, ending in the empty list after more than
     one element; and the elements of such a literal. *)
  let rec cons_operands = function[@warning "-4"]
    | Construct (List_constructor true, [head; tail]) -> head :: cons_operands tail
    | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as last -> [last] in
  let list_literal value = match[@warning "-4"] List.rev (cons_operands value) with
    | Construct (List_constructor false, []) :: _ :: _ :: _ -> true
    | _ -> false in
  let literal_elements value = List.rev (Internal_error.tail (List.rev (cons_operands value))) in
  (* [guarded] marks a position whose following text a bare match would
     capture as further cases, such as the body of an enclosing case.
     [leading] is the slack of a name or call that leads the expression, as
     {!longident} and {!Pretty.slack} take it: a call leading the first item
     of a broken tuple stays on one line when it ends that many columns past
     the margin. *)
  let rec expression ?(guarded = false) ?(infix = false) ?(leading = 0) outer value =
    Search_control.step control;
    match[@warning "-4"] value with
    | Construct (Tuple_constructor, [field]) -> expression ~guarded ~leading outer field
    | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
    | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
    | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ ->
    let precedence, document = match[@warning "-4"] value with
      | Local name -> 100, text name
      | Unsigned_input (_, value) -> let level, value = Ocaml_word.render_ranked ~spell:word_spell value in level, text value
      | Word (value, operands) ->
          (* Operands at application precedence are bare in infix and parenthesized as arguments. *)
          let operands = List.map (fun operand -> 90, Pretty.render ~width:max_int (expression 90 operand)) operands in
          let level, value = Ocaml_word.render_ranked ~spell:word_spell ~operands value in level, lines value
      | Global name -> 100, longident ~slack:leading (value_reference name)
      | Decimal_string digits -> 100, text (Printf.sprintf "%S" digits)
      | Integer_literal digits -> 100, text digits
      | External_value path -> 100, text (spell Value path)
      | External_call (path, []) -> 90, text (spell Value path ^ " ()")
      | External_call (path, arguments) -> 90, slack leading (application (text (spell Value path)) arguments)
      | Apply _ ->
          let rec spine value arguments = match value with Apply (f, x) -> spine f (x :: arguments) | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as f -> f, arguments in
          let head, arguments = spine value [] in
          (* The attribute that marks a call as knowingly not a tail call
             belongs to its function. *)
          let named = match head with
            | Local _ | Global _ | External_value _ -> true
            | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | Lambda _ | Construct _ | Let_tuple _
            | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
            | Unsigned_input _ | Word _ | Match _ -> false in
          let head = expression ~leading 90 head in
          90, slack leading (application ~infix ~named
            (if List.memq value !not_tail then text "(" ^^ head ^^ text " [@tailcall false])" else head) arguments)
      (* In parentheses, the body is indented from the parenthesis. *)
      | Lambda _ when outer > 10 ->
          let header, body = lambda value in
          100, align (group (text ("(" ^ header) ^^ nest 2 (space ^^ expression 10 body) ^^ closer ")"))
      | Lambda _ ->
          let header, body = lambda value in
          10, group (text header ^^ nest 2 (space ^^ expression ~guarded 10 body))
      | Conditional _ ->
          (* An [else if] chain is laid out as one: once broken, every [else]
             starts a line. [then] ends the condition's line when it fits
             there, and otherwise starts a line of its own, after the
             condition on the [if] line or, failing that, on lines of its own.
             A conditional as a [then] branch has its own [else], so it
             needs no parentheses, and [else] ends a local definition or a
             match before it. *)
          let rec arms = function
            | Conditional (condition, yes, no) -> let rest, last = arms no in (condition, yes) :: rest, last
            | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
              | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Negate _
              | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as last -> [], last in
          let arms, last = arms value in
          let arm (condition, yes) =
            let condition = group (expression 10 condition) in
            let yes = expression 10 yes in
            let branch = group (nest 2 (space ^^ yes)) in
            choose (fun ~indent:_ ~column ~margin ->
                match flat_width condition with
                | Some width when column + width + 8 <= margin -> text "if " ^^ condition ^^ text " then" ^^ branch
                | Some width when column + width + 3 <= margin -> text "if " ^^ condition ^^ hardline ^^ text "then" ^^ branch
                | _ -> text "if" ^^ nest 2 (hardline ^^ condition) ^^ hardline ^^ text "then" ^^ branch) in
          10, group (separate (space ^^ text "else ") (List.map arm arms) ^^
            space ^^ group (text "else" ^^ nest 2 (space ^^ expression ~guarded 10 last)))
      | Negate value -> 90, application (text (spell Value ["Stdlib"; "not"])) [value]
      (* In parentheses, the operators of a broken chain align with the
         parenthesis, as ocamlformat writes them. *)
      | Equal _ | Conjoin _ | Disjoin _ ->
          let precedence = match value with Equal _ -> 40 | Conjoin _ -> 30 | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Disjoin _ | Unsigned_input _ | Word _ | Match _ -> 20 in
          if outer > precedence then 100, parenthesized_chain value
          else precedence, group (align (operator_chain ~bare:(outer <= 10 && not guarded) value))
      (* A field of an annotated record, as ocamlformat breaks one too wide
         for its line: the field moves to a line of its own, and then the
         annotation, both two columns in from the parenthesis. *)
      | Project (value, field, annotation) -> 100, annotated_field (expression 0 value) field annotation
      | Force (value, field, annotation) ->
          100, annotated_field (application (text (spell Value ["Stdlib"; "Lazy"; "force"])) [value]) field annotation
      | Delay layer -> 90, group (text "lazy" ^^ nest 2 (space ^^ expression 91 layer))
      (* A used local function is defined with its parameters, as an
         ordinary function is; ocamlformat would otherwise lay a broken
         [fun] out one column in from its [let]. *)
      | Let_tuple ([name], (Lambda _ as value), body) when unused body [name] = [name] ->
          let parameters, inner = abstraction_parameters value in
          10, group (text ("let " ^ name ^ " " ^ String.concat " " parameters ^ " =") ^^
            nest 2 (space ^^ expression 0 inner) ^^ space ^^ text "in") ^^ hardline ^^ expression ~guarded 0 body
      | Let_tuple (fields, value, body) ->
          let pattern = match unused body fields with [] -> "()" | fields -> String.concat ", " fields in
          10, group (text ("let " ^ pattern ^ " =") ^^ nest 2 (space ^^ expression 0 value) ^^ space ^^ text "in") ^^
            hardline ^^ expression ~guarded 0 body
      | Construct (List_constructor false, []) -> 100, text "[]"
      (* A chain of conses ending in the empty list after more than one
         element is a list literal, as ocamlformat writes it: on one line, or
         broken with each element on a line of its own, ending with a
         semicolon, between brackets on lines of their own. *)
      | Construct (List_constructor true, [_; _]) when list_literal value ->
          let items = List.map (expression 11) (literal_elements value) in
          100, align (group (text "[" ^^
            nest 2 (space ^^ separate (closer ";" ^^ space) items ^^ if_broken (closer ";") empty) ^^ space ^^ text "]"))
      (* Any other chain of conses is laid out as an operator chain. *)
      | Construct (List_constructor true, [_; _]) ->
          if outer > 50 then 100, parenthesized_chain value
          else 50, group (align (operator_chain value))
      (* A local definition ending a tuple needs no parentheses. *)
      | Construct (Tuple_constructor, fields) -> 100, tuple (tuple_fields fields)
      | Construct (Record_constructor (names, annotation), fields) ->
          let items = List.map2 (fun name field -> match field with
              | Local local when name = local -> longident (label annotation name)
              (* A qualified label breaks on its own, as a name does, and its
                 [=] may end past the margin; the value follows on the line
                 when it fits there. *)
              | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
              | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _
              | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ ->
                  longident (label annotation name) ^^ overhang " =" ^^ group (nest 2 (space ^^ expression 11 field)))
              names fields in
          (* A record too long for its annotation's line leaves the
             annotation a line of its own; broken itself, every field ends
             with a semicolon. *)
          100, group (text "(" ^^ align (group (text "{" ^^
            nest 2 (space ^^ separate (closer ";" ^^ space) items ^^ if_broken (closer ";") empty) ^^ space ^^ text "}") ^^
            nest 1 (space ^^ text ": " ^^ type_document 0 annotation ^^ closer ")")))
      | Construct (form, []) -> 100, longident ~slack:leading (constructor form)
      | Construct (form, [field]) -> 90, group (longident ~slack:leading (constructor form) ^^ nest 2 (space ^^ expression 91 field))
      | Construct (form, fields) ->
          90, group (longident ~slack:leading (constructor form) ^^ nest 2 (space ^^ tuple (tuple_fields fields)))
      (* In parentheses, the cases align with the parenthesis, as
         ocamlformat writes them. *)
      | Match (scrutinee, branches) when guarded || outer > 10 ->
          100, align (text "(" ^^ matching ~parenthesized:true scrutinee branches ^^ text ")")
      | Match (scrutinee, branches) -> 10, matching scrutinee branches in
    (* ocamlformat parenthesizes a constructor outside the box of its
       arguments, and a conditional outside its own box, which fit without
       the closing parenthesis; the enclosing group counts it. *)
    if outer <= precedence then document
    else match[@warning "-4"] value with
      | Construct ((Named_constructor _ | Option_constructor _), _ :: _) | Conditional _ ->
          text "(" ^^ align (document ^^ closer ")")
      | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Negate _ | Conjoin _ | Disjoin _
      | Equal _ | Unsigned_input _ | Word _ | Match _ -> parens document
  (* A chain of one infix operator, laid out as ocamlformat lays one out: a
     run of simple operands fills its lines, and each other operand is alone,
     every operand after the first following its operator and aligned after
     it. Broken, the chain breaks before every run, each line after the first
     starting with the operator at the column where the chain starts. A local
     definition ending the chain needs no parentheses; its operator then takes
     a line of its own. The chain is neither grouped nor aligned: its breaks
     belong to the group the caller puts it in. In parentheses, the
     continuation lines of the first run start a column before the
     parenthesis, as ocamlformat indents them. *)
  (* A chain of operators in parentheses. On one line, its closing
     parenthesis may end a column past the margin when nothing follows it
     on the line, as a tuple's may: ocamlformat does not count it. Broken
     over lines, the chain is closed on its last line when the parenthesis
     fits there, and otherwise on a line of its own under the opening one. *)
  and parenthesized_chain value =
    align (group (text "(" ^^ operator_chain ~parenthesized:true value
                  ^^ if_broken (group (cut ^^ text ")")) (overhang ")")))
  and operator_chain ?(parenthesized = false) ?(bare = parenthesized) value =
    let operand first level value = match value with
      | Apply _ when not first -> expression ~infix:true level value
      | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> align (expression level value) in
    (* A local definition ending a chain of conjunctions or disjunctions is
       bare, and so is a match where nothing follows the chain that its
       cases would take in, as ocamlformat writes them. *)
    let rec split operator = function
      | (Conjoin (value, (Let_tuple _ as last)) | Disjoin (value, (Let_tuple _ as last))) as chain
        when operator chain -> [value], Some (expression 10 last)
      | (Conjoin (value, (Match _ as last)) | Disjoin (value, (Match _ as last))) as chain
        when bare && operator chain -> [value], Some (expression 10 last)
      | (Conjoin (value, rest) | Disjoin (value, rest)) as chain when operator chain ->
          let earlier, last = split operator rest in value :: earlier, last
      | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
        | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
        | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as value -> [value], None in
    let symbol, operands, last = match[@warning "-4"] value with
      | Equal (equality, left, right) ->
          (match equality with Structural -> "=" | Physical -> "=="),
          [left, operand true 41 left; right, operand false 41 right], None
      (* A local definition, match or conditional ending a chain of conses
         keeps its parentheses. *)
      | Construct (List_constructor true, _) ->
          let rec split = function[@warning "-4"]
            | Construct (List_constructor true, [head; tail]) -> let earlier, last = split tail in head :: earlier, last
            | (Let_tuple _ | Match _ | Conditional _) as last -> [], Some (align (expression 50 last))
            | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
              | External_value _ | Lambda _ | Construct _ | Project _ | Force _ | Delay _
              | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _) as last -> [last], None in
          let earlier, last = split value in
          let count = List.length earlier in
          "::", List.mapi (fun index value ->
              value, operand (index = 0) (if index = count - 1 && Option.is_none last then 50 else 51) value) earlier, last
      | Conjoin _ ->
          let earlier, last = split (function Conjoin _ -> true | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> false) value in
          "&&", List.mapi (fun index value -> value, operand (index = 0) 31 value) earlier, last
      | Disjoin _ ->
          (* A conjunction among disjuncts is parenthesized when it fits on
             one line, and otherwise only aligned after its operator, as
             ocamlformat writes it. *)
          let rec ends_in_definition = function
            | Conjoin (_, Let_tuple _) -> true
            | Conjoin (_, rest) -> ends_in_definition rest
            | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
            | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _
            | Conditional _ | Negate _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> false in
          (* A conjunction ending in a local definition is always
             parenthesized before a later disjunct, which the definition's
             body would otherwise take in. *)
          let disjunct first final value = match value with
            | Conjoin _ when not final && ends_in_definition value ->
                align (closed_by ")" (group (text "(" ^^ operator_chain ~parenthesized:true value)))
            | Conjoin _ -> group (if_broken empty (text "(") ^^ align (operator_chain value) ^^ if_broken empty (text ")"))
            | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
            | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _
            | Conditional _ | Negate _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> operand first 21 value in
          let earlier, last = split (function Disjoin _ -> true | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> false) value in
          let count = List.length earlier in
          "||", List.mapi (fun index value ->
              value, disjunct (index = 0) (Option.is_none last && index = count - 1) value) earlier, last
      | _ -> invalid_arg "Ocaml_functional.operator_chain" in
    (* Consecutive simple operands share a run. *)
    let runs = List.rev_map List.rev (List.fold_left (fun runs (value, document) ->
        let operand = simple value document, document in
        match runs with
        | (((true, _) :: _) as run) :: rest when fst operand -> (operand :: run) :: rest
        | _ -> [operand] :: runs) [] operands) in
    let run first operands =
      let words = List.mapi (fun index (_, document) ->
          if first && index = 0 then document else text (symbol ^ " ") ^^ document) operands in
      align (if first && parenthesized then nest (-2) (fill words) else fill words) in
    (* A final local definition, match or conditional follows its operator,
       on the line of the operator when it fits there and otherwise on the
       next, under the operator. *)
    separate space (List.mapi (fun index operands -> run (index = 0) operands) runs) ^^
      Option.fold ~none:empty ~some:(fun last -> space ^^ align (group (text symbol ^^ space ^^ last))) last
  (* An operand that ocamlformat counts as simple, in a chain or as an
     argument: an atom, a constructor of a trivial argument, or a selection;
     or, narrower than a third of the margin, an application, negation or
     infix operation on trivial operands, or a tuple or cons of them. *)
  and simple value document =
    let rec trivial = function[@warning "-4"]
      | Local _ | Global _ | External_value _ | Decimal_string _ | Integer_literal _ | Construct (_, []) | Project _
      | Force _ -> true
      | Construct ((Option_constructor _ | Named_constructor _), [value]) | Negate value -> trivial value
      | Apply _ | External_call _ | Lambda _ | Construct _ | Let_tuple _ | Delay _ | Conditional _ | Conjoin _
      | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> false in
    let narrow () = Option.fold ~none:false ~some:(fun width -> 3 * width < 80) (flat_width document) in
    match[@warning "-4"] value with
    | Construct ((Option_constructor _ | Named_constructor _), [value]) -> trivial value
    | Construct (List_constructor true, _) -> List.for_all trivial (cons_operands value) && narrow ()
    | Construct ((Tuple_constructor | List_constructor _), values) | External_call (_, values) ->
        List.for_all trivial values && narrow ()
    | Negate value -> trivial value && narrow ()
    | Equal (_, left, right) | Conjoin (left, right) | Disjoin (left, right) -> trivial left && trivial right && narrow ()
    | Apply _ ->
        let rec spine = function Apply (f, x) -> trivial x && spine f | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as f -> trivial f in
        spine value && narrow ()
    | value -> trivial value
  (* A local definition, an abstraction or a conditional ending a tuple
     needs no parentheses. A name or call leading the first item, after the
     parenthesis of a broken tuple, has a column's slack. *)
  and tuple_fields fields =
    let count = List.length fields in
    List.mapi (fun index field -> match field with
        | (Let_tuple _ | Lambda _ | Conditional _) when index = count - 1 -> expression 10 field
        | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
        | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _
        | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> expression ~leading:(if index = 0 then 1 else 0) 11 field) fields
  (* [(value : annotation).field]. A broken value is indented from its own
     first column, after the parenthesis, as ocamlformat indents it. *)
  and annotated_field value field annotation =
    group (align (group (text "(" ^^ align value ^^ nest 2 (space ^^ text ": " ^^ type_document 0 annotation) ^^ text ")") ^^
      nest 2 (cut ^^ text ("." ^ label annotation field))))
  (* The parameters of nested abstractions, [_] where the body does not use
     one, and their body. *)
  and abstraction_parameters value =
    let rec collect names = function
      | Lambda (name, body) -> collect (name :: names) body
      | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
        | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _
        | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as body -> List.rev names, body in
    let names, body = collect [] value in
    unused body names, body
  (* The header [fun x y ->] of nested abstractions, and their body. *)
  and lambda value =
    let names, body = abstraction_parameters value in
    "fun " ^ String.concat " " names ^ " ->", body
  (* An application broken as ocamlformat breaks one: runs of simple
     arguments fill lines, the first of them on the line of the function, and
     every other argument takes a line of its own; a final abstraction after
     atoms stays on the first line, with its body indented under it. After an
     infix operator starting its line, the application aligns with its first
     column, and the body of a final abstraction whose header fits on that
     line is indented from the operator instead. A function that is not
     [named], such as a parenthesised local definition, may span lines, so
     its first argument starts a line of its own once the application
     breaks. *)
  and application ?(infix = false) ?(named = true) head values =
    let atom = function
      | Local _ | Global _ | External_value _ | Decimal_string _ | Integer_literal _ | Construct (_, []) -> true
      | Apply _ | External_call _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _
      | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> false in
    let applied value = match[@warning "-4"] value with
      | Apply _ ->
          let rec spine value = match value with Apply (f, x) -> atom x && spine f | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as f -> atom f in
          spine value
      | External_call (_, arguments) -> List.for_all atom arguments
      | _ -> false in
    (* An argument that ocamlformat counts as simple, as an operand is, and
       that fits on a line of its own, as ocamlformat lays it out alone. *)
    let grouped value document =
      simple value document && Option.fold ~none:false ~some:(fun width -> width <= 80) (flat_width document) in
    let arguments () =
      let _, items = List.fold_left (fun (previous, items) value ->
          let document = expression 91 value in
          let grouped = grouped value document in
          grouped, (if previous && grouped then group (space ^^ document) else space ^^ document) :: items)
          (named, []) values in
      group (head ^^ nest 2 (concat (List.rev items))) in
    match List.rev values with
    (* After atoms and applications of atoms, however wide, a final function
       fills the lines with them: each of them, and then the function's
       header, continues the line when it fits there and otherwise starts the
       next. Its body is indented under the head. *)
    | (Lambda _ as last) :: earlier when List.for_all (fun value -> atom value || applied value) earlier ->
        let header, body = lambda last in
        let opening = head ^^ nest 2 (concat (List.map (fun value -> group (space ^^ expression 91 value)) (List.rev earlier)) ^^
            group (space ^^ text ("(" ^ header))) in
        (* A body that fits after a header starting its own line stays on
           that line. *)
        let body = group (nest 4 (space ^^ expression 10 body) ^^ closer ")") in
        if not infix then group (opening ^^ body)
        else group (choose (fun ~indent:_ ~column ~margin -> match flat_width opening with
            | Some width when column + width <= margin -> align opening ^^ body
            | _ -> align (opening ^^ body)))
    | _ when infix -> align (arguments ())
    | [] | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) :: _ -> arguments ()
  and matching ?(parenthesized = false) scrutinee branches =
    let case (form, fields, body) =
      let fields = unused body fields in
      (* A body ending in a nested match, directly or as the last branch
         of a conditional or the body of a local definition, opens its
         parenthesis after the arrow and closes it on its last line when it
         fits there, and otherwise on a line of its own. *)
      let rec ends_in_match = function
        | Match _ -> true
        | Conditional (_, _, last) | Let_tuple (_, _, last) -> ends_in_match last
        (* A chain of conjunctions or disjunctions ends with a bare match or
           local definition there. *)
        | Conjoin (_, (Conjoin _ as rest)) | Disjoin (_, (Disjoin _ as rest)) -> ends_in_match rest
        | Conjoin (_, (Match _ | Let_tuple _ as last)) | Disjoin (_, (Match _ | Let_tuple _ as last)) -> ends_in_match last
        | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
        | External_value _ | Lambda _ | Construct _ | Project _ | Force _ | Delay _ | Negate _ | Conjoin _
        | Disjoin _ | Equal _ | Unsigned_input _ | Word _ -> false in
      let body = if ends_in_match body then text " (" ^^ nest 4 (space ^^ expression 10 body ^^ group (cut ^^ text ")"))
        else nest 4 (space ^^ expression ~guarded:true 10 body) in
      (* A constructor pattern too wide for its line moves its arguments to
         the next, and breaks them as a tuple when they do not fit there
         either; an arrow that does not fit after the pattern starts a line
         of its own under it. *)
      let header = match[@warning "-4"] form, fields with
        | Named_constructor _, _ :: _ :: _ ->
            let arguments = group (align (if_broken (text "( ") (text "(") ^^
                nest 2 (separate (text "," ^^ space) (List.map text fields)) ^^ if_broken (text " )") (text ")"))) in
            group (align (group (longident (constructor form) ^^ nest 2 (space ^^ arguments)) ^^ group (space ^^ text "->")))
        (* An annotated record pattern too wide for its line puts its
           annotation on the next, two columns in from the parenthesis; a
           record too wide for its own line then breaks as a docked record,
           each field on a line of its own ending with a semicolon. The
           colon after the record may overrun the margin. *)
        | Record_constructor (names, annotation), _ ->
            let items = List.map2 (fun name field ->
                text (if name = field then label annotation name else label annotation name ^ " = " ^ field)) names fields in
            let record = align (group (text "{" ^^
                nest 2 (space ^^ separate (text ";" ^^ space) items ^^ if_broken (text ";") empty) ^^ space ^^ text "}")) in
            group (align (group (text "(" ^^ record ^^ overhang " :" ^^ nest 2 (space ^^ text (ty 0 annotation)) ^^ text ")") ^^
              group (space ^^ text "->")))
        | _ -> text (pattern form fields ^ " ->") in
      group (header ^^ body) in
    (* ocamlformat keeps cases on one line only with two columns to spare,
       of which the closing parenthesis of a tuple ending the last case may
       take one. *)
    let spare = match[@warning "-4"] List.rev branches with
      | (_, _, Construct ((Tuple_constructor | Named_constructor _ | Option_constructor _), _ :: _ :: _)) :: _
      | (_, _, Construct ((Named_constructor _ | Option_constructor _), [Construct (Tuple_constructor, _ :: _ :: _)])) :: _ -> 1
      | _ -> 2 in
    (* A scrutinee too long for the line of [match] and [with] takes lines
       of its own between them, indented from [match] and with [with] under
       it, even when a parenthesis before [match] aligns the cases. [with]
       closes a local definition, conditional, abstraction or match there,
       so ocamlformat writes one without parentheses. *)
    let level = match[@warning "-4"] scrutinee with Let_tuple _ | Conditional _ | Lambda _ | Match _ -> 10 | _ -> 11 in
    group (group (nest (if parenthesized then 1 else 0)
        (text "match" ^^ nest 2 (space ^^ expression level scrutinee) ^^ space ^^ text "with")) ^^
      space ^^ if_broken (text "| ") empty ^^
      separate (space ^^ text "| ") (List.map case branches) ^^ reserve spare) in
  let documentation document =
    let comment, rendered = Doc_ir.ocaml_doc ~linker document in
    notices := List.rev_append rendered !notices; comment in
  (* An [ocaml.doc] payload as ocamlformat breaks a long string literal: at
     its spaces with a continuation backslash, and after each newline. *)
  let literal payload =
    let body = String.sub payload 1 (String.length payload - 2) and length = String.length payload - 2 in
    let tokens = ref [] and current = Buffer.create 64 and newline = ref false in
    let push token = if Buffer.length current > 0 then begin
        tokens := `Word (Buffer.contents current) :: !tokens; Buffer.clear current end;
      Option.iter (fun token -> tokens := token :: !tokens) token in
    (* Leading spaces after a newline are significant, so no line continues there. *)
    let rec scan index =
      if index < length then
        let character = body.[index] in
        if !newline && character <> ' ' && not (character = '\\' && index + 1 < length && body.[index + 1] = 'n') then
          push (Some `Continue);
        if character = '\\' && index + 1 < length then begin
          newline := body.[index + 1] = 'n';
          Buffer.add_char current character; Buffer.add_char current body.[index + 1]; scan (index + 2)
        end else if character = ' ' && not !newline && Buffer.length current > 0 && index + 1 < length && body.[index + 1] <> ' ' then begin
          push (Some `Space); scan (index + 1)
        end else begin
          newline := false; Buffer.add_char current character; scan (index + 1)
        end in
    scan 0; push None;
    let rec layout = function
      | [] -> empty
      | `Word word :: rest -> text word ^^ layout rest
      | `Space :: `Word word :: rest -> group (if_broken (text " \\") (text " ") ^^ cut ^^ text word) ^^ layout rest
      | `Space :: rest -> text " " ^^ layout rest
      | `Continue :: rest -> text "\\" ^^ hardline ^^ layout rest in
    text "\"" ^^ nest 1 (layout (List.rev !tokens)) ^^ text "\"" in
  let attribute marker payload = group (text ("[" ^ marker ^ "ocaml.doc") ^^ nest 2 (space ^^ literal payload) ^^ text "]") in
  (* Variant types and values carry their comment before them; ocamlformat
     moves those of abbreviations, records and specifications after them. An
     attribute follows its item, on a line of its own when it does not fit. *)
  let before document item = match Option.map documentation document with
    | None -> item
    | Some (Doc_ir.Comment comment) -> comment ^^ hardline ^^ item
    | Some (Attribute payload) -> item ^^ group (space ^^ attribute "@@" payload) in
  let after document item = match Option.map documentation document with
    | None -> item
    | Some (Doc_ir.Comment comment) -> item ^^ hardline ^^ comment
    | Some (Attribute payload) -> item ^^ group (space ^^ attribute "@@" payload) in
  let member document item = match Option.map documentation document with
    | None -> item
    | Some (Doc_ir.Comment comment) -> group (item ^^ nest 4 (break "  " ^^ comment))
    | Some (Attribute payload) -> group (item ^^ nest 4 (space ^^ attribute "@" payload)) in
  (* The last field of a record type ends with a semicolon only in a broken
     record, and ocamlformat does not count that semicolon against the
     margin: a comment following on the field's line may end a column past
     it. *)
  let last_field document item = match Option.map documentation document with
    | None -> item ^^ if_broken (text ";") empty
    | Some (Doc_ir.Comment comment) ->
        let flat = item ^^ text "  " ^^ comment in
        if_broken (choose (fun ~indent:_ ~column ~margin -> match flat_width flat with
            | Some width when column + width <= margin -> text (Pretty.render ~width:max_int (item ^^ text ";  " ^^ comment))
            | _ -> item ^^ text ";" ^^ nest 4 (hardline ^^ comment))) flat
    | Some (Attribute payload) -> group (item ^^ text ";" ^^ nest 4 (space ^^ attribute "@" payload)) in
  (* Whether a declaration's comment follows it, rather than preceding it. *)
  let comment_follows (datatype : datatype) = match datatype.form with
    | Variant -> false
    | Boolean_alias | Tuple_alias | Option_alias | List_alias | Array_alias _ | Record_type _ | Lazy_alias _ -> true in
  let datatype_group interface group =
    let group = List.filter (fun (datatype : datatype) -> not interface || datatype.destination.visibility = Layout.Public) group in
    List.mapi (fun index (datatype : datatype) ->
        let parameters = match datatype.parameters with [] -> "" | [name] -> "'" ^ name ^ " "
          | names -> "(" ^ String.concat ", " (List.map (fun name -> "'" ^ name) names) ^ ") " in
        let prefix nonrecursive = (if index > 0 then "and " else if nonrecursive then "type nonrec " else "type ") ^
          parameters ^ datatype.name ^ " =" in
        (* An abbreviation of a native type, whose own name does not capture
           its right-hand side under [nonrec]. *)
        let abbreviation target =
          let outer = !scope in
          scope := Target_path.without outer (Type, datatype.name);
          let target = target () in
          scope := outer;
          let nonrecursive = List.mem datatype.name (String.split_on_char ' ' target) in
          let sections = List.filter_map (fun (name, _, document) -> Option.map (fun document -> name, document) document)
              datatype.constructors in
          after (Doc_ir.with_sections datatype.documentation sections) (text (prefix nonrecursive ^ " " ^ target)) in
        match datatype.form, datatype.constructors with
          | Lazy_alias layer, _ -> after datatype.documentation (text (prefix false ^ " " ^ ty 91 layer ^ " " ^ spell Type ["Stdlib"; "Lazy"; "t"]))
          | Boolean_alias, _ -> abbreviation (fun () -> spell Type ["Stdlib"; "Bool"; "t"])
          | Array_alias element, _ ->
              abbreviation (fun () -> ty 91 element ^ " " ^ spell Type (Ocaml_array.path array_representation "t"))
          | List_alias, constructors ->
              (match List.find_opt (fun (_, fields, _) -> List.length fields = 2) constructors with
               | Some (_, [element; _], _) -> abbreviation (fun () -> ty 91 element ^ " " ^ spell Type ["Stdlib"; "List"; "t"])
               | _ -> Internal_error.violated "a list alias has a constructor of two fields")
          | Tuple_alias, [_, fields, _] ->
              abbreviation (fun () -> match fields with [] -> spell Type ["Stdlib"; "Unit"; "t"] | [field] -> ty 0 field
                | _ -> String.concat " * " (List.map (ty 11) fields))
          | Tuple_alias, _ -> Internal_error.violated "a tuple alias has one constructor"
          | Option_alias, constructors ->
              (match List.find_opt (fun (_, fields, _) -> fields <> []) constructors with
               | Some (_, [field], _) -> abbreviation (fun () -> ty 91 field ^ " " ^ spell Type ["Stdlib"; "Option"; "t"])
               | _ -> Internal_error.violated "an option alias has a constructor of one field")
          | Record_type fields, [_, types, _] ->
              let count = List.length fields in
              let fields = List.mapi (fun position ((name, document), field_type) ->
                  let item = text (name ^ " : " ^ ty 0 field_type) in
                  if position = count - 1 then last_field document item else member document (item ^^ text ";"))
                  (List.combine fields types) in
              let sections = List.filter_map (fun (name, _, document) -> Option.map (fun document -> name, document) document)
                  datatype.constructors in
              after (Doc_ir.with_sections datatype.documentation sections)
                (Pretty.group (text (prefix false ^ " {") ^^ nest 2 (space ^^ separate space fields) ^^ space ^^ text "}"))
          | Record_type _, _ -> Internal_error.violated "a record type has one constructor"
          | Variant, _ ->
              let constructors = List.map (fun (name, fields, document) ->
                  (* Fields too long for the constructor's line follow its
                     [of] on their own, and then each on a line of its own
                     beginning with its [*], as ocamlformat writes them. *)
                  member document (if fields = [] then text name else
                    Pretty.group (text (name ^ " of") ^^ nest 4 (space ^^
                      Pretty.group (separate (space ^^ text "* ") (List.map (type_document 11) fields))))))
                  datatype.constructors in
              before datatype.documentation (Pretty.group (text (prefix false) ^^
                nest 2 (space ^^ if_broken (text "| ") empty ^^ separate (space ^^ text "| ") constructors) ^^ reserve 2)))
      group |> List.mapi (fun index item -> index, item) |> List.fold_left (fun found (index, item) ->
        (* A comment between two declarations of a recursive group is set
           apart by a blank line from the one it does not document, as
           ocamlformat writes it; otherwise the compiler cannot tell which
           of them it documents. *)
        if index = 0 then item
        else
          let previous = Internal_error.nth group (index - 1) and current = Internal_error.nth group index in
          let comment_between = (Option.is_some previous.documentation && comment_follows previous)
                                || (Option.is_some current.documentation && not (comment_follows current)) in
          found ^^ (if comment_between then blank_line else hardline) ^^ item) empty in
  (* A function type too long for its line puts each argument type on a line
     of its own, ending with its arrow. *)
  let signature = type_document 0 in
  (* A recursive definition with a self call as the one recursive argument of
     a constructor in tail position is transformed by the compiler into a
     loop that fills the constructor in place: [map] and [append] then run in
     constant stack. A constructor with two recursive arguments, such as a
     tree's, would be ambiguous, and leaves the definition as it is. The
     transformed definition fills its result in place from every tail
     position and from the recursive argument of such a constructor, so a
     call of another function there cannot be a tail call; these calls are
     returned, to be marked as knowingly not tail calls. *)
  let tail_mod_cons definition =
    let rec head = function Apply (callee, _) -> head callee | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as value -> value in
    let self = function Apply _ as value -> head value = Global (qualified definition.destination) | Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> false in
    let rec mentions value = self value || match value with
      | Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_value _ | Unsigned_input _ -> false
      | Apply (callee, argument) -> mentions callee || mentions argument
      | External_call (_, values) | Construct (_, values) | Word (_, values) -> List.exists mentions values
      | Lambda (_, body) | Negate body | Project (body, _, _) | Force (body, _, _) | Delay body -> mentions body
      | Let_tuple (_, value, body) | Conjoin (value, body) | Disjoin (value, body) | Equal (_, value, body) ->
          mentions value || mentions body
      | Conditional (condition, yes, no) -> mentions condition || mentions yes || mentions no
      | Match (value, branches) -> mentions value || List.exists (fun (_, _, body) -> mentions body) branches in
    (* Whether a position the transformed definition fills holds a
       transformable constructor, whether one is ambiguous, and the calls of
       other functions there. *)
    let join (found, ambiguous, calls) (found', ambiguous', calls') = found || found', ambiguous || ambiguous', calls @ calls' in
    let rec tail = function[@warning "-4"]
      | Match (_, branches) -> List.fold_left (fun outcome (_, _, body) -> join outcome (tail body)) (false, false, []) branches
      | Conditional (_, yes, no) -> join (tail yes) (tail no)
      | Let_tuple (_, _, body) -> tail body
      | Construct ((Named_constructor _ | List_constructor true | Option_constructor true), values) ->
          (match List.filter mentions values with
           | [] -> false, false, []
           | [value] -> if self value then true, false, [] else tail value
           | _ -> false, true, [])
      | Apply _ as call when not (self call) -> false, false, [call]
      | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Lambda _ | Construct _ | Project _ | Force _ | Delay _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
      | Unsigned_input _ | Word _ -> false, false, [] in
    match tail definition.body with
    | true, false, calls when definition.recursive -> Some calls
    | _ -> None in
  (* What each definition returns physically, as an [identity] of its
     parameters, by its qualified name, with its number of parameters. An
     update of a linear array returns the array it updates, so a definition
     returns its parameter when each of its results is that parameter, such
     an update of it, or the same of a call of a definition returning the
     argument it is given; a tuple of such values returns them as its
     components. This is the greatest fixed point over all definitions: a
     recursive call is taken to return what its definition is being shown
     to, which holds of every call that returns, by induction on its depth. *)
  let updates = if program.in_place then List.map (Ocaml_array.path Ocaml_array.Linear) ["set"; "push"] else [] in
  let returns =
    let rec definitions nodes = List.concat_map (function
        | Ocaml_scope.Declaration (Definitions group) -> group
        | Declaration (Datatypes _) -> []
        | Module (_, children) | Part (_, _, children) -> definitions children) nodes in
    let all = List.concat_map (fun (unit : compilation_unit) -> definitions unit.declarations) program.units in
    let table = Hashtbl.create 256 in
    List.iter (fun (definition : definition) ->
        Hashtbl.replace table (qualified definition.destination) (List.length definition.parameters, Unknown)) all;
    let parameters (definition : definition) =
      List.fold_left (fun (environment, index) name -> Native_names.add name (Parameter index) environment, index + 1)
        (Native_names.empty, 0) definition.parameters |> fst in
    let changed = ref true in
    while !changed do
      changed := false;
      List.iter (fun (definition : definition) ->
          Search_control.step control;
          let name = qualified definition.destination in
          let arity, before = Hashtbl.find table name in
          let after = meet before
              (identity_of ~updates ~returned:(Hashtbl.find_opt table) (parameters definition) definition.body) in
          if after <> before then begin changed := true; Hashtbl.replace table name (arity, after) end) all
    done;
    Hashtbl.find_opt table in
  (* A recursive definition wider than the argument registers that hands
     some of its parameters on unchanged to every self call, each of them
     saturated, keeps those parameters out of its iterations: it is written
     as a function of all its parameters whose body is a local loop over the
     others, closed over the unchanged ones and applied to them at once. An
     iteration then passes only the arguments that change, so fewer of them
     travel through memory. A loop whose arguments fit the registers is left
     as it is: they cost it no memory traffic, and a local loop would only
     add a closure each time the definition is entered. An argument is
     unchanged when it is the parameter itself, as [returns] finds, so an
     array updated in place is unchanged. The lowering sequences a call's
     computed operands, leaving at most one in the call beside inert ones,
     so a computed argument that a self call drops is evaluated just before
     the call without reordering any effect. The result is the positions of
     the parameters that change and the loop's body, its self calls applied
     to the changing arguments alone; [None] when the definition fits the
     registers, no parameter is unchanged or none changes, the definition is
     used other than by saturated self calls, one of which would drop a
     computed argument beside another, a parameter is the unit pattern, or
     the body binds the definition's own name, which then could not name the
     loop. *)
  let loop_invariants definition =
    (* The integer argument registers of OCaml 5's arm64 convention on macOS
       and of its s390x one, the fewest of its native targets: amd64 passes
       ten and the others sixteen. A call passes further arguments through
       memory. *)
    let argument_registers = 8 in
    let self = Global (qualified definition.destination) in
    let parameters = Array.of_list definition.parameters in
    let arity = Array.length parameters in
    let identity = identity_of ~updates ~returned:returns in
    let unchanged = Array.make arity true and calls = ref 0 and saturated = ref true in
    (* Reading a bound value or a literal, or building a closure or a value
       of such parts, has no effect. *)
    let rec computed = function
      | Local _ | Decimal_string _ | Integer_literal _ | External_value _ | Lambda _ -> false
      | Construct (_, fields) -> List.exists computed fields
      | Global _ | Apply _ | External_call _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _
      | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> true in
    let rec spine value arguments = match value with Apply (f, x) -> spine f (x :: arguments) | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as f -> f, arguments in
    let rec visit environment value = match value with
      | Apply _ ->
          let head, arguments = spine value [] in
          if head = self then begin
            incr calls;
            if List.length arguments < arity then saturated := false;
            List.iteri (fun index argument ->
                if index < arity && identity environment argument <> Parameter index then unchanged.(index) <- false)
              arguments
          end
          else visit environment head;
          List.iter (visit environment) arguments
      | Global _ when value = self -> saturated := false
      | Lambda (name, body) -> visit (Native_names.add name Other environment) body
      | Let_tuple ([name], value, body) ->
          visit environment value; visit (Native_names.add name (identity environment value) environment) body
      | Let_tuple (names, value, body) ->
          visit environment value; visit (bind_components environment names (identity environment value)) body
      | Match (value, branches) ->
          visit environment value;
          List.iter (fun (_, fields, body) -> visit (bind_components environment fields Other) body) branches
      | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _
        | Construct _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
        | Unsigned_input _ | Word _) as value -> ignore (map_children (fun child -> visit environment child; child) value) in
    visit (snd (Array.fold_left (fun (index, environment) name ->
        index + 1, Native_names.add name (Parameter index) environment) (0, Native_names.empty) parameters))
      definition.body;
    let changing = List.filter (fun index -> not unchanged.(index)) (List.init arity Fun.id) in
    if arity <= argument_registers || not definition.recursive || not !saturated || !calls = 0 || changing = []
       || List.length changing = arity || Array.mem unit_parameter parameters
       || List.mem definition.name (definition.parameters @ binders definition.body) then None
    else
      let loop = Local definition.name and reordered = ref false in
      let rec rewrite value = match value with
        | Apply _ ->
            let head, arguments = spine value [] in
            let arguments = List.map rewrite arguments in
            if head = self then begin
              let kept index _ = index >= arity || not unchanged.(index) in
              let dropped = List.filteri (fun index argument -> not (kept index argument) && computed argument) arguments in
              if dropped <> [] && List.length (List.filter computed arguments) > 1 then reordered := true;
              List.fold_left (fun body argument -> Let_tuple (["_"], argument, body))
                (List.fold_left (fun f x -> Apply (f, x)) loop (List.filteri kept arguments)) dropped
            end
            else List.fold_left (fun f x -> Apply (f, x)) (rewrite head) arguments
        | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _
          | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
          | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as value -> map_children rewrite value in
      let body = rewrite definition.body in
      if !reordered then None else Some (changing, body) in
  let definition ?keyword interface definition =
    (* OCaml infers the type of a binding, but its public signature may
       refer to a module hidden by a nested module of the same name.
       Reserve the alias in the implementation at the binding's scope,
       even when the body itself never mentions that module. *)
    if not interface && definition.destination.visibility = Layout.Public then
      ignore (signature definition.signature);
    if interface && definition.destination.visibility <> Layout.Public then None
    else if interface then
      Some (after definition.documentation
        (group (text ("val " ^ definition.name ^ " :") ^^ nest 2 (space ^^ signature definition.signature))))
    else
      (* Parameters that do not fit fill the following lines, four columns
         in, and so does the [=] after them: ocamlformat moves it alone to
         the next line when the last parameter fits but it does not. One
         the body never reads keeps its name, marked unused by a leading
         underscore. *)
      let parameter name shown =
        if name = unit_parameter then name
        else if shown = "_" && not (String.starts_with ~prefix:"_" name) then "_" ^ name else shown in
      let parameters names shown =
        nest 4 (concat (List.map (fun parameter -> group (space ^^ text parameter)) (List.map2 parameter names shown @ ["="]))) in
      let charged body = match !work_hook with
        | Some path when definition.recursive && definition.parameters <> [] ->
            text ("let () = " ^ spell Value path ^ " () in") ^^ hardline ^^ body
        | _ -> body in
      let tail = match keyword with Some _ -> None | None -> tail_mod_cons definition in
      let loop = match keyword, tail with None, None -> loop_invariants definition | _ -> None in
      match loop with
      | Some (changing, body) ->
          (* The loop is charged on each entry, as the definition was. *)
          let names = List.map (Internal_error.nth definition.parameters) changing in
          let used = Names.union (local_uses body) (Names.of_list names) in
          let header = text ("let " ^ definition.name) ^^
            parameters definition.parameters (unused_among used definition.parameters) in
          let inner = group (text ("let rec " ^ definition.name) ^^ parameters names (unused body names) ^^
            nest 2 (space ^^ charged (expression 0 body))) in
          let call = application (text definition.name) (List.map (fun name -> Local name) names) in
          Some (before definition.documentation
            (group (header ^^ nest 2 (space ^^ inner ^^ hardline ^^ text "in" ^^ hardline ^^ call))))
      | None ->
      let keyword = match keyword with
        | Some keyword -> keyword
        | None -> match tail with
          | Some calls -> not_tail := calls; "let[@tail_mod_cons] rec "
          | None -> if definition.recursive then "let rec " else "let " in
      let header = text (keyword ^ definition.name) ^^
        parameters definition.parameters (unused definition.body definition.parameters) in
      let body = expression 0 definition.body in
      not_tail := [];
      Some (before definition.documentation (group (header ^^ nest 2 (space ^^ charged body)))) in
  (* ocamlformat separates items by an empty line, except consecutive
     one-line items of the same kind; [include], [open] and a module
     declaration are of one kind, though a module type is not. *)
  let join items =
    let kind item = match String.split_on_char ' ' item with
      | "module" :: "type" :: _ -> "module type"
      | ("include" | "open" | "module") :: _ -> "module"
      | word :: _ -> word
      | [] -> "" in
    let single item = not (String.contains item '\n') in
    let rec go = function
      | first :: (second :: _ as rest) ->
          first ^ (if single first && single second && kind first = kind second then "\n" else "\n\n") ^ go rest
      | [item] -> item
      | [] -> "" in
    go items in
  let indent text = String.split_on_char '\n' text |> List.map (fun line -> if line = "" then "" else "  " ^ line) |> String.concat "\n" in
  (* A module placed in pieces, as parts of its parent or within them,
     includes the piece of it printed before, which holds every earlier one;
     [pieces] maps each logical module to its latest printed path. *)
  let earlier interface logical here = match List.assoc_opt logical !pieces with
    | None -> []
    | Some printed ->
        let rec relative source target = match source, target with
          | x :: source, y :: target when String.equal x y -> relative source target
          | _, target -> target in
        let path = String.concat "." (relative (List.rev (Internal_error.tail (List.rev here))) printed) in
        [if interface then "include module type of struct\n  include " ^ path ^ "\nend" else "include " ^ path] in
  (* Count a printed piece of a logical module: an alias of it declared
     before this piece names the module without it. *)
  let printed_piece logical =
    printed_pieces := Native_names.update (String.concat "." logical)
        (fun count -> Some (1 + Option.value ~default:0 count)) !printed_pieces in
  (* The aliases a body just rendered needs in this scope, not yet
     declared, precede the module or part of one that it belongs to. *)
  let needed_aliases prefix =
    Native_names.bindings !aliases |> List.filter_map (fun (_, (scope, name, alias)) ->
        if scope <> prefix || Names.mem alias !declared_aliases then None
        else (declared_aliases := Names.add alias !declared_aliases;
              Some ("module " ^ alias ^ " = " ^ name))) in
  let rec items interface prefix printed depth nodes =
    let render document = Pretty.render ~width:(80 - 2 * depth) document in
    List.concat_map (fun node ->
        Search_control.step control;
        current_modules := prefix; current_printed := printed;
        match node with
        | Ocaml_scope.Declaration (Datatypes group) ->
            List.iter (fun (datatype : datatype) ->
                if not interface || datatype.destination.visibility = Layout.Public then begin
                  register type_names datatype.destination;
                  if (match datatype.form with
                      | Variant | Lazy_alias _ -> true
                      | Boolean_alias | Tuple_alias | Option_alias | List_alias | Array_alias _ | Record_type _ -> false) then
                    List.iter (fun (name, _, _) -> register constructor_names {datatype.destination with name}) datatype.constructors
                end) group;
            let document = datatype_group interface group in
            if document = Pretty.empty then [] else [render document]
        | Declaration (Definitions [value]) ->
            Option.to_list (Option.map (fun document -> register value_names value.destination; render document)
              (definition interface value))
        | Declaration (Definitions group) ->
            (* Functions that call one another are one [let rec … and …];
               an interface states each. *)
            let rendered = List.filter_map Fun.id (List.mapi (fun index value ->
                let keyword = if index = 0 then "let rec " else "and " in
                Option.map (fun document -> register value_names value.destination; render document)
                  (definition ~keyword interface value)) group) in
            if interface || rendered = [] then rendered else [String.concat "\n\n" rendered]
        | Part (name, part, children) ->
            let logical = prefix @ [name] and here = printed @ [part] in
            let included = earlier interface logical here in
            let enclosing = !current_part in
            current_part := Some here;
            let body = items interface logical here (depth + 1) children in
            current_part := enclosing;
            (match body with
             | [] -> []
             | body ->
                 module_paths := Names.add (String.concat "." (prefix @ [part])) !module_paths;
                 pieces := (logical, here) :: List.remove_assoc logical !pieces;
                 printed_piece logical;
                 needed_aliases prefix @
                [Printf.sprintf "(* %s holds the members of %s that the code before the rest of %s needs; %s includes it. *)\n"
                   part (String.concat "." (prefix @ [name])) (String.concat "." (prefix @ [name])) name
                 ^ "module " ^ part ^ (if interface then " : sig\n" else " = struct\n") ^ indent (join (included @ body)) ^ "\nend"])
        | Module (name, children) ->
            let logical = prefix @ [name] and here = printed @ [name] in
            match earlier interface logical here @ items interface logical here (depth + 1) children with
            | [] -> []
            | body ->
                module_paths := Names.add (String.concat "." logical) !module_paths;
                pieces := (logical, here) :: List.remove_assoc logical !pieces;
                printed_piece logical;
                needed_aliases prefix @
                ["module " ^ name ^ (if interface then " : sig\n" else " = struct\n") ^ indent (join body) ^ "\nend"]) nodes in
  let rec declared nodes = List.concat_map (function
      | Ocaml_scope.Declaration (Datatypes group) -> List.concat_map (fun (datatype : datatype) ->
          (Target_path.Type, datatype.name) :: List.map (fun (name, _, _) -> Target_path.Value, name) datatype.constructors) group
      | Declaration (Definitions group) -> List.concat_map (fun definition -> List.map (fun name -> Target_path.Value, name)
          (definition.name :: definition.parameters @ binders definition.body)) group
      | Module (name, children) -> (Target_path.Module, name) :: declared children
      | Part (_, part, children) -> (Target_path.Module, part) :: declared children) nodes in
  (* Every declaration in an early part, by its logical module and the part's. *)
  let rec relocate prefix printed within nodes = List.iter (fun node -> match node, within with
      | Ocaml_scope.Part (name, part, children), _ ->
          relocate (prefix @ [name]) (printed @ [part]) (Some (prefix @ [name], printed @ [part])) children
      | Module (name, children), _ -> relocate (prefix @ [name]) (printed @ [name]) within children
      | Declaration declaration, Some (logical, placed) ->
          let relocate relocations (destination : Layout.destination) =
            relocations := Native_names.add (qualified destination) (logical, placed) !relocations in
          (match declaration with
           | Datatypes group -> List.iter (fun (datatype : datatype) ->
               relocate type_relocations datatype.destination;
               List.iter (fun (constructor, _, _) -> relocate value_relocations {datatype.destination with name = constructor})
                 datatype.constructors) group
           | Definitions group -> List.iter (fun (definition : definition) -> relocate value_relocations definition.destination) group)
      | Declaration _, None -> ()) nodes in
  (* The [Term_codec] functor at the unit's root, after every generated
     declaration. It opens [Term_view] for its record labels, so the root's
     own names must not meet that module's, nor the functor's parameter. *)
  let term_codec interface unit (codecs : term_codecs) =
    current_modules := unit.prefix; current_printed := unit.prefix; current_part := None;
    let clash reason = refuse Problem.FunctionalName ("OCaml term codecs: " ^ reason) in
    List.iter (function[@warning "-4"]
        | Target_path.Module, ("T" | "Term_view" | "Term_codec") -> clash "a generated module is named T, Term_view or Term_codec"
        | _ -> ()) (declared unit.declarations);
    List.iter (function[@warning "-4"]
        | Ocaml_scope.Declaration (Datatypes group) -> List.iter (fun (datatype : datatype) ->
            if List.mem datatype.name ["codec"; "root"; "equations"; "roots"] then clash ("a generated type at the root is named " ^ datatype.name);
            Option.iter (List.iter (fun (field, _) -> if List.mem field ["ty"; "read"; "write"; "name"; "digest"; "run"] then
                clash ("a record at the root has the field " ^ field ^ ", a label of Term_view"))) (record_fields datatype)) group
        | Declaration _ | Module _ | Part _ -> ()) unit.declarations;
    (* An OCaml string literal: backslashes, quotes and control characters
       escaped, and UTF-8 kept as it is, so that a source name reads as
       written. *)
    let quote text =
      let buffer = Buffer.create (String.length text + 2) in
      Buffer.add_char buffer '"';
      String.iter (function
          | '"' -> Buffer.add_string buffer "\\\""
          | '\\' -> Buffer.add_string buffer "\\\\"
          | '\n' -> Buffer.add_string buffer "\\n"
          | '\t' -> Buffer.add_string buffer "\\t"
          | '\r' -> Buffer.add_string buffer "\\r"
          | c when Char.code c < 32 || Char.code c = 127 -> Buffer.add_string buffer (Printf.sprintf "\\%03d" (Char.code c))
          | c -> Buffer.add_char buffer c) text;
      Buffer.add_char buffer '"';
      Buffer.contents buffer in
    let atom text = if String.contains text ' ' then "(" ^ text ^ ")" else text in
    let rec source_type parameters = function
      | Type_variable name -> (match List.assoc_opt name parameters with
          | Some codec -> codec ^ ".ty"
          | None -> refuse Problem.FunctionalRepresentation "a term codec meets a type variable that no datatype parameter binds")
      | Type_application (symbol, [domain; range], _) when symbol_equal symbol Syntax.function_symbol ->
          "T.function_type " ^ atom (source_type parameters domain) ^ " " ^ atom (source_type parameters range)
      | Type_application (symbol, arguments, _) ->
          "T.type_constructor " ^ quote symbol.name ^ " [" ^ String.concat "; " (List.map (source_type parameters) arguments) ^ "]" in
    (* The reader of a type's native readings, when it has any. *)
    let reader = function
      | Some source -> List.find_opt (fun whole -> type_equal whole.whole_source source) codecs.wholes
      | None -> None in
    let rec codec parameters = function
      | Codec_parameter name | Codec_named name -> name
      | Codec_function (domain, range, whole) -> (match reader whole with
          | Some whole -> "(arrow_whole " ^ whole.whole_name ^ " " ^ codec parameters domain ^ " " ^ codec parameters range ^ ")"
          | None -> "(arrow " ^ codec parameters domain ^ " " ^ codec parameters range ^ ")")
      | Codec_whole (source, inner) -> (match reader (Some source) with
          | Some whole -> "(whole " ^ whole.whole_name ^ " " ^ codec parameters inner ^ ")"
          | None -> codec parameters inner)
      | Codec_datatype (name, []) -> "(" ^ name ^ " ())"
      | Codec_datatype (name, arguments) -> "(" ^ name ^ " " ^ String.concat " " (List.map (codec parameters) arguments) ^ ")"
      | Codec_unsupported (source, reason) ->
          "(unsupported " ^ atom (source_type parameters source) ^ " " ^ quote (Symbol_reference.type_text source ^ ": " ^ reason) ^ ")" in
    let rec closed = function
      | Variable _ -> false
      | Unsigned _ | External_type _ -> true
      | Named (_, arguments) -> List.for_all closed arguments
      | Arrow (domain, range) -> closed domain && closed range in
    (* A record of a datatype without parameters is annotated with its type,
       so its labels never depend on the order of declarations. A generic
       datatype's constructor form is that of an instance, whose type is not
       the combinator's. *)
    let record ~generic annotation names fields =
      let text = "{ " ^ String.concat "; " (List.map2 (fun name field -> label annotation name ^ " = " ^ field) names fields) ^ " }" in
      if closed annotation && not generic then "(" ^ text ^ " : " ^ ty 0 annotation ^ ")" else text in
    let native_value ~generic form fields = match form with
      | Record_constructor (names, annotation) -> record ~generic annotation names fields
      | Named_constructor _ | Boolean_literal _ | Tuple_constructor | Option_constructor _ | List_constructor _ -> pattern form fields in
    let fields count = List.init count (fun index -> "field_" ^ string_of_int index) in
    (* A constructor's term: its constant, at the type from its fields' types
       to the datatype's, applied to its fields' terms. *)
    let written name parameters field_codecs values =
      let field_codecs = List.map (codec parameters) field_codecs in
      "construct " ^ quote name ^ " [" ^ String.concat "; " (List.map (fun field -> field ^ ".ty") field_codecs) ^ "] ty [" ^
      String.concat "; " (List.map2 (fun field value -> field ^ ".write " ^ atom value) field_codecs values) ^ "]" in
    let refusal source = "refuse " ^ quote (Symbol_reference.type_text source ^ ": a term that is no constructor application") in
    let used_unsupported = ref false and used_arrow_whole = ref false and used_whole = ref false in
    let rec note = function
      | Codec_unsupported _ -> used_unsupported := true
      | Codec_function (domain, range, whole) ->
          if Option.is_some (reader whole) then used_arrow_whole := true;
          note domain; note range
      | Codec_whole (source, inner) ->
          if Option.is_some (reader (Some source)) then used_whole := true;
          note inner
      | Codec_datatype (_, arguments) -> List.iter note arguments
      | Codec_parameter _ | Codec_named _ -> () in
    List.iter (fun (datatype : codec_datatype) -> match datatype.shape with
        | Codec_cases cases -> List.iter (fun case -> List.iter (fun (_, field) -> note field) case.fields) cases
        | Codec_array {list = _, element; _} -> note element) codecs.codec_datatypes;
    List.iter (fun root -> List.iter note (root.result :: root.arguments)) codecs.codec_roots;
    List.iter (fun whole -> List.iter (fun partial -> List.iter note partial.given) whole.partials) codecs.wholes;
    (* Whether a reader reads an argument of a root it recognises by another
       reader, or by itself, so that the readers are defined together. *)
    let rec reads = function
      | Codec_function (domain, range, whole) -> Option.is_some (reader whole) || reads domain || reads range
      | Codec_whole (source, inner) -> Option.is_some (reader (Some source)) || reads inner
      | Codec_datatype (_, arguments) -> List.exists reads arguments
      | Codec_parameter _ | Codec_named _ | Codec_unsupported _ -> false in
    let recursive = List.exists (fun whole -> List.exists (fun partial -> List.exists reads partial.given) whole.partials)
        codecs.wholes in
    let variables (datatype : codec_datatype) = List.map (fun (_, argument) ->
        "'" ^ String.sub argument 6 (String.length argument - 6)) datatype.codec_parameters in
    let combinator_type (datatype : codec_datatype) = match variables datatype with
      | [] -> spell Type ["Stdlib"; "Unit"; "t"] ^ " -> " ^ ty 91 datatype.native ^ " codec"
      | variables -> String.concat " -> " (List.map (fun variable -> variable ^ " codec") variables) ^ " -> " ^ ty 91 datatype.native ^ " codec" in
    let numeral_type (numeral : codec_numeral) =
      (if numeral.numeral_thunk then spell Type ["Stdlib"; "Unit"; "t"] ^ " -> " else "") ^ ty 91 numeral.numeral_native ^ " codec" in
    let numerals = List.map (fun (numeral : codec_numeral) ->
        if interface then "val " ^ numeral.numeral_name ^ " : " ^ numeral_type numeral
        else
          let name = Symbol_reference.type_text numeral.numeral_source in
          String.concat "\n" [
            "let " ^ numeral.numeral_name ^ (if numeral.numeral_thunk then " () : " ^ ty 91 numeral.numeral_native ^ " codec"
                                             else " : " ^ numeral_type numeral) ^ " =";
            "  let ty = " ^ source_type [] numeral.numeral_source ^ " in";
            "  {";
            "    ty;";
            "    read =";
            "      (fun term ->";
            "        match T.decimal (T.evaluate term) with";
            "        | Some decimal -> (";
            "            try " ^ spell Value numeral.of_decimal ^ " decimal";
            "            with Invalid_argument _ | Failure _ -> refuse " ^ quote (name ^ ": a numeral out of range") ^ ")";
            "        | None -> refuse " ^ quote (name ^ ": a term that is no numeral") ^ ");";
            "    write = (fun value -> T.numeral ty (" ^ spell Value numeral.decimal ^ " value));";
            "  }"]) codecs.numerals in
    let arrow = if interface then ["val arrow : 'a codec -> 'b codec -> ('a -> 'b) codec"] else [String.concat "\n" [
        "let arrow domain range =";
        "  {";
        "    ty = T.function_type domain.ty range.ty;";
        "    read = (fun term value -> range.read (T.apply term (domain.write value)));";
        "    write = (fun _ -> refuse \"a function is not written as a term\");";
        "  }"]] in
    (* A function argument whose value a reader recognises is read whole, as
       the native root applied to its arguments read once; any other point
       by point. An argument of another type whose head a reader recognises,
       before any evaluation, is computed natively; any other is read by its
       codec. The host is told which reading ran. *)
    let arrow_whole = if interface || not !used_arrow_whole then [] else [String.concat "\n" [
        "let arrow_whole whole domain range =";
        "  {";
        "    (arrow domain range) with";
        "    read =";
        "      (fun term ->";
        "        match whole (T.head (T.evaluate term)) with";
        "        | Some (name, value) ->";
        "            T.note (\"a function argument is read whole, as \" ^ name ^ \" applied to its arguments\");";
        "            value";
        "        | None ->";
        "            T.note \"a function argument is read point by point\";";
        "            (arrow domain range).read term);";
        "  }"]] in
    let whole = if interface || not !used_whole then [] else [String.concat "\n" [
        "let whole reading codec =";
        "  {";
        "    codec with";
        "    read =";
        "      (fun term ->";
        "        match reading (T.head term) with";
        "        | Some (name, value) ->";
        "            T.note (\"an argument is computed natively, as \" ^ name ^ \" applied to its arguments\");";
        "            value";
        "        | None -> codec.read term);";
        "  }"]] in
    let dictionaries = if interface || not (List.exists (fun whole ->
        List.exists (fun partial -> partial.dictionaries <> []) whole.partials) codecs.wholes) then []
      else [String.concat "\n" [
        "let dictionaries terms names =";
        "  List.for_all2";
        "    (fun term name -> match T.head term with Some (head, _) -> head = name | None -> false)";
        "    terms names"]] in
    let unsupported = if interface || not !used_unsupported then [] else [String.concat "\n" [
        "let unsupported ty reason =";
        "  { ty; read = (fun _ -> refuse reason); write = (fun _ -> refuse reason) }"]] in
    let construct = if interface || codecs.codec_datatypes = [] then [] else [String.concat "\n" [
        "let construct name domains range fields =";
        "  List.fold_left T.apply (T.constant name (List.fold_right T.function_type domains range)) fields"]] in
    let combinators = if interface then
        List.filter_map (fun (datatype : codec_datatype) ->
            if datatype.exposed then Some ("val " ^ datatype.codec_name ^ " : " ^ combinator_type datatype) else None)
          codecs.codec_datatypes
      else match codecs.codec_datatypes with
        | [] -> []
        | datatypes -> [String.concat "\n\n" (List.mapi (fun index (datatype : codec_datatype) ->
            let parameters = datatype.codec_parameters in
            let quantified = match variables datatype with [] -> "" | variables -> String.concat " " variables ^ ". " in
            let arguments = match parameters with [] -> "()" | _ -> String.concat " " (List.map snd parameters) in
            let read, write = match datatype.shape with
              | Codec_cases cases ->
                  let read = List.concat_map (fun case ->
                      let names = fields (List.length case.fields) in
                      let bound = List.mapi (fun position (name, (_, field)) ->
                          "            " ^ (if position = 0 then "let " else "and ") ^ name ^ " = " ^ codec parameters field ^ ".read " ^ name ^
                          (if position = List.length names - 1 then " in" else ""))
                          (List.combine names case.fields) in
                      ("        | Some (" ^ quote case.constructor ^ ", [" ^ String.concat "; " names ^ "]) ->") ::
                      bound @ ["            " ^ native_value ~generic:(parameters <> []) case.form names]) cases in
                  let write = List.concat_map (fun case ->
                      let names = fields (List.length case.fields) in
                      let matched = match case.form with
                        | Record_constructor (labels, annotation) -> record ~generic:(parameters <> []) annotation labels names
                        | (Named_constructor _ | Boolean_literal _ | Tuple_constructor | Option_constructor _
                          | List_constructor _) as form -> pattern form names in
                      ["        | " ^ matched ^ " ->";
                       "            " ^ written case.constructor parameters (List.map snd case.fields) names]) cases in
                  ["      (fun term ->"; "        match T.head (T.evaluate term) with"] @ read @
                  ["        | _ -> " ^ refusal datatype.source ^ ");"],
                  ["      (function"] @ write @ ["      );"]
              | Codec_array {constructor; list = _, element; of_list; to_list} ->
                  ["      (fun term ->"; "        match T.head (T.evaluate term) with";
                   "        | Some (" ^ quote constructor ^ ", [field_0]) -> " ^ spell Value of_list ^ " (" ^
                   codec parameters element ^ ".read field_0)";
                   "        | _ -> " ^ refusal datatype.source ^ ");"],
                  ["      (fun value -> " ^ written constructor parameters [element] [spell Value to_list ^ " value"] ^ ");"] in
            String.concat "\n" ([
              (if index = 0 then "let rec " else "and ") ^ datatype.codec_name ^ " : " ^ quantified ^ combinator_type datatype ^ " =";
              " fun " ^ arguments ^ " ->";
              "  let ty = " ^ source_type parameters datatype.source ^ " in";
              "  {";
              "    ty;";
              "    read ="] @ read @ ["    write ="] @ write @ ["  }"])) datatypes)] in
    let readings = if interface then [] else List.mapi (fun index whole ->
        let case partial =
          let dictionaries = List.mapi (fun index _ -> "dictionary_" ^ string_of_int index) partial.dictionaries in
          let names = fields (List.length partial.given) in
          let value = value_reference partial.partial_value in
          let call = String.concat " " ((if partial.partial_thunk then "(" ^ value ^ " ())" else value) ::
            List.map2 (fun name given -> "(" ^ codec [] given ^ ".read " ^ name ^ ")") names partial.given) in
          let guard = if dictionaries = [] then "" else
              " when dictionaries [" ^ String.concat "; " dictionaries ^ "] [" ^
              String.concat "; " (List.map quote partial.dictionaries) ^ "]" in
          ["  | Some (" ^ quote partial.partial_root ^ ", [" ^ String.concat "; " (dictionaries @ names) ^ "])" ^ guard ^ " ->";
           "      Some (" ^ quote partial.partial_root ^ ", " ^ atom call ^ ")"] in
        let binding = if not recursive then "let " else if index > 0 then "and " else "let rec " in
        String.concat "\n" ((binding ^ whole.whole_name ^ " = function") ::
                            List.concat_map case whole.partials @ ["  | _ -> None"])) codecs.wholes in
    let readings = if recursive && readings <> [] then [String.concat "\n\n" readings] else readings in
    (* Each constant the roots reach, once, with the digest of its own
       equations when the export was generated: a root's digest covers its
       closure, and this table says whose equations changed when it no
       longer matches. *)
    let table = List.sort_uniq compare (List.concat_map (fun root -> root.equations) codecs.codec_roots) in
    let equations = if interface then
        ["(** Each constant the roots reach, with the BLAKE2b-256 digest of its own\n    equations when the export was generated. *)\nval equations : (string * string) list"]
      else
        [if table = [] then "let equations = []" else
           "let equations =\n  [\n" ^ String.concat "" (List.map (fun (name, digest) ->
               "    (" ^ quote name ^ ", " ^ quote digest ^ ");\n") table) ^ "  ]"] in
    let roots = if interface then ["val roots : T.term Term_view.root list"] else
        let entry root =
          let value = value_reference root.value in
          if not (String.contains value '.') && (value = "refuse" || value = "arguments" || String.starts_with ~prefix:"argument_" value) then
            clash ("the root " ^ root.root_name ^ " is printed as " ^ value ^ ", a name of the functor's own code");
          let names = List.mapi (fun index _ -> "argument_" ^ string_of_int index) root.arguments in
          let call = String.concat " " ((if root.thunk then "(" ^ value ^ " ())" else value) ::
            List.map2 (fun name argument -> "(" ^ codec [] argument ^ ".read " ^ name ^ ")") names root.arguments) in
          String.concat "\n" [
            "    {";
            "      name = " ^ quote root.root_name ^ ";";
            "      digest = " ^ quote root.digest ^ ";";
            "      run =";
            "        (function";
            "          | [" ^ String.concat "; " names ^ "] -> " ^ codec [] root.result ^ ".write (" ^ call ^ ")";
            "          | _ -> refuse " ^ quote (root.root_name ^ " takes " ^ string_of_int (List.length names) ^
                                            (if List.length names = 1 then " argument" else " arguments")) ^ ");";
            "    }"] in
        ["let roots =\n  [\n" ^ String.concat ";\n" (List.map entry codecs.codec_roots) ^ (if codecs.codec_roots = [] then "" else ";\n") ^ "  ]"] in
    let header = if interface then ["type 'a codec = (T.ty, T.term, 'a) Term_view.codec"]
      else ["open Term_view"; "type 'a codec = (T.ty, T.term, 'a) Term_view.codec"] in
    let body = join (header @ numerals @ arrow @ arrow_whole @ whole @ dictionaries @ unsupported @ construct @ combinators @ readings @ equations @ roots) in
    "module Term_codec (T : Term_view.S) " ^ (if interface then ": sig\n" else "= struct\n") ^ indent body ^ "\nend" in
  let contents interface unit =
    module_paths := Names.empty; pieces := []; current_part := None;
    type_relocations := Native_names.empty; value_relocations := Native_names.empty;
    unit_prefix := unit.prefix; aliases := Native_names.empty; declared_aliases := Names.empty;
    named := []; printed_pieces := Native_names.empty;
    unit_modules := List.fold_left (fun found (namespace, name) ->
        if namespace = Target_path.Module then Names.add name found else found) Names.empty (declared unit.declarations);
    relocate unit.prefix unit.prefix None unit.declarations;
    type_names := Names.empty; value_names := Names.empty; constructor_names := Names.empty;
    scope := Target_path.scope Ocaml ~declared:(declared unit.declarations);
    (* Capture an external hook before a generated module of the same name
       enters scope. The alias precedes every definition, including those
       placed before that module. *)
    work_hook := if interface then None else Option.map (function
        | root :: rest when Names.mem root !unit_modules
                            || (program.arrays && root = Ocaml_array.module_name array_representation) -> root_alias root :: rest
        | path -> path) settings.step;
    (* Under the scope-counter contract, the hook is the support module's,
       which counts a step inline and calls the configured hook only for a
       full batch or another domain's scope. *)
    let inline_hook = if interface || not settings.step_inline then None
      else Option.map (spell Value) !work_hook in
    if Option.is_some inline_hook then begin
      if List.mem (Target_path.Module, Ocaml_step.module_name) (declared unit.declarations) then
        raise (Refused [Problem.make Problem.FunctionalName
            ("a generated module named " ^ Ocaml_step.module_name ^ " would capture the work hook's support module")]);
      work_hook := Some [Ocaml_step.module_name; "step"]
    end;
    let hook_aliases = Native_names.bindings !aliases |> List.map (fun (_, (_, name, alias)) ->
        declared_aliases := Names.add alias !declared_aliases;
        "module " ^ alias ^ " = " ^ name) in
    (* The support module comes first, so no generated name captures the
       standard-library names it uses. *)
    if program.arrays && List.mem (Target_path.Module, Ocaml_array.module_name array_representation) (declared unit.declarations) then
      raise (Refused [Problem.make Problem.FunctionalName
          ("a generated module named " ^ Ocaml_array.module_name array_representation ^ " would capture the native array support module")]);
    let reads = program.reads and defaults = program.defaults in
    let support = if program.arrays then [if interface then Ocaml_array.interface array_representation
        else Ocaml_array.implementation ?step:(Option.map (spell Value) !work_hook) ~reads ~defaults
            ~owned:program.owned_used array_representation]
      else [] in
    let support = support @ Option.fold ~none:[] ~some:(fun model ->
        [if interface then Ocaml_natural.interface ~spell_type:(spell Type) model
         else Ocaml_natural.implementation ~spell_type:(spell Type) ~spell_value:(spell Value) model]) program.hybrid in
    let support = Option.fold ~none:[] ~some:(fun hook -> [Ocaml_step.implementation ~hook]) inline_hook @ support in
    let generated = items interface unit.prefix unit.prefix 0 unit.declarations in
    let codecs = Option.fold ~none:[] ~some:(fun codecs -> [term_codec interface unit codecs]) program.codecs in
    join (hook_aliases @ support @ generated @ codecs) ^ "\n" in
  let parents = List.map (fun (datatype : datatype) -> datatype.documentation) (List.concat program.datatypes) in
  let destination = Layout.destinations program.source.values in
  let companion = List.filter_map (fun (definition : Functional_program.definition) ->
      Option.map (fun doc -> "## " ^ qualified (Internal_error.expected "Layout.destinations" (destination definition.symbol.constant)) ^ "\n\n" ^
          (Doc_ir.markdown ~target_language:"ocaml" ~linker doc).companion)
        (Functional_native.definition_documentation parents definition)) program.source.source.order in
  let companion = companion @ List.filter_map (fun (datatype : datatype) ->
      Option.map (fun doc -> "## " ^ qualified datatype.destination ^ "\n\n" ^
          (Doc_ir.markdown ~target_language:"ocaml" ~linker doc).companion) datatype.documentation) (List.concat program.datatypes) in
  let companion = companion @ List.concat_map (fun (datatype : datatype) ->
      List.filter_map (fun (name, _, documentation) ->
          Option.map (fun doc -> "## " ^ qualified {datatype.destination with name = datatype.name ^ "." ^ name} ^ "\n\n" ^
              (Doc_ir.markdown ~target_language:"ocaml" ~linker doc).companion) documentation)
        datatype.constructors) (List.concat program.datatypes) in
  let companion = companion @ List.concat_map (fun (datatype : datatype) ->
      Option.fold ~none:[] ~some:(fun fields -> List.filter_map (fun (name, document) ->
          Option.map (fun document -> "## " ^ qualified datatype.destination ^ "." ^ name ^ "\n\n" ^
              (Doc_ir.markdown ~target_language:"ocaml" ~linker document).companion) document) fields)
        (record_fields datatype)) (List.concat program.datatypes) in
  let companion = companion @ List.map (fun binding ->
      let entry = Mapping_unsigned.entry binding.view in
      let contexts = program.source.source.theory :: program.source.source.contexts in
      let find accepts entity = List.find_map (fun theory ->
          Search_control.step control;
          if accepts theory then Theory.documentation theory entity else None) contexts in
      let type_document = match entry.source_type with
        | Type_variable _ -> None
        | Type_application (symbol, _, _) -> find
            (fun theory -> Signature.admits_type (Theory.signature theory) entry.source_type)
            {Documentation.kind = Type; name = Ident.of_string symbol.name} in
      let package_document = find (fun theory ->
          match Option.bind (Target_mapping_registry.find (Theory.environment theory).target_mappings entry.name)
              Native_unsigned_package.project with
          | Some actual -> type_equal actual.source_type entry.source_type
              && term_equal actual.encode entry.encode && term_equal actual.decode entry.decode
              && Syntax.compare_thm actual.certificate.theorem entry.certificate.theorem = 0
          | None -> false) {Documentation.kind = Mapping; name = entry.name} in
      let documents = List.filter_map (Option.map (fun document ->
          let rendered = Doc_ir.markdown ~target_language:"ocaml" ~linker (Doc_ir.of_documentation document) in
          notices := rendered.notices @ !notices;
          rendered.companion)) [type_document; package_document] in
      "## Unsigned source view " ^ Ident.to_string entry.name ^ "\n\n" ^
      Printf.sprintf "Logical width %d; native storage `%s`.\n\n" entry.width (Ocaml_word.ocaml_type binding.storage) ^
      String.concat "\n\n" documents) program.unsigned in
  (* The library the export was generated for, constant by constant, so that a
     host linking it can tell when the library has changed. *)
  let equation_table () = if not settings.equation_table then [] else match program.units with
    | [unit] ->
        let definitions = Theory.constant_equations program.source.source.theory in
        let table = List.concat_map (Native_search.equation_digests definitions) program.source.source.roots
                    |> List.sort_uniq compare in
        [{Native.path = Filename.remove_extension unit.file ^ ".equations"; role = Documentation;
          contents = String.concat "" (List.map (fun (name, digest) -> digest ^ " " ^ name ^ "\n") table)}]
    | _ -> refuse Problem.FunctionalLayout "an OCaml equation table needs a single generated compilation unit" in
  try
    let artifacts = List.concat_map (fun unit ->
        implementation_aliases := [];
        let implementation = contents false unit in
        implementation_aliases := List.rev !named;
        let interface = contents true unit in
        [{Native.path = unit.file; contents = implementation; role = Source};
         {Native.path = Filename.remove_extension unit.file ^ ".mli"; contents = interface; role = Interface}]) program.units in
    Ok {Native.artifacts = artifacts @ equation_table () @
        (if companion = [] then [] else [{Native.path = "graded-docs.md"; contents = String.concat "\n\n" companion; role = Documentation}]);
      notices = List.sort_uniq String.compare
          (List.map (fun obstacle -> "OCaml arrays stay persistent: " ^ obstacle) program.obstacles
           @ List.map (fun owned -> "OCaml arrays of one class have a single holder: " ^ owned) program.owned @ !notices);
      (* OCaml shares values rather than copying them: these are the sites
         where a value holding an array is shared rather than used once. *)
      clones = program.clones;
      assumptions = Native_assumptions.common ~language:"OCaml" @
        ["Native OCaml datatypes, closures, application and pattern matching implement the selected source relations; allocation succeeds"] @
        (if program.unsigned = [] then [] else
          ["Native Int32, int and Int64 values denote the selected unsigned source views by their low bits; subword inputs are normalized to their logical low bits"])
        @ (if program.arithmetic then ["Native modular addition implements each selected checked unsigned addition; its receipt certifies the source operation, not the target arithmetic"] else [])
        @ (if program.conversions then ["Native conversions between unsigned storage and the natural model implement each selected view's own encode and decode; the view's checked representation laws certify the source conversions, not the target code"] else [])
        @ (if Option.is_none program.hybrid then [] else [Ocaml_natural.assumption])
        @ (match settings.step with
           | Some hook when settings.step_inline -> [Ocaml_step.assumption (String.concat "." hook)]
           | _ -> [])
        @ (if not program.arrays then []
           else if program.in_place then
             ["A Linear_array value implements the source array it was built as while it is used once: the export hands every array it updates on once, so no holder of an array observes an update made through another; no array is used from two domains at once; an array made with more entries than an OCaml index can count fails; while every slot of an array holds a value the runtime represents as an int, its slots are read and written as an int array, an int stored over an int without the write barrier, which OCaml 5 needs only where a pointer is stored or overwritten"]
           else
             ["A Persistent_array value implements the source array it was built as: every version keeps its entries, and rerooting the entries its versions share at the version used is not observed by any other; no version is used from two domains at once; an array made with more entries than an OCaml index can count fails; while every slot of the entries its versions share holds a value the runtime represents as an int, the slots are read and written as an int array, an int stored over an int without the write barrier, which OCaml 5 needs only where a pointer is stored or overwritten"]
             @ (if program.owned_used = [] then [] else
                  ["A Persistent_array version that the call of a root builds, or copies to update, at a site of a class of arrays the program hands on once is updated in place while that call is live: no holder other than the one the program hands it to observes the update, external code keeps no array it reads beyond the operation reading it, and a call stops being live when its root returns or raises and while a root entered within it runs, so a version reaching the root's caller or external code is never changed again"]))
        @ (if program.in_place || settings.linear_roots = [] then [] else
             ["The following roots borrow their array inputs and pass each private array on to a single holder for updates. No other holder observes an in-place update, and a fold reads an unchanged version throughout the traversal. These conditions apply to " ^
              String.concat ", " settings.linear_roots])
        @ (if program.source.codata = [] then [] else
             ["A codata value is a Lazy.t layer of its observations: forcing it computes each observation once, and reading a field of the forced layer implements that observation; the codata package's coinduction makes these observations determine the source value; no layer is forced from two domains at once, which OCaml 5 refuses with Lazy.Undefined"])
        @ Native_assumptions.corecursion program.source.source
        @ Native_assumptions.mappings program.source.mappings}
  with Refused problems -> Error problems
