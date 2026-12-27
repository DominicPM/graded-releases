[@@@warning "+4"]

open Graded
open Ocaml_ir

(* Recognise the emitted body, not a library/theorem name: each constructor
   selects its own handler, applied only to that constructor's fields. A
   pair's one case binds its fields, as a projection's does. *)
(* A branch applies another parameter, or one of its fields, by position. *)
type case_head = Handler of int | Field of int
(* Each branch's constructor and field count, and the handler or field it
   applies to the fields at the given positions. *)
type case_template = {arity : int; branches : (constructor_form * int * case_head * int list) list}
let case_template ~control (definition : definition) =
  let rec spine arguments = function
    | Apply (f, x) -> Search_control.step control; spine (x :: arguments) f
    | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _ | Lambda _
      | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _
      | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as head -> head, arguments in
  let rec position name index = function
    | [] -> None
    | candidate :: rest -> if candidate = name then Some index else position name (index + 1) rest in
  let cases = match definition.body with
    | Match (Local value, branches) -> Some (value, branches)
    | Let_tuple ((_ :: _ :: _ as fields), Local value, body) -> Some (value, [Tuple_constructor, fields, body])
    | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
    | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
    | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> None in
  match List.rev definition.parameters, cases with
  | scrutinee :: reversed_handlers, Some (value, branches)
      when not definition.recursive && scrutinee = value ->
      let handlers = List.rev reversed_handlers in
      let branch (form, fields, body) =
        Search_control.step control;
        match[@warning "-4"] spine [] body with
        | Local name, arguments ->
            let head = match position name 0 fields, position name 0 handlers with
              | Some index, _ -> Some (Field index)
              | None, Some index -> Some (Handler index)
              | None, None -> None in
            let arguments = List.map (function Local field -> position field 0 fields | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> None) arguments in
            (match head with
             | Some head when List.for_all Option.is_some arguments ->
                 Some (form, List.length fields, head, List.map (Internal_error.expected "an entry of arguments") arguments)
             | _ -> None)
        | _ -> None in
      let branches = List.map branch branches in
      if List.for_all Option.is_some branches then
        Some {arity = List.length definition.parameters; branches = List.map (Internal_error.expected "an entry of branches") branches}
      else None
  | _ -> None

(* This is a native ABI identity, after parameter/result conversions and
   input normalization. Do not confuse a source-level identity across a
   representation boundary with a value that can pass unchanged in OCaml. *)
let unary_identity ~control (definition : definition) =
  let rec same_type first second =
    Search_control.step control;
    match[@warning "-4"] first, second with
    | Variable first, Variable second -> String.equal first second
    | Named (first, arguments), Named (second, others) -> String.equal first second && same_types arguments others
    | Arrow (first, rest), Arrow (second, other) -> same_type first second && same_type rest other
    | External_type first, External_type second -> first = second
    | Unsigned first, Unsigned second -> first = second
    | _ -> false
  and same_types first second =
    Search_control.step control;
    match first, second with
    | [], [] -> true
    | first :: rest, second :: others -> same_type first second && same_types rest others
    | _ -> false in
  match[@warning "-4"] definition.parameters, definition.body, definition.signature with
  | [parameter], Local selected, Arrow (domain, range) ->
      not definition.recursive && String.equal parameter selected && same_type domain range
  | _ -> false

(* A native algebraic match already owns the exact value its branch would
   reconstruct. Reuse it only for the same constructor and its bound fields
   in their original order. No field computation, external constructor call,
   record conversion or shadowed scrutinee is eliminated. *)
let reuse_matched_constructor ~control ~scrutinee ~form ~fields body =
  match[@warning "-4"] scrutinee, body with
  | (Local name as scrutinee), Construct (rebuilt, arguments) ->
      let same_constructor first second = match[@warning "-4"] first, second with
        | Named_constructor a, Named_constructor b -> String.equal a b
        | Boolean_literal a, Boolean_literal b
        | Option_constructor a, Option_constructor b
        | List_constructor a, List_constructor b -> a = b
        | Tuple_constructor, Tuple_constructor -> true
        | _ -> false in
      let rec same_fields fields arguments =
        Search_control.step control;
        match[@warning "-4"] fields, arguments with
        | [], [] -> true
        | field :: fields, Local argument :: arguments ->
            field <> name && field = argument && same_fields fields arguments
        | _ -> false in
      if fields <> [] && same_constructor form rebuilt && same_fields fields arguments
      then scrutinee else body
  | _ -> body

(* Whether no branch of a match uses a local, unless a field shadows it. *)
let unused_in name branches =
  not (List.exists (fun (_, fields, body) -> not (List.mem name fields) && Names.mem name (local_uses body)) branches)

(* The present branch of a match of an option, with its field, and the
   absent branch, when the match has just those two. *)
let option_branches branches = match[@warning "-4"] branches with
  | [Option_constructor true, [field], present; Option_constructor false, [], absent]
  | [Option_constructor false, [], absent; Option_constructor true, [field], present] -> Some ((field, present), absent)
  | _ -> None

(* An array read matched at once, whose index the natural model's slot
   gave, tests the slot against the length and takes the entry, rather than
   building and matching an option. The array and slot are named first, so
   each is evaluated once and, as in the read, before the test. A read that
   gives its entry when present, and when absent a local or a constant,
   which evaluating earlier cannot change, takes the one or the other in
   one call, which tests the slot as the read does. A read
   named so that it is matched, of an array named for the read alone, names
   the array before the read's own name, so that the read is matched at
   once: the array is still evaluated first. *)
let fuse_reads ~fresh (get, within, entry, entry_or) =
  let fused array slot branches = Option.map (fun ((field, present), absent) ->
      let bind hint value body = match value with
        | Local _ -> body value
        | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
        | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
        | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> let name = fresh hint in Let_tuple ([name], value, body (Local name)) in
      let at_hand = match absent with
        | Local name -> name <> field
        | Integer_literal _ | Decimal_string _ | Construct (_, []) -> true
        | Global _ | Apply _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _
        | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
        | Unsigned_input _ | Word _ | Match _ -> false in
      bind "array" array (fun array -> bind "slot" slot (fun slot ->
          match present with
          | Local name when name = field && at_hand -> External_call (entry_or, [array; slot; absent])
          | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
          | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _
          | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> Conditional (External_call (within, [array; slot]),
                              Let_tuple ([field], External_call (entry, [array; slot]), present), absent))))
      (option_branches branches) in
  let rec here value = match value with
    | Match (External_call (path, [array; slot]), branches) when path = get ->
        Option.value ~default:value (fused array slot branches)
    | Let_tuple ([name], External_call (path, [array; slot]), Match (Local scrutinee, branches))
      when path = get && scrutinee = name && unused_in name branches ->
        Option.value ~default:value (fused array slot branches)
    | Let_tuple ([name], Let_tuple ([array], bound, (External_call (path, [Local read; _]) as call)),
                 (Match (Local scrutinee, branches) as body))
      when path = get && read = array && scrutinee = name && array <> name && unused_in array branches ->
        let inner = Let_tuple ([name], call, body) in
        let fused = here inner in
        if fused == inner then value else Let_tuple ([array], bound, fused)
    | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
    | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
    | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> value in
  let rec fuse value = here (map_children fuse value) in
  fuse

(* OCaml reads a field that a pattern binds where the field is used, not
   where the pattern matches it, when the field is used once: until then the
   matched value is live, with every other field it holds. A field used once
   after a call of generated code, or in a closure, would hold them all
   across the call, such as an earlier state of a search that the call
   replaces. A record or pair with such a field is read where it is matched
   instead: each used field is bound by its projection, which OCaml does not
   move. A runtime operation, such as arithmetic, returns before it could
   matter. A value of one field holds nothing more, a pair built where it is
   matched is never built, and a variant of several fields, which has no
   projection, stays matched. *)
type first_use = Reads | Calls | Unused
let strict_fields ~control ~parameters body =
  let projections = [["Stdlib"; "fst"]; ["Stdlib"; "snd"]] in
  let rec occurrences name value =
    Search_control.step control;
    let within fields value = if List.mem name fields then 0 else occurrences name value in
    let sum values = List.fold_left (fun count value -> count + occurrences name value) 0 values in
    match value with
    | Local local | Unsigned_input (local, _) -> if local = name then 1 else 0
    | Global _ | External_value _ | Decimal_string _ | Integer_literal _ -> 0
    | Apply (a, b) | Conjoin (a, b) | Disjoin (a, b) | Equal (_, a, b) -> sum [a; b]
    | Negate value | Project (value, _, _) | Force (value, _, _) | Delay value -> occurrences name value
    | Conditional (condition, yes, no) -> sum [condition; yes; no]
    | External_call (_, arguments) | Construct (_, arguments) | Word (_, arguments) -> sum arguments
    | Lambda (bound, body) -> within [bound] body
    | Let_tuple (fields, bound, body) -> occurrences name bound + within fields body
    | Match (scrutinee, branches) ->
        List.fold_left (fun count (_, fields, body) -> count + within fields body) (occurrences name scrutinee) branches in
  (* How evaluating a value first meets a local: by reading it before any
     call of generated code, after a call or in a closure that may come
     first, or not at all. Operands are evaluated in an unspecified order. *)
  let rec first name value =
    Search_control.step control;
    let operands values after =
      let found = List.map (first name) values in
      if List.mem Calls found then Calls else if List.mem Reads found then Reads else after in
    let sequence value rest = match first name value with Unused -> rest () | (Reads | Calls) as found -> found in
    let alternatives branches = operands (List.filter_map (fun (_, fields, body) ->
        if List.mem name fields then None else Some body) branches) Unused in
    match value with
    | Local local | Unsigned_input (local, _) -> if local = name then Reads else Unused
    | Global _ | External_value _ | Decimal_string _ | Integer_literal _ -> Unused
    | Apply _ ->
        let rec spine arguments = function Apply (f, x) -> spine (x :: arguments) f | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as head -> head :: arguments in
        operands (spine [] value) Calls
    | External_call (_, values) | Construct (_, values) | Word (_, values) -> operands values Unused
    | Force (value, _, _) -> operands [value] Calls
    | Lambda _ | Delay _ -> if Names.mem name (local_uses value) then Calls else Unused
    | Equal (_, a, b) -> operands [a; b] Unused
    | Project (value, _, _) | Negate value -> first name value
    | Conjoin (a, b) | Disjoin (a, b) -> sequence a (fun () -> first name b)
    | Conditional (condition, yes, no) -> sequence condition (fun () -> operands [yes; no] Unused)
    | Let_tuple (fields, bound, body) ->
        sequence bound (fun () -> if List.mem name fields then Unused else first name body)
    | Match (scrutinee, branches) -> sequence scrutinee (fun () -> alternatives branches) in
  let late fields body = List.exists (fun field -> occurrences field body = 1 && first field body = Calls) fields in
  (* A matched value is named unless it is a local no field shadows. Names
     are fresh among the definition's locals and the short names of the
     values it refers to. *)
  let rec globals found value =
    Search_control.step control;
    match value with
    | Global name -> Names.add (match String.rindex_opt name '.' with
        | Some dot -> String.sub name (dot + 1) (String.length name - dot - 1) | None -> name) found
    | (Local _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _ | Lambda _
      | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _
      | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as value -> let found = ref found in
        ignore (map_children (fun child -> found := globals !found child; child) value); !found in
  let used = ref (Names.union (Names.of_list (Ocaml_backend.stdlib_values @ parameters @ binders body))
                    (globals (local_uses body) body)) in
  let fresh hint =
    let rec find index =
      Search_control.step control;
      let name = Layout.numbered hint index in
      if Names.mem name !used then find (index + 1) else (used := Names.add name !used; name) in
    find 0 in
  let named hint fields value within = match value with
    | Local name when not (List.mem name fields) -> within value
    | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
    | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
    | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> let name = fresh hint in Let_tuple ([name], value, within (Local name)) in
  let project fields read body =
    List.fold_right (fun (index, field) body ->
        if occurrences field body = 0 then body else Let_tuple ([field], read index, body))
      (List.mapi (fun index field -> index, field) fields) body in
  let rec rewrite value =
    Search_control.step control;
    match[@warning "-4"] map_children rewrite value with
    | Match (scrutinee, [(Record_constructor (labels, annotation), fields, body)]) when late fields body ->
        named "record" fields scrutinee (fun record ->
            project fields (fun index -> Project (record, Internal_error.nth labels index, annotation)) body)
    | Match (scrutinee, [(Tuple_constructor, ([_; _] as fields), body)])
    | Let_tuple (([_; _] as fields), scrutinee, body)
      when (match scrutinee with Construct (Tuple_constructor, _) -> false | _ -> true) && late fields body ->
        named "pair" fields scrutinee (fun pair ->
            project fields (fun index -> External_call (Internal_error.nth projections index, [pair])) body)
    | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as value -> value in
  rewrite body

(* The type variables of a type, and of the annotations in an expression. *)
let rec type_variables found = function
  | Variable name -> Names.add name found
  | Named (_, arguments) -> List.fold_left type_variables found arguments
  | Arrow (domain, range) -> type_variables (type_variables found domain) range
  | External_type _ | Unsigned _ -> found
let rec annotation_variables ~control found value =
  Search_control.step control;
  let form found = function Record_constructor (_, ty) -> type_variables found ty | Named_constructor _ | Boolean_literal _ | Tuple_constructor | Option_constructor _ | List_constructor _ -> found in
  let found = ref (match[@warning "-4"] value with
    | Project (_, _, ty) | Force (_, _, ty) -> type_variables found ty
    | Construct (constructor, _) -> form found constructor
    | Match (_, branches) -> List.fold_left (fun found (constructor, _, _) -> form found constructor) found branches
    | _ -> found) in
  ignore (map_children (fun child -> found := annotation_variables ~control !found child; child) value);
  !found
let rec retype rename = function
  | Variable name -> Variable (rename name)
  | Named (name, arguments) -> Named (name, List.map (retype rename) arguments)
  | Arrow (domain, range) -> Arrow (retype rename domain, retype rename range)
  | (External_type _ | Unsigned _) as ty -> ty

(* An option reader is a small definition, not recursive, whose body binds
   values, tests conditions and matches values, binding their fields, down
   to leaves each of which is the absent value, a present value or, given
   [get], a native array read; its bound values, conditions and scrutinees
   bind nothing. Its parameters, which are its body's only locals, and its
   body. *)
type reader = {formals : string list; tree : expression}
(* The most nodes a reader's body has, and a branch copied into more than
   one of its leaves. *)
let reader_size = 64
let copied_size = 8
let rec size ~control value =
  Search_control.step control;
  let count = ref 1 in
  ignore (map_children (fun child -> count := !count + size ~control child; child) value);
  !count
let option_reader ~control ?get (definition : definition) =
  let rec simple value =
    Search_control.step control;
    match value with
    | Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_value _ -> true
    | Apply (a, b) | Conjoin (a, b) | Disjoin (a, b) | Equal (_, a, b) -> simple a && simple b
    | Negate value | Project (value, _, _) -> simple value
    | External_call (_, values) | Construct (_, values) -> List.for_all simple values
    | Conditional (condition, yes, no) -> simple condition && simple yes && simple no
    | Lambda _ | Let_tuple _ | Match _ | Force _ | Delay _ | Word _ | Unsigned_input _ -> false in
  let rec tree value =
    Search_control.step control;
    match[@warning "-4"] value with
    | Let_tuple (_, bound, body) -> simple bound && tree body
    | Conditional (condition, yes, no) -> simple condition && tree yes && tree no
    | Match (scrutinee, branches) -> simple scrutinee && List.for_all (fun (_, _, body) -> tree body) branches
    | Construct (Option_constructor false, []) -> true
    | Construct (Option_constructor true, [value]) -> simple value
    | External_call (path, [array; slot]) when get = Some path -> simple array && simple slot
    | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
    | Lambda _ | Construct _ | Project _ | Force _ | Delay _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
    | Unsigned_input _ | Word _ -> false in
  if definition.recursive || definition.parameters = [] || not (tree definition.body)
     || size ~control definition.body > reader_size then None
  else Some {formals = definition.parameters; tree = definition.body}
(* How many leaves of a reader's body take the present branch of the match
   of its value, and how many the absent one: a read takes either. *)
let rec leaves = function[@warning "-4"]
  | Let_tuple (_, _, body) -> leaves body
  | Conditional (_, yes, no) ->
      let present, absent = leaves yes and present', absent' = leaves no in present + present', absent + absent'
  | Match (_, branches) -> List.fold_left (fun (present, absent) (_, _, body) ->
      let present', absent' = leaves body in present + present', absent + absent') (0, 0) branches
  | Construct (Option_constructor false, []) -> 0, 1
  | Construct (Option_constructor true, _) -> 1, 0
  | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
  | Lambda _ | Construct _ | Project _ | Force _ | Delay _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
  | Unsigned_input _ | Word _ -> 1, 1
(* A reader applied to its arguments and matched at once, as its body with
   the match taken into each leaf: the absent value gives the absent
   branch, a present value the present branch with its field bound to the
   value, and a read the match of the read. A computed argument is bound
   first, in order, as the call evaluated it before the body; each binder
   and annotated type variable of the body is renamed fresh, so that it
   captures nothing of the branches or of the calling definition. *)
let instantiate ~fresh ~fresh_type {formals; tree} arguments (field, present) absent =
  let bindings, substitution = List.fold_left2 (fun (bindings, substitution) formal argument ->
      match argument with
      | Local name -> bindings, Native_names.add formal name substitution
      | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> let name = fresh formal in (name, argument) :: bindings, Native_names.add formal name substitution)
    ([], Native_names.empty) formals arguments in
  let types = ref Native_names.empty in
  let rename_type name = match Native_names.find_opt name !types with
    | Some renamed -> renamed
    | None -> let renamed = fresh_type name in types := Native_names.add name renamed !types; renamed in
  let form = function
    | Record_constructor (labels, ty) -> Record_constructor (labels, retype rename_type ty)
    | (Named_constructor _ | Boolean_literal _ | Tuple_constructor | Option_constructor _ | List_constructor _) as form -> form in
  let rec rename substitution value = match value with
    | Local name -> Local (Option.value ~default:name (Native_names.find_opt name substitution))
    | Project (value, field, ty) -> Project (rename substitution value, field, retype rename_type ty)
    | Construct (constructor, values) -> Construct (form constructor, List.map (rename substitution) values)
    | (Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _ | Lambda _
      | Let_tuple _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
      | Unsigned_input _ | Word _ | Match _) as value -> map_children (rename substitution) value in
  let bind substitution names = List.fold_left_map (fun substitution name ->
      let renamed = fresh name in Native_names.add name renamed substitution, renamed) substitution names in
  let rec copy substitution value = match[@warning "-4"] value with
    | Let_tuple (names, bound, body) ->
        let bound = rename substitution bound in
        let substitution, names = bind substitution names in
        Let_tuple (names, bound, copy substitution body)
    | Conditional (condition, yes, no) ->
        Conditional (rename substitution condition, copy substitution yes, copy substitution no)
    | Match (scrutinee, branches) ->
        Match (rename substitution scrutinee, List.map (fun (constructor, fields, body) ->
            let substitution, fields = bind substitution fields in
            form constructor, fields, copy substitution body) branches)
    | Construct (Option_constructor false, []) -> absent
    | Construct (Option_constructor true, [value]) -> Let_tuple ([field], rename substitution value, present)
    | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Lambda _ | Construct _ | Project _ | Force _ | Delay _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
      | Unsigned_input _ | Word _) as read -> Match (rename substitution read,
                     [Option_constructor true, [field], present; Option_constructor false, [], absent]) in
  List.fold_left (fun body (name, argument) -> Let_tuple ([name], argument, body)) (copy substitution tree) bindings

(* A closure that a local function builds from values bound outside it is
   the same closure at every call of the function: it is bound once, just
   before the function, rather than built at each call. A closure is a
   value, so building it there runs nothing earlier, and the function
   already holds every value it captures. One that captures nothing is
   static in OCaml and stays. Names are fresh among the definition's locals
   and the last components of the values it refers to. *)
let hoist_closures ~control ~parameters body =
  let rec globals found value =
    Search_control.step control;
    match value with
    | Global name -> Names.add (match String.rindex_opt name '.' with
        | Some dot -> String.sub name (dot + 1) (String.length name - dot - 1) | None -> name) found
    | (Local _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _ | Lambda _
      | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _
      | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as value -> let found = ref found in
        ignore (map_children (fun child -> found := globals !found child; child) value); !found in
  let used = ref (Names.union (Names.of_list (Ocaml_backend.stdlib_values @ parameters @ binders body))
                    (globals (local_uses body) body)) in
  let fresh hint =
    let rec find index =
      Search_control.step control;
      let name = Layout.numbered hint index in
      if Names.mem name !used then find (index + 1) else (used := Names.add name !used; name) in
    find 0 in
  let rec chain parameters = function
    | Lambda (name, body) -> chain (name :: parameters) body
    | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _
      | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as body -> List.rev parameters, body in
  let abstract parameters body = List.fold_right (fun name body -> Lambda (name, body)) parameters body in
  let bind names bound = List.fold_left (fun bound name -> Names.add name bound) bound names in
  let rec hoist value =
    Search_control.step control;
    match[@warning "-4"] value with
    | Lambda _ ->
        let parameters, body = chain [] value in
        let lifted = ref [] in
        (* [bound] holds the function's parameters and the locals bound
           within it around the value. *)
        let rec lift bound value =
          Search_control.step control;
          match value with
          | Lambda _ ->
              let free = local_uses value in
              if not (Names.is_empty free) && Names.disjoint free bound then begin
                let name = fresh "closure" in
                lifted := (name, value) :: !lifted;
                Local name
              end else
                let inner, body = chain [] value in
                abstract inner (lift (bind inner bound) body)
          | Let_tuple (names, value, body) -> Let_tuple (names, lift bound value, lift (bind names bound) body)
          | Match (scrutinee, branches) ->
              Match (lift bound scrutinee, List.map (fun (form, fields, body) ->
                  form, fields, lift (bind fields bound) body) branches)
          | Word _ | Unsigned_input _ -> value
          | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
            | External_value _ | Construct _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
            | Conjoin _ | Disjoin _ | Equal _) as value -> map_children (lift bound) value in
        let body = lift (Names.of_list parameters) (hoist body) in
        List.fold_left (fun body (name, closure) -> Let_tuple ([name], closure, body)) (abstract parameters body) !lifted
    | value -> map_children hoist value in
  hoist body

(* A record that a branch of a match on a local rebuilds from the fields it
   bound is the matched record when every field keeps its value: records
   are immutable and nothing emitted tests their identity, so the matched
   value cannot be told from a copy. When the rebuilt record gives one field
   another value, it is still the matched record when that value is the
   field's own, as an array updated in place is, so the branch tests that
   first; a new block or closure is never the field's own, and is left
   alone. That test keeps the matched record and the field's old value
   alive until the new value is known. A persistent array's old version
   then keeps every difference that the updates made while computing the
   new one. For persistent arrays with linear roots, restrict this test
   to setters where the replacement is already available at the match.
   The test then retains no history across a computation, and it still
   distinguishes an in-place update from a fresh version at run time.
   The pattern and the rebuilt record share their
   annotation, so the matched value has the rebuilt one's type. *)
let share_records ~control ~fresh ~linear_roots ?arrays body =
  let identity = arrays <> Some Ocaml_array.Persistent in
  let new_block = function
    | Construct (_, _ :: _) | Lambda _ | Delay _ -> true
    | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
    | Construct _ | Let_tuple _ | Project _ | Force _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _
    | Equal _ | Unsigned_input _ | Word _ | Match _ -> false in
  let rec rebuilt scrutinee form fields shadowed ~direct value =
    Search_control.step control;
    let here = rebuilt scrutinee form fields shadowed ~direct:false in
    let within names =
      rebuilt scrutinee form fields (List.fold_left (fun shadowed name -> Names.add name shadowed) shadowed names)
        ~direct:false in
    let own field = function
      | Local name -> name = field && not (Names.mem field shadowed)
      | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> false in
    if Names.mem scrutinee shadowed then value
    else match value with
      | Construct (rebuilt_form, arguments) when rebuilt_form = form && List.compare_lengths arguments fields = 0 ->
          let arguments = List.map here arguments in
          let changed = List.filter (fun (field, argument) -> not (own field argument)) (List.combine fields arguments) in
          (match changed with
           | [] -> Local scrutinee
           | [(field, replacement)] when not (new_block replacement) && not (Names.mem field shadowed) ->
               let shared value =
                 let arguments = List.map2 (fun name argument -> if name = field then value else argument) fields arguments in
                 Conditional (Equal (Physical, value, Local field), Local scrutinee, Construct (form, arguments)) in
               (match[@warning "-4"] replacement with
                | Local _ when identity || linear_roots && direct -> shared replacement
                | _ when identity -> let name = fresh "value" in Let_tuple ([name], replacement, shared (Local name))
                | _ -> Construct (form, arguments))
           | _ -> Construct (form, arguments))
      | Lambda (name, body) -> Lambda (name, within [name] body)
      | Let_tuple (names, bound, body) -> Let_tuple (names, here bound, within names body)
      | Match (matched, branches) ->
          Match (here matched, List.map (fun (branch, names, body) -> branch, names, within names body) branches)
      | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
        | Construct _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
        | Unsigned_input _ | Word _) as value -> map_children here value in
  let rec share value =
    Search_control.step control;
    match[@warning "-4"] map_children share value with
    | Match (Local scrutinee, [(Record_constructor _ as form, fields, body)]) ->
        Match (Local scrutinee, [(form, fields, rebuilt scrutinee form fields Names.empty ~direct:true body)])
    | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as value -> value in
  share body

(* Saturated direct case-helper calls can use native matches. A case helper
   matches its last parameter, and each branch applies one of the other
   parameters, or one of its fields, to its fields: such as a function's
   handlers, or a default beside the value an option holds. Unlike a
   datatype's eliminator, already a match where it is saturated, it is an
   ordinary function: all supplied computed operands still run, in order,
   before the selected handler. In
   particular a computed nullary handler is never made lazy. A case helper
   is not recursive, so it charges no work hook. First-class and partial
   applications retain ordinary application semantics. A saturated call of
   an earlier option reader that is matched at once is its body, with the
   match taken into its leaves ({!instantiate}): it builds no option. A
   reader is not recursive, so it too charges no work hook, and its
   arguments are evaluated once, before its body, as in the call. A branch
   that more than one leaf would take is copied only when it is small. With
   [reads], reads matched at once then become index tests ({!fuse_reads}).
   With [division], the paths of the inline support module's division and
   of its quotient and remainder, a match of the pair a division gives that
   uses one of its components calls that component's operation, which
   builds no pair. Last, a record a branch rebuilds from the fields it
   matched is shared ({!share_records}), as the representation of the
   unit's [arrays], if it has any, allows. The second result names the
   option readers. *)
let inline_direct_helpers ~control ~multiple ~linear_roots ?reads ?division ?arrays definitions =
  let templates = ref Native_names.empty and identities = ref Names.empty and readers = ref Native_names.empty in
  let get = Option.map (fun (get, _, _, _) -> get) reads in
  let apply function_ argument = match function_ with
    | Global name when Names.mem name !identities -> argument
    | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
    | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
    | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> Apply (function_, argument) in
  let definitions = List.map (fun (definition : definition) ->
      let used = ref None in
      Search_control.step control;
      (* No extra whole-body scan unless a call actually needs fresh names.
         Accumulate directly into the set, polling each visited expression.
         A global's last component is reserved too: a value of the same
         module may be written by it alone. *)
      let rec reserve found value =
        Search_control.step control;
        match value with
        | Local name | Unsigned_input (name, _) -> Names.add name found
        | Global name -> Names.add (match String.rindex_opt name '.' with
            | Some dot -> String.sub name (dot + 1) (String.length name - dot - 1) | None -> name) found
        | External_value _ | Decimal_string _ | Integer_literal _ -> found
        | Apply (a, b) | Conjoin (a, b) | Disjoin (a, b) | Equal (_, a, b) -> reserve (reserve found a) b
        | Negate value | Project (value, _, _) | Force (value, _, _) | Delay value -> reserve found value
        | Conditional (condition, yes, no) -> reserve (reserve (reserve found condition) yes) no
        | External_call (_, arguments) | Construct (_, arguments) | Word (_, arguments) ->
            List.fold_left reserve found arguments
        | Lambda (name, body) -> reserve (Names.add name found) body
        | Let_tuple (fields, value, body) ->
            reserve (reserve (List.fold_left (fun found name -> Names.add name found) found fields) value) body
        | Match (value, branches) ->
            List.fold_left (fun found (_, fields, body) ->
                reserve (List.fold_left (fun found name -> Names.add name found) found fields) body)
              (reserve found value) branches in
      let reserved () = match !used with
        | Some found -> found
        | None -> reserve (List.fold_left (fun found name -> Names.add name found)
            (Names.of_list Ocaml_backend.stdlib_values) definition.parameters) definition.body in
      let fresh hint =
        let found = reserved () in
        let rec find index =
          Search_control.step control;
          let name = Layout.numbered hint index in
          if Names.mem name found then find (index + 1)
          else (used := Some (Names.add name found); name) in
        find 0 in
      (* Preserve each handler binder with a local alias instead of textual
         substitution. Fresh match fields cannot be captured by those binders,
         including bindings retained inside native word expressions. *)
      let rec selected handler = function
        | field :: rest -> (match[@warning "-4"] handler with
            | Lambda (name, body) ->
                Let_tuple ([name], Local field, selected body rest)
            | _ -> List.fold_left (fun f field -> apply f (Local field)) handler (field :: rest))
        | [] -> handler in
      let rec rewrite value =
        Search_control.step control;
        let rec spine arguments = function
          | Apply (f, x) -> Search_control.step control; spine (x :: arguments) f
          | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _
            | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
            | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as head -> head, arguments in
        let ordinary head arguments =
          List.fold_left apply (rewrite head) (List.map rewrite arguments) in
        match[@warning "-4"] spine [] value with
        | Global name, (_ :: _ as arguments) when Native_names.mem name !templates ->
            let {arity; branches} = Native_names.find name !templates in
            if List.length arguments <> arity then
              ordinary (Global name) arguments
            else
              let arguments = List.map rewrite arguments in
              let operands, captures = List.split (List.map (function
                  | Lambda _ as handler -> handler, None
                  | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
                    | External_value _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _
                    | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as operand -> let name = fresh "case_argument" in
                      Local name, Some (name, operand)) arguments) in
              let handlers, scrutinee = match List.rev operands with
                | scrutinee :: handlers -> List.rev handlers, scrutinee
                | [] -> Internal_error.violated "a case helper application has a scrutinee" in
              let body = match[@warning "-4"] List.map (fun (form, count, head, arguments) ->
                  let fields = List.init count (fun _ -> fresh "case_field") in
                  let arguments = List.map (Internal_error.nth fields) arguments in
                  form, fields, match head with
                  | Handler index -> selected (Internal_error.nth handlers index) arguments
                  | Field index -> List.fold_left (fun f field -> apply f (Local field))
                                     (Local (Internal_error.nth fields index)) arguments) branches with
                | [Tuple_constructor, fields, body] -> Let_tuple (fields, scrutinee, body)
                | branches -> Match (scrutinee, branches) in
              List.fold_right (fun capture body -> match capture with
                  | None -> body
                  | Some (name, operand) -> Let_tuple ([name], operand, body)) captures body
        | head, (_ :: _ as arguments) -> ordinary head arguments
        | _ -> map_children rewrite value in
      (* The type variables of copied annotations are fresh among those of
         the definition's type and annotations. *)
      let types = ref None in
      let fresh_type hint =
        let found = match !types with
          | Some found -> found
          | None -> annotation_variables ~control (type_variables Names.empty definition.signature) definition.body in
        let rec find index =
          Search_control.step control;
          let name = Layout.numbered hint index in
          if Names.mem name found then find (index + 1) else (types := Some (Names.add name found); name) in
        find 0 in
      let read call branches =
        let rec spine arguments = function
          | Apply (f, x) -> Search_control.step control; spine (x :: arguments) f
          | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _
            | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
            | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as head -> head, arguments in
        match[@warning "-4"] spine [] call, option_branches branches with
        | (Global name, arguments), Some ((field, present), absent) ->
            (match Native_names.find_opt name !readers with
             | Some reader when List.length arguments = List.length reader.formals ->
                 let presents, absents = leaves reader.tree in
                 let copied count branch = count <= 1 || size ~control branch <= copied_size in
                 if not (copied presents present && copied absents absent) then None
                 else begin
                   (* The body's globals may be written by their last
                      component alone. *)
                   used := Some (reserve (reserved ()) reader.tree);
                   Some (instantiate ~fresh ~fresh_type reader arguments (field, present) absent)
                 end
             | _ -> None)
        | _ -> None in
      let rec inline value =
        let value = map_children inline value in
        match value with
        | Match (call, branches) -> Option.value ~default:value (read call branches)
        | Let_tuple ([name], call, Match (Local scrutinee, branches)) when scrutinee = name && unused_in name branches ->
            Option.value ~default:value (read call branches)
        | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
        | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _
        | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ -> value in
      let project value = match division with
        | None -> value
        | Some (divide, quotient, remainder) ->
            let component fields operands body = match fields with
              | [first; second] ->
                  let uses name = Names.mem name (local_uses body) in
                  Option.map (fun (field, path) -> match body with
                      | Local name when name = field -> External_call (path, operands)
                      | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
                      | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _
                      | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _
                      | Match _ -> Let_tuple ([field], External_call (path, operands), body))
                    (match uses first, uses second with
                     | true, false -> Some (first, quotient)
                     | false, true -> Some (second, remainder)
                     | _ -> None)
              | _ -> None in
            let rec project value =
              Search_control.step control;
              let value = map_children project value in
              match value with
              | Let_tuple ([pair], External_call (path, operands), Let_tuple (fields, Local scrutinee, body))
                when path = divide && scrutinee = pair && not (Names.mem pair (local_uses body)) ->
                  Option.value ~default:value (component fields operands body)
              | Let_tuple (fields, External_call (path, operands), body) when path = divide ->
                  Option.value ~default:value (component fields operands body)
              | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
              | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _
              | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> value in
            project value in
      let rewritten = {definition with body = inline (project (rewrite definition.body))} in
      (* Recognised once the identities it applies are gone, as in a
         default beside the value an option holds. *)
      Option.iter (fun template ->
          templates := Native_names.add (qualified multiple definition.destination) template !templates)
        (case_template ~control rewritten);
      let rewritten = match reads with
        | Some reads -> {rewritten with body = fuse_reads ~fresh reads rewritten.body}
        | None -> rewritten in
      Option.iter (fun reader ->
          readers := Native_names.add (qualified multiple definition.destination) reader !readers)
        (option_reader ~control ?get rewritten);
      if unary_identity ~control rewritten then
        identities := Names.add (qualified multiple definition.destination) !identities;
      {rewritten with body = share_records ~control ~fresh ~linear_roots ?arrays rewritten.body}) definitions in
  definitions, Native_names.fold (fun name _ names -> Names.add name names) !readers Names.empty
