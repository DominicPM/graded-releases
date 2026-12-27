[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Rust_ir

(* A definition found a callback argument it uses again after the call, and
   is lowered again with the callback receiving that argument by reference. *)
exception Relend

let lower program types forms eliminations ~forbid_clones ~parameter_bindings ~expression =
  let context = Rust_program.context program in
  let control = control context and input = input context in
  let variables = Type_parameters.names ~control in
  let begin_item = begin_item context and complete = complete context in
  let carrier = carrier context in
  let datatype_layout = datatype_layout context in
  let {Rust_program.values; constants; clone_requirements; static_requirements; callable_requirements; shared_parameters;
       lent_parameters; lent_callback_arguments; updaters; record_updates; clones; callable_results; parameter_types; opaque_results;
       settled; unsettled_uses; unsigned_identities; unsigned_functions; _} = Rust_program.tables program in
  let unsigned = Rust_program.unsigned program and unsigned_storage = Rust_program.unsigned_storage program in
  let unsigned_problem source message = Rust_program.unsigned_problem program source message in
  let unsigned_occurrence = Rust_program.unsigned_occurrence program in
  let protected = Rust_program.protected program and external_path = Rust_program.external_path in
  let valid = Rust_program.valid and enter = Rust_program.enter program in
  let qualified = Rust_program.qualified program in
  let path = Rust_program.path and prefix = Rust_program.prefix in
  let encode = Rust_program.encode program and decode = Rust_program.decode program in
  let parameter_scope () = Rust_program.parameter_scope program and parameter = Rust_program.parameter program in
  let constructors = Rust_constructors.table forms and constructor_path = Rust_constructors.path forms in
  let selector_index = Rust_eliminations.selector_index eliminations
  and eliminated = Rust_eliminations.eliminated eliminations
  and natural_eliminated = Rust_eliminations.natural_eliminated eliminations in
  let boxed = Rust_types.boxed types and copy = Rust_types.copy types in
  let ty = Rust_types.ty program and boundary_type = Rust_types.boundary_type program in
  let clone_kind = Rust_types.clone_kind program and carries_array = Rust_types.carries_array program in
  let mapped_boundary = Rust_types.mapped_boundary program in
  let constant_expression = Rust_ir.constant_expression ~control in
  let lower_once (definition : Functional_program.definition) =
    let code = definition.code in
    begin_item code.source;
    parameter_scope ();
    (* A type variable that only indexes a presented carrier, such as the
       dimension of a word of symbolic width, is no Rust type parameter. *)
    let signature_variables = variables (Functional_ir.present_carriers carrier (type_of code.source)) in
    let generics = List.map (fun source -> source, parameter source) signature_variables in
    let destination = Terms.find code.source !values in
    enter destination;
    let requested = List.fold_left (fun found (id, name) -> Locals.add id name found) Locals.empty
        (Option.value ~default:[] (Terms.find_opt code.source parameter_bindings)) in
    let naming = Rust_definition.naming ~requested
        ~used:(Locals.fold (fun _ name found -> Names.add name found) requested (Rust_program.occupied program)) in
    let {Rust_definition.destructured; _} = naming in
    let bind ?boxed binding = Rust_definition.bind ~control ~valid naming ?boxed binding in
    let ownership = Rust_definition.ownership () in
    let {Rust_definition.clone_variables; static_variables; escaping_callbacks; clone_callbacks; _} = ownership in
    (* The constant each call in this definition names: a call's path is
       relative to the definition's module. *)
    let calls = Rust_definition.calls () in
    let {Rust_definition.callees; _} = calls in
    let parameters = List.map (fun binding -> bind binding) code.parameters in
    let leading, body = Functional_ir.lambdas code.body in
    let parameters = parameters @ List.map (fun binding -> bind binding) leading in
    let argument_types = List.map (fun (local : local) -> local.ty) parameters in
    let result_type = body.ty in
    callable_results := Terms.add code.source (List.length parameters, result_type) !callable_results;
    parameter_types := Terms.add code.source argument_types !parameter_types;
    let rec body_unsigned (value : Functional_ir.expression) =
      Search_control.step control;
      match unsigned_occurrence value.ty with
      | Some _ as source -> source
      | None -> match value.node with
          | Local _ | Global _ | Erased _ -> None
          | Apply (first, second) -> (match body_unsigned first with
              | Some _ as source -> source | None -> body_unsigned second)
          | Operation (_, operands) -> List.find_map body_unsigned operands
          | Represent (_, element) -> body_unsigned element
          | Restrict restriction -> body_unsigned restriction.value
          | Measure measurement -> body_unsigned measurement.dictionary
          | Present presentation -> body_unsigned presentation.computed
          | Let definition -> List.find_map body_unsigned [definition.bound; definition.within]
          | Observe call -> List.find_map body_unsigned (call.observed :: call.indices)
          | Construct fields -> List.find_map (fun (field : Functional_ir.codata_field) -> body_unsigned field.result) fields
          | Lambda (_, body) -> body_unsigned body
          | Match matching -> (match body_unsigned matching.scrutinee with
              | Some _ as source -> source
              | None -> List.find_map (fun (branch : Functional_ir.branch) -> body_unsigned branch.body) matching.branches) in
    let affected = if Types.is_empty unsigned then None else match unsigned_occurrence (type_of code.source) with
      | Some _ as source -> source | None -> body_unsigned body in
    (* A word function exposes selected views only as whole arguments or
       as its whole result; its other arguments and result contain no
       view. Every value of a view type in its body is normalized: a
       parameter normalized on entry, a selected checked operation, a
       view's own decode, a saturated call of an earlier word function,
       or a match or local definition built from such values. A view's
       own encode reads a normalized value as a natural, and every other
       subexpression has a type containing no view. *)
    let unsigned_parameter = match affected with
      | None -> None
      | Some source ->
          let name = Symbol_reference.name code.source in
          let unsupported () = unsigned_problem source
              ("Rust unsigned declaration " ^ name ^
               " exposes selected views only as whole parameters and results; every viewed value must be a normalized parameter, a selected checked source operation, a view's own decode, or a saturated call of a generated word function, chosen by matches on other types; composite and callable boundaries are not implemented") in
          if Option.is_some (Mapping.operation_entry input.mappings code.source) ||
             protected code.source then unsupported ();
          let viewed_type ty = Types.mem ty unsigned in
          let whole ty = Search_control.step control; viewed_type ty || Option.is_none (unsigned_occurrence ty) in
          if List.length parameters <> List.length argument_types ||
             not (List.for_all whole (result_type :: argument_types)) then unsupported ();
          if not (unsigned_body_admissible ~control ~viewed_type:viewed_type
                ~mentions_unsigned:(fun ty -> Option.is_some (unsigned_occurrence ty))
                ~unsigned_function:(fun helper -> Terms.mem helper !unsigned_functions)
                ~protected
                ~arity:(fun helper -> List.length (fst (function_type (type_of helper))))
                ~formals:(List.filter_map (fun (parameter : local) ->
                             if viewed_type parameter.ty then Some parameter.id else None) parameters) body) then unsupported ();
          List.iter (fun source -> if viewed_type source then Rust_program.use_unsigned program source)
            (result_type :: argument_types);
          unsigned_functions := Terms.add code.source () !unsigned_functions;
          Some source in
    if is_function result_type &&
       (Option.is_some (Mapping.operation_entry input.mappings code.source) ||
        List.exists mapped_boundary (result_type :: argument_types)) then
      refuse Problem.MappingCallable "Rust callable-return boundaries require unmapped operations and types";
    (* A callback parameter that a self call passes something other than
       itself, as [tabulate f] calls itself on [f ∘ Suc], would instantiate
       the function at a new closure type at each depth of its recursion,
       without bound. It is a shared [Rc<dyn Fn>] value instead, of one
       type at every depth. *)
    let rec changed found (value : Functional_ir.expression) =
      Search_control.step control;
      let head, arguments = Functional_ir.applications value in
      let found = match Functional_ir.global head with
        | Some constant when term_equal constant code.source ->
            List.fold_left (fun found ((parameter : local), (argument : Functional_ir.expression)) ->
                match[@warning "-4"] Functional_ir.local argument, argument.node with
                | Some binding, _ when binding.id = parameter.id -> found
                (* Erased values are all alike: the call passes the
                   parameter on in place of an erased predicate. *)
                | _, Erased _ -> found
                | (Some _ | None), _ -> if is_function parameter.ty then Locals.add parameter.id () found else found)
              found (List.filteri (fun index _ -> index < List.length arguments) parameters
                     |> List.mapi (fun index parameter -> parameter, Internal_error.nth arguments index))
        | Some _ | None -> found in
      List.fold_left changed found (Functional_ir.children value) in
    let dynamic = changed Locals.empty body in
    shared_parameters := Terms.add code.source (List.concat (List.mapi (fun index (local : local) ->
        if Locals.mem local.id dynamic then [index] else []) parameters)) !shared_parameters;
    let callable_parameters = List.filter (fun (local : local) ->
        is_function local.ty && not (Locals.mem local.id dynamic)) parameters in
    let callable_names = List.fold_left (fun found (local : local) ->
        let name = Rust_program.fresh_parameter program (fun index -> if index = 0 then "F" else "F" ^ string_of_int index) in
        Locals.add local.id name found) Locals.empty callable_parameters in
    (* The argument positions at which each callback parameter receives a
       reference, as last decided; those fixed by forwarding the callback
       to another definition; and whether a call found another. *)
    let callbacks = Rust_definition.callbacks () in
    let {Rust_definition.lending; found_lending; reference_parameters; _} = callbacks in
    List.iter (fun (index, positions) -> match List.nth_opt parameters index with
        | Some (local : local) -> Hashtbl.replace lending local.id positions
        | None -> ()) (Option.value ~default:[] (Terms.find_opt code.source !lent_callback_arguments));
    let lent_positions (local : local) = Option.value ~default:[] (Hashtbl.find_opt lending local.id) in
    let record_lending () =
      lent_callback_arguments := Terms.add code.source (List.filter_map (fun (index, (local : local)) ->
          match lent_positions local with [] -> None | positions -> Some (index, positions))
          (List.mapi (fun index local -> index, local) parameters)) !lent_callback_arguments in
    (* The parameters of the closures given for callbacks that lend
       arguments: references, read through. *)
    (* A callback the definition forwards unchanged to its own calls is
       received by shared reference; those calls pass the reference on. *)
    let shared = ref Locals.empty and owned = ref Locals.empty in
    (* A call within a source lambda runs in a stored closure, which owns
       what it captures: the callbacks it forwards are received by value
       and cloned into each call instead. *)
    let rec forward ~stored (value : Functional_ir.expression) =
      let forwarded = forward ~stored in
      Search_control.step control;
      let head, arguments = Functional_ir.applications value in
      (match Functional_ir.global head with
       | Some constant when term_equal constant code.source ->
           List.iteri (fun index (argument : Functional_ir.expression) ->
               let passed (parameter : local) = match[@warning "-4"] Functional_ir.local argument, argument.node with
                 | Some binding, _ -> binding.id = parameter.id
                 | None, Erased _ -> true
                 | None, _ -> false in
               match List.nth_opt parameters index with
               | Some (parameter : local) when passed parameter && Locals.mem parameter.id callable_names ->
                   if stored then owned := Locals.add parameter.id () !owned
                   else shared := Locals.add parameter.id () !shared
               | Some _ | None -> ()) arguments
       | Some _ | None -> ());
      (* An eliminator applied to its handlers is lowered to a case, so
         its handlers' bodies run in place, not in stored closures. *)
      match Functional_ir.global head with
      | Some constant when Option.is_some (eliminated constant arguments) ->
          let scrutinee, cases = Internal_error.expected "eliminated" (eliminated constant arguments) in
          forwarded scrutinee;
          List.iter (fun (_, _, body) -> forwarded body) cases
      | Some constant when Option.is_some (natural_eliminated constant arguments) ->
          let scrutinee, if_zero, _, if_successor = Internal_error.expected "natural_eliminated" (natural_eliminated constant arguments) in
          List.iter forwarded [scrutinee; if_zero; if_successor]
      | Some _ | None ->
      match value.node with
      | Local _ | Global _ | Erased _ -> ()
      | Apply (f, x) -> forwarded f; forwarded x
      | Operation (_, operands) -> List.iter forwarded operands
      | Represent (_, element) -> forwarded element
      | Restrict restriction -> forwarded restriction.value
      | Measure measurement -> forwarded measurement.dictionary
      | Present presentation -> forwarded presentation.computed
      | Lambda (_, body) -> forward ~stored:true body
      | Let definition -> forwarded definition.bound; forwarded definition.within
      | Observe call -> List.iter forwarded (call.observed :: call.indices)
      (* A construction's fields run in a closure that owns what it
         captures, so they forward no borrowed callback. *)
      | Construct _ -> ()
      | Match matching -> forwarded matching.scrutinee;
          List.iter (fun (branch : Functional_ir.branch) -> forwarded branch.body) matching.branches in
    forward ~stored:false body;
    let owned = !owned in
    let shared = Locals.filter (fun id () -> not (Locals.mem id owned)) !shared in
    let shared_callback (local : local) = Locals.mem local.id shared in
    (* A construction's own calls receive its callbacks by value, cloned
       from those its layer's closure owns. *)
    let constructed = match body.node with
      | Construct _ -> true
      | Local _ | Global _ | Apply _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _
      | Observe _ | Measure _ | Present _ | Erased _ -> false in
    callable_requirements := Terms.add code.source (List.filter_map Fun.id (List.mapi (fun index (local : local) ->
        if (constructed || Locals.mem local.id owned) && Locals.mem local.id callable_names then Some (index, Escaping true)
        else if shared_callback local then Some (index, Borrowed) else None) parameters)) !callable_requirements;
    let named_local = Rust_definition.named_local ~control naming in
    (* A record parameter read only through the selectors of its fields
       is taken apart on entry, so that each read is a field's own local:
       a field moved out leaves the others in place, and no read copies
       the whole record. *)
    let selects id selector record = match Functional_ir.global selector, Functional_ir.local record with
      | Some constant, Some binding -> binding.id = id && Option.is_some (selector_index constant)
      | (Some _ | None), (Some _ | None) -> false in
    let rec selected_only id (value : Functional_ir.expression) = match value.node with
      | Apply (selector, record) when selects id selector record -> true
      | Local binding -> binding.id <> id
      | Global _ | Apply _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _
      | Measure _ | Present _ | Construct _ | Erased _ -> List.for_all (selected_only id) (Functional_ir.children value) in
    let rec selected id (value : Functional_ir.expression) = match value.node with
      | Apply (selector, record) when selects id selector record -> true
      | Local _ | Global _ | Apply _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _
      | Measure _ | Present _ | Construct _ | Erased _ -> List.exists (selected id) (Functional_ir.children value) in
    let destructuring = List.filter_map (fun (parameter : local) ->
        match List.find_opt (fun (datatype : Functional_ir.datatype) -> type_equal datatype.ty parameter.ty)
                input.source.datatypes with
        | Some {constructors = [constructor]; _} when not parameter.boxed && selected parameter.id body
            && selected_only parameter.id body ->
            (match Terms.find_opt constructor.constant constructors with
             | Some (destination, (Record_constructor (fields, _) as variant), parent, field_types)
               when not (List.exists (boxed parent) field_types) ->
                 let locals = List.map2 (fun (field : Functional_native.datatype_field) field_type ->
                     named_local field.name field_type) fields constructor.fields in
                 List.iteri (fun index local -> Hashtbl.replace destructured (parameter.id, index) local) locals;
                 Some (parameter, constructor_path destination variant, locals)
             | Some (_, (Named_constructor _ | Boolean_literal _ | Record_constructor _ | Tuple_constructor | Option_constructor _
                       | List_constructor _ | Array_constructor), _, _) | None -> None)
        | _ -> None) parameters in
    let state = {Rust_definition.signature = {code; generics; destination; parameters; callable_names; shared; unsigned_parameter};
                 naming; ownership; callbacks; calls} in
    let body = match Mapping.operation input.mappings code.source with
      | None -> List.fold_right (fun ((parameter : local), constructor, fields) body ->
          Match (Local parameter, [constructor, fields, body])) destructuring (expression state body)
      | Some operation ->
          (match operation.kind with Mapping.Constant -> Reference (external_path operation)
           | Function -> Call (external_path operation, List.map (fun local -> Local local) parameters)) in
    (* Sibling branches may reuse names. A later rewrite can introduce a
       binding outside those branches and use it inside them, so its name
       must be fresh in every branch. *)
    Locals.iter (fun _ (local : local) -> naming.used := Names.add local.name !(naming.used)) !(naming.locals);
    let unexpanded_body = body in
    let rec expand_updates value =
      Search_control.step control;
      let value = map_children expand_updates value in
      match value with
      | Call (name, arguments) ->
          (match Option.bind (Hashtbl.find_opt callees name) (fun constant ->
               Terms.find_opt constant !record_updates) with
           | Some (formals, template, dependencies, modules) when List.compare_lengths formals arguments = 0
               && List.for_all (fun argument -> match local_of argument with
                   | Some local -> not local.boxed
                   | None -> false) arguments
               && Calls.for_all (fun _ constant ->
                   let destination = Terms.find constant !values in
                   destination.visibility <> Layout.Private || prefix destination.modules (Rust_program.current_modules program)) dependencies ->
               (* Reading a local has no callback or allocation effects;
                  substituting it preserves the call's evaluation order.
                  Computed operands deliberately keep the ordinary call. *)
               let actuals = List.map (fun argument -> Internal_error.expected "local_of" (local_of argument)) arguments in
               let substitution = List.fold_left2 (fun found (formal : local) (actual : local) ->
                   Syntax.type_match formal.ty actual.ty found) [] formals actuals in
               let replacements = ref (List.fold_left2 (fun found (formal : local) actual ->
                   Locals.add formal.id actual found) Locals.empty formals actuals) in
               let local (original : local) = match Locals.find_opt original.id !replacements with
                 | Some actual -> actual
                 | None ->
                     let fresh = named_local original.name (substitute_types substitution original.ty) in
                     let fresh = {fresh with boxed = original.boxed} in
                     replacements := Locals.add original.id fresh !replacements;
                     fresh in
               let rebase name = match Calls.find_opt name dependencies with
                   | None -> name
                   | Some constant ->
                       let name = qualified (Terms.find constant !values) in
                       Hashtbl.replace callees name constant;
                       name in
               let rec instantiate value =
                 Search_control.step control;
                 match map_children instantiate value with
                 | Local value -> Local (local value)
                 | Reference name -> Reference (rebase name)
                 | Call (name, arguments) -> Call (rebase name, arguments)
                 | Construct (constructor, arguments) when constructor.option = None && constructor.list = None && not constructor.tuple ->
                     Construct ({constructor with path = absolute_path modules constructor.path}, arguments)
                 | Project (value, field, projected) -> Project (value, field, local projected)
                 | List_cons (head, tail, element, collection) ->
                     List_cons (head, tail, local element, local collection)
                 | Let (bound, value, body) -> Let (local bound, value, body)
                 | Vector (operation, arguments) ->
                     let operation = match operation with
                       | Vector_get (path, index) -> Vector_get (path, local index)
                       | Vector_set (path, array, index, slot) -> Vector_set (path, local array, local index, local slot)
                       | Vector_push array -> Vector_push (local array)
                       | Vector_modify (path, index, array, slot, entry) ->
                           Vector_modify (path, local index, local array, local slot, local entry)
                       | (Vector_length _ | Vector_make _ | Vector_fold _ | Vector_scan _) as operation -> operation in
                     Vector (operation, arguments)
                 | (Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Boolean _ | Decimal_string _
                 | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
                 | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_empty | List_match _
                 | Observation _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Match _) as value -> value in
               instantiate template
           | _ -> value)
      | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
      | Closure _ | Let _ | Match _ | Vector _) as value -> value in
    let body = expand_updates body in
    (* The field a selector call reads, and the constructor, field names
       and field types of a record local's type. A call's path is
       relative to its caller's module, so a selector is recognised by
       the constant this definition's call names, not by the path: one
       module's selector and another's definition may share a path. *)
    let selection name = Option.bind (Hashtbl.find_opt callees name) selector_index in
    let record_layout (record : local) = List.find_map (fun (datatype : Functional_ir.datatype) ->
        match datatype.constructors, Syntax.type_match_opt datatype.ty record.ty [] with
        | [constructor], Some substitution ->
            (match Terms.find_opt constructor.constant constructors with
             | Some (destination, (Record_constructor (fields, _) as variant), parent, field_types)
               when not (List.exists (boxed parent) field_types) ->
                 Some (constructor_path destination variant,
                       List.map (fun (field : Functional_native.datatype_field) -> field.name) fields,
                       List.map (substitute_types substitution) constructor.fields)
             | Some (_, (Named_constructor _ | Boolean_literal _ | Record_constructor _ | Tuple_constructor | Option_constructor _
                       | List_constructor _ | Array_constructor), _, _) | None -> None)
        | _ -> None) input.source.datatypes in
    (* A selector's result that is only borrowed is the record's field,
       borrowed in place. *)
    (* A peephole rewrite of nested IR shapes, each guarded: an exhaustive
       pattern would enumerate the IR at every nested position. *)
    let rec in_place value = match[@warning "-4"] value with
      | Borrow (Call (name, [Local record])) when Option.is_some (selection name) && not record.boxed ->
          (match record_layout record with
           | Some (_, names, types) ->
               let index = Internal_error.expected "selection" (selection name) in
               Borrow (Project (Local record, Internal_error.nth names index,
                                {id = 0; name = Internal_error.nth names index; ty = Internal_error.nth types index; boxed = false}))
           | None -> value)
      | value -> map_children in_place value in
    let body = in_place body in
    (* An array, list or record parameter the body only reads is
       borrowed: an array as a slice, a list as a reference to its
       deque, any other datatype by reference. A read
       borrows it already; it may also pass it on unchanged to itself,
       and a list may be taken apart front by front, its tail passed to
       itself in its place, when a loop then runs the recursion over the
       deque's iterator. A use moving an entry read from that iterator
       copies it, so a list whose entries carry an array stays owned. *)
    let self_call name arguments = (name = destination.name || name = qualified destination)
                                   && List.length arguments = List.length parameters in
    let by_reference = Rust_ownership.by_reference ~datatype_layout ~input in
    let context = {Rust_ownership.input; code; destination; parameters; datatype_layout; callable_names; named_local;
                   copy; carries_array; selection; record_layout; self_call; shared_callback; lent_positions;
                   updaters; lent_parameters; current_modules = Rust_program.current_modules program; variables; ownership;
                   callbacks; calls} in
    let body, lent_ids, repeated = Rust_ownership.apply context body in
    record_lending ();
    if !found_lending then raise Relend;
    (* The front of a borrowed list is a reference to its entry: a borrow
       of the entry is the reference itself, and a use that moves the
       entry copies it. *)
    (* A peephole rewrite of nested IR shapes, each guarded: an exhaustive
       pattern would enumerate the IR at every nested position. *)
    let rec copying (head : local) value = match[@warning "-4"] value with
      | Local local when local.id = head.id ->
          if copy head.ty then Dereference value else begin
            List.iter (fun name -> clone_variables := Names.add name !clone_variables) (variables head.ty);
            Clone value
          end
      | Borrow (Local local) when local.id = head.id -> Local local
      | Clone (Local local) | Borrow (Project (Local local, _, _)) when local.id = head.id -> value
      | value -> map_children (copying head) value in
    (* A field bound by reference is read through it: a borrow of the
       field is the reference itself, and a use that moves the field
       copies it. A match on the field takes it apart by reference in
       turn. *)
    (* A peephole rewrite of nested IR shapes, each guarded: an exhaustive
       pattern would enumerate the IR at every nested position. *)
    let rec referring (field : local) value = match[@warning "-4"] value with
      | Local local when local.id = field.id ->
          if copy field.ty then Dereference value else begin
            List.iter (fun name -> clone_variables := Names.add name !clone_variables) (variables field.ty);
            Clone value
          end
      | Borrow (Local local) when local.id = field.id -> Local local
      | Clone (Local local) | Borrow (Project (Local local, _, _)) when local.id = field.id -> value
      | Match (Local local as scrutinee, branches) when local.id = field.id && by_reference field.ty ->
          Match (scrutinee, List.map (fun (constructor, fields, body) ->
              constructor, fields, referring field body) branches)
      | value -> map_children (referring field) value in
    (* A peephole rewrite of nested IR shapes, each guarded: an exhaustive
       pattern would enumerate the IR at every nested position. *)
    let rec reading references value = match[@warning "-4"] value with
      | List_match (Local list, collection, nil, head, tail, cons) when List.mem list.id lent_ids ->
          List_match (Local list, collection, reading references nil, head, tail,
                      copying head (reading references cons))
      | Match (Local local as scrutinee, branches) when List.mem local.id references && by_reference local.ty ->
          Match (scrutinee, List.map (fun (constructor, (fields : local list), body) ->
              let body = reading (List.map (fun (field : local) -> field.id) fields @ references) body in
              constructor, fields, List.fold_left (fun body field -> referring field body) body fields) branches)
      | value -> map_children (reading references) value in
    let body = if lent_ids = [] then body else reading lent_ids body in
    let body = if !reference_parameters = [] then body else
        List.fold_left (fun body parameter -> referring parameter body)
          (reading (List.map (fun (local : local) -> local.id) !reference_parameters) body) !reference_parameters in
    (* A slot read and then written back with an entry computed from
       what it held is updated in place: the write already owns the
       array, and the slot's deque or vector is taken out of it, leaving
       an empty one until the write, so the read copies nothing. *)
    let takeable (field : local) = match Datatype_layout.find datatype_layout field.ty with
      | Some {binding = {representation = Some (Native_list _ | Native_array _); _}; _} -> true
      | Some {binding = {representation = Some (Variant | Record _ | Tuple | Native_boolean _ | Native_option _) | None; _}; _}
      | None -> false in
    (* A peephole rewrite of nested IR shapes, each guarded: an exhaustive
       pattern would enumerate the IR at every nested position. *)
    let rec written_back (array : local) (position : local) value = match[@warning "-4"] value with
      | Let (local, bound, body) when not (Locals.mem array.id (uses bound)) ->
          Option.map (fun (entry, operation) -> Let (local, bound, entry), operation) (written_back array position body)
      | Vector (Vector_set (path, updated, index, slot), [Local target; Borrow (Local at); entry])
        when target.id = array.id && at.id = position.id && not (Locals.mem array.id (uses entry)) ->
          Some (entry, (path, updated, index, slot))
      | _ -> None in
    (* A peephole rewrite of nested IR shapes, each guarded: an exhaustive
       pattern would enumerate the IR at every nested position. *)
    let rec modifying value = match[@warning "-4"] map_children modifying value with
      | Match (Vector (Vector_get _, [Borrow (Local array); Borrow (Local position)]),
               ([({option = Some false; _}, [], absent); ({option = Some true; _}, [field], present)]
               | [({option = Some true; _}, [field], present); ({option = Some false; _}, [], absent)])) as value
        when takeable field ->
          (match written_back array position present with
           | Some (entry, (path, updated, index, slot)) ->
               Vector (Vector_modify (path, index, updated, slot, field),
                       [Local array; Borrow (Local position); rename array updated absent; entry])
           | None -> value)
      | value -> value in
    let body = modifying body in
    (* A peephole rewrite of nested IR shapes, each guarded: an exhaustive
       pattern would enumerate the IR at every nested position. *)
    let rec cloned found value = match[@warning "-4"] value with
      | Clone (Local local | Project (_, _, local)) when not (is_function local.ty) -> local :: found
      | value -> List.fold_left cloned found (children value) in
    List.iter (fun (local : local) -> match clone_kind local.ty with
        | Some kind ->
            let array = carries_array [] local.ty in
            if array && forbid_clones then
              refuse Problem.OwnershipClone (Printf.sprintf
                "%s copies %s, which holds an array, and the target forbids copies" (path destination) local.name);
            clones := {Native.item = path destination; value = local.name; kind; array} :: !clones
        | None -> ()) (List.rev (cloned [] body));
    (* A result that is a single closure is returned as [impl Fn], unless
       an earlier definition, or this one, already called this one for a
       shared callable. *)
    let rec closure_tail = function
      | Let (local, value, body) -> Option.map (fun body -> Let (local, value, body)) (closure_tail body)
      | Shared_callable value -> Some value
      | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Closure _
      | Match _ | Vector _ -> None in
    let opaque = if is_function result_type && not (Terms.mem code.source !unsettled_uses) then closure_tail body
      else None in
    settled := Terms.add code.source () !settled;
    let body = match opaque with
      | Some body -> opaque_results := Terms.add code.source () !opaque_results; body
      | None -> body in
    (* A value whose type a carrier-only variable indexes is its carrier,
       so a requirement on that variable is no bound. *)
    let indexing = Names.diff (Names.of_list (variables (type_of code.source))) (Names.of_list signature_variables) in
    clone_variables := Names.diff !clone_variables indexing;
    static_variables := Names.diff !static_variables indexing;
    if not (Names.subset !clone_variables (Names.of_list signature_variables)) then
      refuse Problem.FunctionalRepresentation "a Clone requirement names a source type variable outside the function signature";
    if not (Names.subset !static_variables (Names.of_list signature_variables)) then
      refuse Problem.FunctionalRepresentation "a static requirement names a source type variable outside the function signature";
    clone_requirements := Terms.add code.source !clone_variables !clone_requirements;
    static_requirements := Terms.add code.source !static_variables !static_requirements;
    let callables = List.map (fun (local : local) ->
        let arguments, result = function_type local.ty in
        {name = Locals.find local.id callable_names;
         arguments = List.mapi (fun index argument ->
             if List.mem index (lent_positions local) then Shared (ty argument) else ty argument) arguments;
         result = ty result;
         repeated = shared_callback local || repeated local; cloned = Locals.mem local.id !clone_callbacks;
         escaping = Locals.mem local.id !escaping_callbacks}) callable_parameters in
    let requirements = List.mapi (fun index (local : local) ->
        if not (Locals.mem local.id callable_names) then None
        else Some (index, if Locals.mem local.id !escaping_callbacks then Escaping (Locals.mem local.id !clone_callbacks)
          else if shared_callback local then Borrowed else if repeated local then Repeated else Once)) parameters
      |> List.filter_map Fun.id in
    callable_requirements := Terms.add code.source requirements !callable_requirements;
    (* A presented Boolean value is a Rust value only when its actual
       lowered initializer is in the native const-safe fragment. Function
       calls stay functions. *)
    let boolean_value = parameters = [] &&
      (match Datatype_layout.find datatype_layout result_type with
       | Some group -> (match group.binding.representation with
           | Some (Native_boolean _) -> true
           | Some (Variant | Record _ | Tuple | Native_option _ | Native_list _ | Native_array _) | None -> false)
       | None -> false) in
    (match boolean_value, Mapping.representation input.mappings result_type, Mapping.operation input.mappings code.source with
     | true, Some ({codecs = Some codecs; _} as representation), None when not codecs.constant_safe ->
         raise (Refused [Problem.make ?primary:representation.contract.source Problem.MappingConstant
             "Rust constant representation needs an explicitly constant-safe constructor"])
     | _ -> ());
    if boolean_value && not (constant_expression body) then begin
      let name = Symbol_reference.name code.source in
      let primary = match definition.symbol.documentation with
        | Some doc -> Some (Documentation.span (Documentation.source doc))
        | None -> List.find_map (fun context -> List.find_map (fun (fact_name, origins) ->
            Search_control.step control;
            if String.starts_with ~prefix:(name ^ ".") (Ident.to_string fact_name) then List.nth_opt origins 0 else None)
            (Theory.fact_index context)) (input.source.theory :: input.source.contexts) in
      raise (Refused [Problem.make ?primary Problem.FunctionalConstant
          ("Rust Boolean value " ^ name ^
           " requires a constant-safe initializer; this computed body contains a call or unsupported constant expression")])
    end;
    let unsigned_uses = if Option.is_some unsigned_parameter then uses body else Locals.empty in
    let conversions, body = match Mapping.operation input.mappings code.source with
      | Some _ -> [], body
      | None -> List.filter_map (fun (local : local) ->
            match unsigned_storage local.ty with
            | Some storage when Rust_word.narrowing storage = Rust_word.Mask && Locals.mem local.id unsigned_uses ->
                Some (local, Normalize_unsigned (storage, Local local))
            | Some _ -> None
            | None -> match Mapping.representation input.mappings local.ty with
            | Some {codecs = Some _; _} -> Some (local, decode local.ty (Local local))
            | _ -> None) parameters, encode result_type body in
    (* Only unary identities may be eliminated at call sites. A projection
       with other supplied arguments must not discard their evaluation. *)
    (match unsigned_parameter, parameters, local_of body with
     | Some source, [parameter], Some selected when selected.id = parameter.id ->
         unsigned_identities := Terms.add code.source source !unsigned_identities
     | _ -> ());
    let constant = boolean_value in
    if constant then constants := Terms.add code.source () !constants;
    let result = {destination; constant; parameters = List.map (fun (local : local) -> local,
          match Locals.find_opt local.id callable_names with
          | Some name -> if shared_callback local then Shared (Parameter name) else Parameter name
          | None when List.mem local.id lent_ids ->
              let lent = ty local.ty in
              (match Datatype_layout.find datatype_layout local.ty with
               | Some {binding = {representation = Some (Native_array _); _}; _} ->
                   (match lent with
                    | Named (_, [element]) -> Shared (Slice element)
                    | Named _ | Parameter _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _ ->
                        refuse Problem.FunctionalRepresentation "a borrowed array parameter is not a vector")
               | Some {binding = {representation = Some (Variant | Record _ | Tuple | Native_boolean _ | Native_option _
                                                         | Native_list _) | None; _}; _}
               | None -> Shared (boundary_type local.ty))
          | None -> boundary_type local.ty) parameters;
     generics; clone_variables = !clone_variables; static_variables = !static_variables;
     result = (match boundary_type result_type with
         | Callable (arguments, result) when Option.is_some opaque -> Opaque (arguments, result)
         | (Parameter _ | Named _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _) as result -> result);
     callables; conversions; body;
     documentation = Functional_native.definition_documentation
         (List.map (fun (binding : Functional_native.datatype_binding) -> binding.documentation) input.datatypes) definition} in
    (* A function taking a record apart and building it again from its
       fields, one replaced by its other parameter, is a record update. *)
    (* A nested IR shape: an exhaustive pattern would enumerate the IR at
       every nested position. *)
    (match[@warning "-4"] parameters, body with
     | [_; _], Match (Local record, [constructor, fields, Construct (built, arguments)])
       when constructor.path = built.path && Option.is_some built.fields
            && List.compare_lengths fields arguments = 0 ->
         let replaced = List.concat (List.mapi (fun index ((field : local), argument) -> match local_of argument with
             | Some local when local.id = field.id -> []
             | Some local -> [index, local]
             | None -> [(-1), field]) (List.combine fields arguments)) in
         let position (local : local) = List.find_index (fun (parameter : local) -> parameter.id = local.id) parameters in
         (match replaced, position record with
          | [index, update], Some record when index >= 0 && Option.is_some (position update)
                                              && not (List.mem (Internal_error.nth parameters record).id lent_ids) ->
              let built = {built with path = absolute_path (Rust_program.current_modules program) built.path} in
              updaters := Terms.add code.source (built, index, record, Internal_error.expected "position" (position update)) !updaters
          | _ -> ())
     | _ -> ());
    (* Restrict summaries to an acyclic setter spine without callbacks
       or case handlers. Local definitions retain their original scope
       and are freshened together with the operation temporaries. *)
    let rec update_spine = function
      | Local record -> Some (record, 0)
      | Call (name, arguments) ->
          (match Option.bind (Hashtbl.find_opt callees name) (fun constant -> Terms.find_opt constant !updaters) with
           | Some (_, _, record, _) when List.length arguments = 2 ->
               Option.map (fun (record, count) -> record, count + 1) (update_spine (Internal_error.nth arguments record))
           | _ -> None)
      | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _
      | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
      | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _
      | Project _ | Observation _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _
      | Match _ | Vector _ -> None in
    let rec straight value =
      Search_control.step control;
      match value with
      | Callback _ | Owned_callback _ | Invoke _ | Invoke_value _ | Closure _
      | Match _ | List_match _ | Conditional _ | Conjoin _ | Disjoin _ -> false
      | Call (name, _) when name = destination.name || name = qualified destination -> false
      | (Local _ | Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _
      | Negate _ | Equal _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _
      | List_empty | Project _ | Observation _ | Call _ | Box _ | Shared_callable _ | Let _ | Vector _) as value ->
          List.for_all straight (children value) in
    (match update_spine unexpanded_body with
     | Some (record, count) when count > 1 && lent_ids = [] && Option.is_none definition.recursion
         && List.exists (fun (parameter : local) -> parameter.id = record.id) parameters
         && List.for_all (fun (parameter : local) -> not parameter.boxed && not (is_function parameter.ty)
                && Option.is_none (Mapping.representation input.mappings parameter.ty)) parameters
         && Option.is_none (Mapping.representation input.mappings result_type)
         && Option.is_none (Mapping.operation input.mappings code.source)
         && straight unexpanded_body ->
           let rec dependencies found value =
             Search_control.step control;
             let found = match value with
               | Call (name, _) | Reference name -> Option.fold ~none:found ~some:(fun constant -> Calls.add name constant found)
                   (Hashtbl.find_opt callees name)
               | Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Boolean _
               | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
               | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _
               | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Invoke _
               | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _ | Match _ | Vector _ -> found in
             List.fold_left dependencies found (children value) in
           record_updates := Terms.add code.source
               (parameters, unexpanded_body, dependencies Calls.empty unexpanded_body, (Rust_program.current_modules program)) !record_updates
     | _ -> ());
    complete code.source; result in
  let rec lower definition = try lower_once definition with Relend -> lower definition in
  lower
