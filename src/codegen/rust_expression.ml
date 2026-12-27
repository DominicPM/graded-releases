[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Rust_ir

let lower program types forms eliminations unsigned_operations =
  let context = Rust_program.context program in
  let control = control context and input = input context in
  let variables = Type_parameters.names ~control in
  let natural = natural context and carrier = carrier context in
  let native_natural = native_natural context in
  let natural_path = Rust_program.natural_path and natural_literal = Rust_program.natural_literal in
  let unsigned_storage = Rust_program.unsigned_storage program in
  let external_path = Rust_program.external_path in
  let {Rust_program.values; constants; clone_requirements; static_requirements; callable_requirements; shared_parameters;
       lent_parameters; callable_results; parameter_types; opaque_results; settled; unsettled_uses; unsigned_identities; equated; _} =
    Rust_program.tables program in
  (* Whether a definition receives its function parameter at this index
     as a shared callable value, which its callers pass as any other value. *)
  let shared_parameter constant index =
    List.mem index (Option.value ~default:[] (Terms.find_opt constant !shared_parameters)) in
  let valid = Rust_program.valid in
  let datatype_layout = datatype_layout context in
  let codata = codata context in
  let native_codata = native_codata context and codata_boundary = codata_boundary context in
  let qualified = Rust_program.qualified program in
  let codata_path = Rust_program.codata_path program in
  let encode = Rust_program.encode program and decode = Rust_program.decode program in
  let constructors = Rust_constructors.table forms and constructor_path = Rust_constructors.path forms in
  let selector_index = Rust_eliminations.selector_index eliminations
  and eliminated = Rust_eliminations.eliminated eliminations
  and natural_eliminated = Rust_eliminations.natural_eliminated eliminations
  and analysed = Rust_eliminations.analysed eliminations in
  let boxed = Rust_types.boxed types and ty = Rust_types.ty program in
  let callback_lending = Rust_program.callback_lending program and lend = Rust_program.lend program in
  let named_callback = Rust_program.named_callback program in
  let carries_array = Rust_types.carries_array program in
  let mapped_boundary = Rust_types.mapped_boundary program in
  let arity ty = List.length (fst (function_type ty)) in
  let bind state ?boxed binding = Rust_definition.bind ~control ~valid state.Rust_definition.naming ?boxed binding in
  let named_local state = Rust_definition.named_local ~control state.Rust_definition.naming in
  let fresh_local state = named_local state "argument" in
  let shared_callback = Rust_definition.shared_callback and store_callback = Rust_definition.store_callback in
  (* The natural model's tests take their operands by reference and
     return a Boolean holding no borrow of them. *)
  let natural_test = function
    | Natural_operation.Equal | Compare -> true
    | Add | Subtract | Multiply | Divide_remainder | Successor | Predecessor | Literal _ -> false in
  let operand ~borrows value = if borrows then Borrow value else value in
  let check_natural_result = check_natural_result context in
  let bound_instance = Rust_definition.bound_instance in
  let same = Rust_eliminations.same and occurs = Rust_eliminations.occurs in
  let shareable = Rust_eliminations.shareable eliminations in
  let rec expression state (value : Functional_ir.expression) =
    let {Rust_definition.callable_names; _} = state.Rust_definition.signature in
    let {Rust_definition.locals; used; destructured; _} = state.Rust_definition.naming in
    let {Rust_definition.clone_variables; static_variables; forced_repeated; escaping_callbacks; _} = state.Rust_definition.ownership in
    let {Rust_definition.callees; common; _} = state.Rust_definition.calls in
    Search_control.step control;
    match List.find_opt (fun (part, _) -> same part value) !common with
    | Some (_, local) -> Local local
    | None ->
    match value.node with
    | Operation (operation, [left; right]) when Functional_operation.kind operation = Unsigned_addition ->
        let storage = match unsigned_storage left.ty with Some storage -> storage
          | None -> refuse Problem.FunctionalOperation "selected source operation has no selected Rust unsigned view" in
        Word (Rust_unsigned.addition unsigned_operations operation storage, [expression state left; expression state right])
    | Operation (operation, [operand]) when Functional_operation.kind operation = Unsigned_encode ->
        let storage = match unsigned_storage operand.ty with Some storage -> storage
          | None -> refuse Problem.FunctionalOperation "an encoded value has no selected Rust unsigned view" in
        let model = match natural with Some model -> model
          | None -> refuse Problem.MappingNatural "encoding an unsigned view needs a selected Rust natural model" in
        Rust_unsigned.encode_natural unsigned_operations model storage (expression state operand)
    | Operation (operation, [operand]) when Functional_operation.kind operation = Unsigned_decode ->
        let storage = match unsigned_storage value.ty with Some storage -> storage
          | None -> refuse Problem.FunctionalOperation "a decoded value has no selected Rust unsigned view" in
        Rust_unsigned.decode_natural unsigned_operations storage operand
    | Operation (operation, [left; right]) when Functional_operation.kind operation = Enumeration_equality ->
        Option.iter (fun (group : Datatype_layout.group) -> equated := group.binding.destination :: !equated)
          (Datatype_layout.find datatype_layout left.ty);
        Equal (expression state left, expression state right)
    (* The second operand of a bound connective is evaluated only when
       the first does not decide, as Rust's own [&&] and [||] do. *)
    | Operation (operation, [left; right]) when Functional_operation.kind operation = Boolean_connective Conjunction ->
        Conjoin (expression state left, expression state right)
    | Operation (operation, [left; right]) when Functional_operation.kind operation = Boolean_connective Disjunction ->
        disjoin (expression state left) (expression state right)
    (* The second operand of a bound alternative is evaluated only in the
       arm where the first is absent. *)
    | Operation (operation, [first; second]) when Functional_operation.kind operation = Option_alternative ->
        (* A native option has one type argument, its entry. *)
        let destination, element = match[@warning "-4"] Datatype_layout.find datatype_layout first.ty, first.ty with
          | Some group, Type_application (_, [element], _) -> group.binding.destination, element
          | _ -> refuse Problem.FunctionalRepresentation "a bound alternative needs its native option's entry type" in
        let option present = constructor_path destination (Option_constructor present) in
        let scrutinee = expression state first in
        let present = named_local state "present" element in
        let otherwise = expression state second in
        Match (scrutinee, [option false, [], otherwise; option true, [present], Construct (option true, [Local present])])
    (* A bound scan is Rust's own, which tests the entries in order and
       stops at the first that decides it. Like a fold, it borrows its
       list and clones each entry it tests, unless an entry holds an
       array, which is moved out of the list instead; the test is a
       shared reference. *)
    | Operation (operation, [test; list])
      when Functional_operation.kind operation = List_scan Exists
           || Functional_operation.kind operation = List_scan For_all ->
        (* A kernel type shape: the list's single type argument. *)
        let owned = match[@warning "-4"] list.ty with
          | Type_application (_, [element], _) -> carries_array [] element
          | _ -> refuse Problem.FunctionalRepresentation "a native list scan needs the list's entry type" in
        if not owned then
          List.iter (fun name -> clone_variables := Names.add name !clone_variables) (variables list.ty);
        let test = callback_argument state ~mode:Borrowed (Functional_operation.source operation) 0 test in
        let list = expression state list in
        Vector (Vector_scan (Functional_operation.kind operation = List_scan Exists, owned),
                [(if owned then list else Borrow list); test])
    | Operation (operation, operands) when Functional_operation.kind operation = Quotient_operation ->
        let (selected : Mapping.operation), remaining, call = quotient_call operation operands in
        (match selected.kind, operands, remaining with
         (* A constant is a value, not a call. *)
         | Mapping.Constant, [], [] -> decode value.ty (Reference (external_path selected))
         | (Constant | Function), _, [] -> call (List.map (expression state) operands)
         | (Constant | Function), _, _ -> partial_call state call operands remaining ~stored:true ~repeated:true ~escaping:true)
    | Operation (operation, operands) when Option.is_some (Functional_operation.array operation) ->
        let operation = Internal_error.expected "Functional_operation.array" (Functional_operation.array operation) in
        let arity = Array_operation.arity operation in
        if List.length operands > arity then
          refuse Problem.FunctionalOperationArity "a native array operation is applied to more than its operands";
        let conversion = array_conversion and cloned () = array_cloned state operation in
        (* Each operand that is not already a local is bound to one in
           source order, so the array is moved, or borrowed, only after
           every other operand has been evaluated. *)
        let bound hint (operand : Functional_ir.expression) k =
          let value = expression state operand in
          match local_of value with
          | Some _ -> k value
          | None -> let local = named_local state hint operand.ty in Let (local, value, k (Local local)) in
        let array_hint = "array" in
        let rec mentions (record : local) (operand : Functional_ir.expression) = match Functional_ir.local operand with
          | Some binding -> binding.id = record.id
          | None -> List.exists (mentions record) (Functional_ir.children operand) in
        (* A nested Rust IR shape, guarded: an exhaustive pattern would
           enumerate the IR at every nested position. *)
        let read_in_place (operand : Functional_ir.expression) besides k = match[@warning "-4"] expression state operand with
          | Call (name, [Local record]) as value
            when Option.is_some (Option.bind (Hashtbl.find_opt callees name) selector_index)
                 && not (List.exists (mentions record) besides) -> k value
          | Local _ as value -> k value
          | value -> let local = named_local state array_hint operand.ty in Let (local, value, k (Local local)) in
        if List.length operands < arity then
          partial_array state operation operands ~stored:true ~repeated:true ~escaping:true
        else
        (match Array_operation.kind operation, operands with
         | Index, [array; position] ->
             cloned ();
             read_in_place array [position] (fun array ->
                 Vector (Vector_get (conversion Natural_model.Index "index", named_local state "index" Syntax.nat_type),
                         [Borrow array; Borrow (expression state position)]))
         | Length, [array] ->
             read_in_place array [] (fun array -> Vector (Vector_length (conversion Natural_model.Of_index "of_index"), [Borrow array]))
         | Update, [array; position; entry] ->
             let entry_type = entry.Functional_ir.ty in
             bound array_hint array (fun array -> bound "index" position (fun position -> bound "entry" entry (fun entry ->
                 Vector (Vector_set (conversion Natural_model.Index "index", named_local state "updated" (Array_operation.array operation),
                                     named_local state "index" Syntax.nat_type, named_local state "slot" entry_type),
                         [array; Borrow position; entry]))))
         | Push, [array; entry] ->
             bound array_hint array (fun array -> bound "entry" entry (fun entry ->
                 Vector (Vector_push (named_local state "extended" (Array_operation.array operation)), [array; entry])))
         | Make, [count; entry] ->
             cloned ();
             bound "count" count (fun count ->
                 Vector (Vector_make (conversion Natural_model.Index "index"), [Borrow count; expression state entry]))
         (* A fold borrows its array and clones each entry it combines,
            unless an entry holds an array, which is moved out of the
            array instead; the callback is a shared reference. *)
         | Fold, [combine; initial; array] ->
             (* A kernel type shape: the array's single type argument. *)
             let owned = match[@warning "-4"] Array_operation.array operation with
               | Type_application (_, [element], _) -> carries_array [] element
               | _ -> refuse Problem.FunctionalRepresentation "a native array fold needs the array's entry type" in
             if not owned then cloned ();
             let combine = callback_argument state ~mode:Borrowed (Array_operation.source operation) 0 combine in
             let array = expression state array in
             Vector (Vector_fold owned, [(if owned then array else Borrow array); expression state initial; combine])
         | (Index | Length | Update | Push | Make | Fold), _ ->
             refuse Problem.FunctionalOperationArity "a native array operation has another number of operands")
    | Operation (operation, operands) ->
        let constructor arity arguments =
          match Terms.find_opt (Functional_operation.source operation) constructors with
          | Some (destination, variant, parent, fields) when List.length fields = arity ->
              let arguments = List.map2 (fun field argument ->
                  if boxed parent field then Box argument else argument) fields arguments in
              Construct (constructor_path destination variant, arguments)
          | _ -> refuse Problem.FunctionalOperation
              "natural constructors require an unselected Peano datatype representation" in
        let unsupported () = refuse Problem.FunctionalOperation
            "this Rust backend lowers selected unsigned additions and unmapped natural constructors" in
        (match Functional_operation.kind operation, natural with
         | Natural kind, Some model ->
             (* A successor chain over a literal is the literal it denotes. *)
             let kind, operands = match Natural_lowering.successor_literal kind operands with
               | Some digits when Option.is_some (Natural_model.path model Natural_model.Literal) ->
                   Natural_operation.Literal digits, []
               | _ -> kind, operands in
             let role, arity, literal = Natural_lowering.describe kind in
             if List.length operands > arity then refuse Problem.FunctionalOperationArity
                 "the natural operation is overapplied";
             check_natural_result kind value.ty;
             let path = match Natural_model.path model role with Some path -> natural_path model path
               | None -> refuse Problem.MappingNaturalOperation
                   ("the Rust natural model does not supply the operation " ^ Natural_model.role_name role) in
             let borrows = natural_test kind in
             if List.length operands < arity then
               partial_natural state path operands (fst (function_type value.ty))
                 ~borrows ~stored:true ~repeated:true ~escaping:true
             else (match literal with
               | Some digits -> natural_literal model digits
               | None -> Call (path, List.map (operand ~borrows) (List.map (expression state) operands)))
         | Natural kind, None ->
             (match kind, operands with
              | Natural_operation.Literal "0", [] -> constructor 0 []
              | Successor, [operand] -> constructor 1 [expression state operand]
              (* The bare successor is the closure building its successor. *)
              | Successor, [] ->
                  partial_call state (constructor 1) [] [Syntax.nat_type] ~stored:true ~repeated:true ~escaping:true
              | (Add | Subtract | Multiply | Equal | Compare | Divide_remainder | Successor | Predecessor | Literal _), _ ->
                  unsupported ())
         | (Unsigned_addition | Unsigned_encode | Unsigned_decode | Quotient_operation | Enumeration_equality | Array _
           | Boolean_connective _ | List_scan _ | Option_alternative), _ -> unsupported ())
    | Represent (_, element) -> expression state element
    | Restrict restriction -> expression state restriction.value
    | Measure measurement -> expression state measurement.dictionary
    | Present presentation -> expression state presentation.computed
    | Let definition ->
        let bound = expression state definition.bound in
        let local = bind state definition.binding in
        Let (local, bound, expression state definition.within)
    | Construct fields ->
        (* A codata value is a cell holding the closure that computes its
           layer: it owns what it captures, so it is ['static], as is an
           indexed field, a shared callable of its indices. *)
        let binding, _ = match native_codata value.ty with Some found -> found
          | None -> refuse Problem.FunctionalCodata "a codata value under an external observation contract is not constructed natively" in
        let escaping parameters body =
          let free = List.fold_left (fun free (local : local) -> Locals.remove local.id free) (uses body) parameters in
          let captures = Locals.bindings free |> List.map (fun (id, _) -> Locals.find id !locals) in
          List.iter (fun (local : local) ->
              if is_function local.ty && Locals.mem local.id callable_names then begin
                if shared_callback state local then
                  refuse Problem.FunctionalHigherOrder "a codata value cannot capture a borrowed recursive callback";
                escaping_callbacks := Locals.add local.id () !escaping_callbacks;
                forced_repeated := Locals.add local.id true !forced_repeated
              end else List.iter (fun name -> static_variables := Names.add name !static_variables) (variables local.ty))
            captures;
          captures in
        let field (field : Functional_ir.codata_field) = match field.arguments with
          | [] -> expression state field.result
          | arguments ->
              let parameters = List.map (fun argument -> bind state argument) arguments in
              let body = expression state field.result in
              Shared_callable (Closure {parameters = List.map (fun (local : local) -> local, ty local.ty) parameters;
                  captures = escaping parameters body; repeatable = true; escaping = true; result = None; initializers = []; body}) in
        let layer = Construct ({path = qualified binding.layer; fields = Some binding.fields; tuple = false;
                                list = None; option = None; phantom = None}, List.map field fields) in
        List.iter (fun name -> static_variables := Names.add name !static_variables) (variables value.ty);
        Call (qualified binding.destination ^ "::new", [Closure {parameters = []; captures = escaping [] layer;
            repeatable = false; escaping = true; result = None; initializers = []; body = layer}])
    | Observe call when Option.is_some (native_codata call.observed.ty) ->
        let binding, _ = Internal_error.expected "native_codata" (native_codata call.observed.ty) in
        let field = Internal_error.nth binding.fields call.observation.position in
        (* A nested observation reads its layer in place, without a clone. *)
        let observed = match expression state call.observed with
          | Observation (place, outer, _) -> Observation (place, outer, false)
          | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
          | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
          | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
          | List_match _ | Project _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
          | Closure _ | Let _ | Match _ | Vector _) as observed -> observed in
        if call.indices = [] then begin
          List.iter (fun name -> clone_variables := Names.add name !clone_variables) (variables value.ty);
          Observation (observed, field, true)
        end else Invoke_value (Observation (observed, field, false), List.map (expression state) call.indices)
    | Observe call ->
        let view = match codata call.observed.ty with Some view -> view
          | None -> refuse Problem.FunctionalCodata "codata observations require a selected external observation contract" in
        if not (List.for_all codata_boundary (call.observation.result :: call.observation.indices)) then
          refuse Problem.FunctionalCodata "codata observer boundaries require ground first-order native types without external conversions";
        let target = match Codata_external.observer view call.observation.constant with Some target -> target
          | None -> refuse Problem.FunctionalCodata "the selected codata contract does not cover the observation" in
        Call (codata_path view target, List.map (expression state) (call.observed :: call.indices))
    (* A proposition is never evaluated: its presentation is [()], and
       a predicate's is the closure that ignores its arguments. *)
    | Erased _ when is_function (Functional_ir.present_carriers carrier value.ty) ->
        let parameters = List.map (fresh_local state) (fst (function_type (Functional_ir.present_carriers carrier value.ty))) in
        Shared_callable (Closure {parameters = List.map (fun (local : local) -> local, bound_instance state (ty local.ty)) parameters;
          captures = []; repeatable = true; escaping = true; result = None; initializers = []; body = Reference "()"})
    | Erased _ -> Reference "()"
    (* A callback parameter used as a value is kept as a shared callable,
       so the parameter must be an owned [Fn + 'static]. *)
    | Local binding ->
        let local = bind state binding in
        if is_function binding.ty && Locals.mem local.id callable_names then begin
          if shared_callback state local then
            refuse Problem.FunctionalHigherOrder "Rust stored callables cannot hold borrowed recursive callbacks";
          store_callback state local;
          escaping_callbacks := Locals.add local.id () !escaping_callbacks;
          forced_repeated := Locals.add local.id true !forced_repeated;
          Shared_callable (Owned_callback local)
        end else Local local
    | Lambda _ ->
        let bindings, body = Functional_ir.lambdas value in
        let parameters = List.map (fun binding -> Search_control.step control; bind state binding) bindings in
        (* A lambda returning a function, such as [λr. represent (k r)]
           at a function carrier, is stored eta-expanded: the closure
           takes the remaining arguments too and applies its body's
           value to them. *)
        let expected = fst (function_type value.ty) in
        let missing = List.filteri (fun index _ -> index >= List.length parameters) expected
                      |> List.map (fresh_local state) in
        if List.length parameters > List.length expected
           || (missing <> [] && List.exists mapped_boundary (body.ty :: expected)) then
          refuse Problem.FunctionalHigherOrder "Rust stored closures must expose their complete argument list";
        let body = match missing with
          | [] -> expression state body
          | _ -> Invoke_value (expression state body, List.map (fun local -> Local local) missing) in
        let parameters = parameters @ missing in
        let free = List.fold_left (fun free (local : local) -> Locals.remove local.id free) (uses body) parameters in
        let captures = Locals.bindings free |> List.map (fun (id, _) -> Locals.find id !locals) in
        List.iter (fun (local : local) ->
            if is_function local.ty && Locals.mem local.id callable_names then begin
              if shared_callback state local then
                refuse Problem.FunctionalHigherOrder "Rust stored closures cannot capture borrowed recursive callbacks";
              escaping_callbacks := Locals.add local.id () !escaping_callbacks;
              forced_repeated := Locals.add local.id true !forced_repeated
            end) captures;
        List.iter (fun (local : local) ->
            if not (Locals.mem local.id callable_names) then List.iter (fun name ->
              static_variables := Names.add name !static_variables) (variables local.ty)) captures;
        Shared_callable (Closure {parameters = List.map (fun (local : local) -> local, ty local.ty) parameters;
          captures; repeatable = true; escaping = true; result = None; initializers = []; body})
    (* A presented natural is zero when it equals the literal zero, and
       otherwise the successor of its predecessor. *)
    | Match matching when native_natural matching.scrutinee.ty ->
        let zero, successor = match Natural_lowering.branches matching with
          | Some branches -> branches
          | None -> refuse Problem.FunctionalConstructor "a natural match needs its zero and successor branches" in
        (match successor.fields with
         | [field] -> natural_case state matching.scrutinee zero.body field successor.body
         | _ -> refuse Problem.FunctionalConstructor "a natural successor branch binds one predecessor")
    | Match {scrutinee; branches = [branch]; _}
      when (match Terms.find_opt branch.constructor constructors with
          | Some (_, Array_constructor, _, _) -> true
          | Some (_, (Named_constructor _ | Boolean_literal _ | Record_constructor _ | Tuple_constructor
                     | Option_constructor _ | List_constructor _), _, _) | None -> false) ->
        (* A native array is matched by converting it to the deque of
           its entries, which the branch binds. *)
        let scrutinee = expression state scrutinee in
        let outer = !used in
        let list = match branch.fields with
          | [field] -> bind state field
          | _ -> refuse Problem.FunctionalConstructor "a native array branch binds the one list it wraps" in
        let body = expression state branch.body in
        used := outer;
        let entries = Convert ("::std::collections::VecDeque::from", false, scrutinee) in
        (match local_of body with
         | Some selected when selected.id = list.id -> entries
         | Some _ | None -> Let (list, entries, body))
    | Match matching ->
        case state matching.scrutinee (List.map (fun (branch : Functional_ir.branch) ->
            branch.constructor, branch.fields, branch.body) matching.branches)
    | Apply _ | Global _ ->
        let head, arguments = Functional_ir.applications value in
        (match Functional_ir.global head with
         | Some constant ->
             (* A selector of a destructured local reads the field's local. *)
             let destructured_field = match arguments with
               | [argument] -> Option.bind (Functional_ir.local argument) (fun binding ->
                   Option.bind (selector_index constant) (fun index -> Hashtbl.find_opt destructured (binding.id, index)))
               | _ -> None in
             let unmapped = Option.is_none (Mapping.operation input.mappings constant) in
             (match destructured_field with
              | Some local -> Local local
              | None ->
             (* A saturated case analysis by a datatype's eliminator,
                given one abstraction over each constructor's fields, is a
                match, which evaluates only the branch taken. *)
             match if unmapped then eliminated constant arguments else None with
             | Some (scrutinee, cases) -> case state scrutinee cases
             | None ->
             (* So is the naturals' case analysis of a presented natural. *)
             match if unmapped then natural_eliminated constant arguments else None with
             | Some (scrutinee, if_zero, field, if_successor) -> natural_case state scrutinee if_zero field if_successor
             | None ->
             if not (Terms.mem constant constructors) &&
                (match Terms.find_opt constant !callable_results with
                 | Some (arity, _) -> List.length arguments < arity | None -> false) then
               partial_value state constant arguments
             else
             let arguments = if Terms.mem constant constructors then List.map (expression state) arguments
               else helper_arguments state constant arguments in
             (match Terms.find_opt constant constructors with
              | Some (destination, variant, parent, fields) ->
                  let name = constructor_path destination variant in
                  if List.length arguments > List.length fields then
                    refuse Problem.FunctionalHigherOrder "Rust constructor is overapplied";
                  if List.length arguments = List.length fields then
                    (match variant with
                     | Boolean_literal value -> Boolean value
                     | List_constructor false -> List_empty
                     | List_constructor true -> (match arguments, fields with
                         | [head; tail], [head_type; tail_type] -> List_cons (head, tail, fresh_local state head_type, fresh_local state tail_type)
                         | _ -> Internal_error.violated "a cons has a head and a tail and two field types")
                     | Array_constructor -> (match arguments with
                         | [list] -> Convert ("::std::vec::Vec::from", false, list)
                         | _ -> Internal_error.violated "an array constructor wraps one list")
                     | Named_constructor _ | Record_constructor _ | Tuple_constructor | Option_constructor _ ->
                         Construct (name, List.map2 (fun field argument -> if boxed parent field then Box argument else argument) fields arguments))
                  else begin
                    let expected, result = function_type (type_of constant) in
                    (* A function-space field, such as a node's family of
                       children, is a shared callable both as the closure's
                       parameter and in the constructed value. *)
                    if List.exists mapped_boundary (result :: expected) then
                      refuse Problem.FunctionalHigherOrder "Rust partial constructors require unmapped boundaries";
                    (* Bind supplied fields before creating the repeatable closure. *)
                    let supplied = List.length arguments in
                    let provided = List.mapi (fun index value -> fresh_local state (Internal_error.nth expected index), value) arguments in
                    let missing = List.filteri (fun index _ -> index >= supplied) expected |> List.map (fresh_local state) in
                    let args = List.map (fun (local, _) -> Local local) provided @ List.map (fun local -> Local local) missing in
                    let body = match variant, args, fields with
                      | List_constructor true, [head; tail], [head_type; tail_type] ->
                          List_cons (head, tail, fresh_local state head_type, fresh_local state tail_type)
                      | List_constructor _, _, _ ->
                          refuse Problem.FunctionalConstructor "invalid partial native-list constructor"
                      | Array_constructor, [list], _ -> Convert ("::std::vec::Vec::from", false, list)
                      | Array_constructor, _, _ ->
                          refuse Problem.FunctionalConstructor "invalid partial native-array constructor"
                      | (Named_constructor _ | Boolean_literal _ | Record_constructor _ | Tuple_constructor | Option_constructor _), _, _ ->
                          Construct (name, List.map2 (fun field argument -> if boxed parent field then Box argument else argument) fields args) in
                    let captures = List.map fst provided in
                    List.iter (fun (local : local) -> List.iter (fun name -> static_variables := Names.add name !static_variables)
                        (variables local.ty)) captures;
                    let closure = Shared_callable (Closure {parameters = List.map (fun local -> local, ty local.ty) missing;
                        captures; repeatable = true; escaping = true; result = None; initializers = []; body}) in
                    List.fold_right (fun (local, value) body -> Let (local, value, body)) provided closure
                  end
              | None -> helper_call state constant arguments))
         | None ->
             let arguments = List.map (expression state) arguments in
             match Functional_ir.local head with
             | Some binding ->
                 let local = bind state binding in
                 if not (is_function local.ty) then
                   refuse Problem.FunctionalHigherOrder "Rust indirect calls require a callable value";
                 if List.length arguments <> List.length (fst (function_type local.ty)) then
                   refuse Problem.FunctionalHigherOrder "Rust callback calls must be fully saturated";
                 Invoke (local, arguments)
             | None ->
                 let expected, result = function_type head.ty in
                 if List.is_empty expected || List.length arguments <> List.length expected ||
                    List.exists mapped_boundary (head.ty :: result :: expected) then
                   refuse Problem.FunctionalHigherOrder "Rust indirect calls require a saturated unmapped callable boundary";
                 Invoke_value (expression state head, arguments))
  (* A helper's arguments: a callback where it takes a function, among
     the arguments it takes before returning any callable. *)
  and helper_arguments state constant arguments =
    let expected = fst (function_type (type_of constant)) in
    let arity = match Terms.find_opt constant !callable_results with
      | Some (arity, _) -> arity
      | None -> List.length expected in
    List.mapi (fun index argument ->
        if index < arity && is_function (Internal_error.nth expected index) && not (shared_parameter constant index)
        then callback_argument state constant index argument
        else expression state argument) arguments
  (* A call of a placed helper at its translated arguments, at least as
     many as it takes before returning any callable. *)
  and helper_call state constant arguments =
    let {Rust_definition.unsigned_parameter; _} = state.Rust_definition.signature in
    let {Rust_definition.clone_variables; static_variables; _} = state.Rust_definition.ownership in
    let {Rust_definition.callees; _} = state.Rust_definition.calls in
    let expected, final_result = function_type (type_of constant) in
    let arity, result = match Terms.find_opt constant !callable_results with
      | Some shape -> shape
      | None -> refuse Problem.FunctionalDependency "native expression names an unrecovered helper" in
    if List.length arguments < arity ||
       List.length arguments <> List.length expected && List.length arguments <> arity then
      refuse Problem.FunctionalHigherOrder "Rust helper calls must be saturated at the callable boundary";
    let destination = match Terms.find_opt constant !values with Some destination -> destination
      | None -> refuse Problem.FunctionalDependency "native expression names an unplaced helper" in
    clone_variables := Names.union !clone_variables
      (Option.value ~default:Names.empty (Terms.find_opt constant !clone_requirements));
    static_variables := Names.union !static_variables
      (Option.value ~default:Names.empty (Terms.find_opt constant !static_requirements));
    let supplied = List.filteri (fun index _ -> index < arity) arguments in
    let rest = List.filteri (fun index _ -> index >= arity) arguments in
    let expected_supplied = List.filteri (fun index _ -> index < arity) expected in
    if is_function result && (Option.is_some (Mapping.operation_entry input.mappings constant) ||
        List.exists mapped_boundary (result :: expected)) then
      refuse Problem.MappingCallable "Rust callable-return boundaries require unmapped operations and types";
    (* Eliminating a source helper does not waive placement
       or independent-file visibility checks. *)
    if Option.is_some unsigned_parameter && Terms.mem constant !unsigned_identities then
      (ignore (qualified destination);
       match arguments with [argument] -> argument | _ ->
        refuse Problem.FunctionalMappingUnsigned "a checked identity helper was not saturated")
    else
    let supplied = List.map2 encode expected_supplied supplied in
    Hashtbl.replace callees (qualified destination) constant;
    (* An application evaluates its computed operands in source order
       before the call uses them together ({!Functional_ownership}), but
       Rust calls [helper(a)] before it evaluates the operands of the
       callable that call returns. When one of those computes, each
       computed operand is bound first, in source order. *)
    let rec computed = function
      | Local _ | Callback _ | Owned_callback _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _
      | List_empty | Closure _ -> false
      | Borrow value | Clone value | Box value | Shared_callable value -> computed value
      | Dereference _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
      | Normalize_unsigned _ | Word _ | Construct _ | List_cons _ | List_match _ | Project _ | Observation _
      | Call _ | Invoke _ | Invoke_value _ | Let _ | Match _ | Vector _ -> true in
    let bindings, supplied, rest = if not (List.exists computed rest) then [], supplied, rest else
        let bound = List.map2 (fun ty argument ->
            if computed argument then let local = named_local state "operand" ty in Some (local, argument), Local local
            else None, argument) expected (supplied @ rest) in
        let arguments = List.map snd bound in
        List.filter_map fst bound, List.filteri (fun index _ -> index < arity) arguments,
        List.filteri (fun index _ -> index >= arity) arguments in
    let value = if Terms.mem constant !constants then Reference (qualified destination)
      else Call (qualified destination, lend constant supplied) in
    if is_function result && not (Terms.mem constant !settled) then
      unsettled_uses := Terms.add constant () !unsettled_uses;
    (* A returned [impl Fn] is shared only when it is kept. *)
    if rest = [] then decode result
        (if Terms.mem constant !opaque_results then Shared_callable value else value)
    else List.fold_right (fun (local, argument) body -> Let (local, argument, body)) bindings
        (decode final_result (Invoke_value (value, rest)))
  (* A presented natural is zero when it equals the literal zero, and
     otherwise the successor of its predecessor, bound to [field] when the
     successor branch uses it. Only the branch taken is evaluated. *)
  and natural_case state (scrutinee : Functional_ir.expression) zero field successor =
    let {Rust_definition.used; _} = state.Rust_definition.naming in
    let model = Internal_error.expected "natural" natural in
    let path role = match Natural_model.path model role with
      | Some path -> natural_path model path
      | None -> refuse Problem.MappingNaturalOperation
          "testing a Rust natural needs the model's literal, equality and predecessor" in
    let value = expression state scrutinee in
    let tested, bind_scrutinee = match local_of value with
      | Some local -> local, Fun.id
      | None -> let local = fresh_local state scrutinee.ty in local, (fun body -> Let (local, value, body)) in
    let is_zero = Call (path Natural_model.Equal, [Borrow (Local tested); Borrow (natural_literal model "0")]) in
    let if_zero = expression state zero in
    let outer = !used in
    let predecessor = bind state field in
    let body = expression state successor in
    used := outer;
    let if_successor = if Locals.mem predecessor.id (uses body) then
        Let (predecessor, Call (path Predecessor, [Local tested]), body)
      else body in
    bind_scrutinee (conditional is_zero if_zero if_successor)
  (* A case analysis of a lowered value, given each constructor
     with the names its branch binds and the branch's body. *)
  and case state (matched : Functional_ir.expression) cases =
    let {Rust_definition.common; _} = state.Rust_definition.calls in
    Search_control.step control;
    (* Only the calls the scrutinee makes whatever it evaluates to: not
       the second operand of a connective, nor a branch of a case analysis
       within it, whose own scrutinee alone is evaluated whatever it gives. *)
    let rec calls found (value : Functional_ir.expression) =
      let found = if shareable value && not (List.exists (same value) found) then found @ [value] else found in
      match value.node with
      | Operation (operation, operands) -> List.fold_left calls found (Functional_operation.strict_operands operation operands)
      | Apply _ -> (match analysed value with
          | Some scrutinee -> calls found scrutinee
          | None -> List.fold_left calls found (Functional_ir.children value))
      | Local _ | Global _ | Lambda _ | Match _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _
      | Present _ | Construct _ | Erased _ -> found in
    (* A call within another that is computed once already is too. *)
    let repeated = List.fold_left (fun kept part ->
        if List.exists (fun (_, _, body) -> occurs part body) cases
           && not (List.exists (fun outer -> occurs part outer) kept)
        then kept @ [part] else kept) [] (calls [] matched) in
    if repeated = [] then matched_case state matched cases else begin
      let outer = !common in
      let bindings = List.map (fun (part : Functional_ir.expression) ->
          let bound = expression state part in
          let local = named_local state "computed" part.ty in
          common := (part, local) :: !common;
          local, bound) repeated in
      let value = matched_case state matched cases in
      common := outer;
      List.fold_right (fun (local, bound) body -> Let (local, bound, body)) bindings value
    end
  and matched_case state (matched : Functional_ir.expression) cases =
    let {Rust_definition.used; _} = state.Rust_definition.naming in
    let scrutinee = expression state matched in
    let branches = List.map (fun (constructor, bindings, body) ->
        let destination, variant, parent, fields = match Terms.find_opt constructor constructors with
          | Some found -> found
          | None -> refuse Problem.FunctionalConstructor "a native case matches a constructor with no selected native datatype" in
        let name = constructor_path destination variant in
        if List.length fields <> List.length bindings then refuse Problem.FunctionalConstructor "native case field count differs from its constructor";
        (* A branch's names are in scope only within it: a sibling
           branch may bind the same names. *)
        let outer = !used in
        let fields = List.map2 (fun field binding -> bind state ~boxed:(boxed parent field) binding) fields bindings in
        let body = expression state body in
        used := outer;
        name, fields, body) cases in
    let polarities = List.map (fun (constructor, bindings, _) ->
        Search_control.step control;
        match Terms.find constructor constructors with
        | _, Boolean_literal value, _, [] when bindings = [] -> Some value
        | _, (Named_constructor _ | Boolean_literal _ | Record_constructor _ | Tuple_constructor | Option_constructor _
             | List_constructor _ | Array_constructor), _, _ -> None) cases in
    (* A peephole over nested IR shapes, each guarded: an exhaustive
       pattern would enumerate the IR at every nested position. *)
    (match[@warning "-4"] polarities, branches with
     | _, [({list = Some false; _}, [], nil); ({list = Some true; _}, [head; tail], cons)]
     | _, [({list = Some true; _}, [head; tail], cons); ({list = Some false; _}, [], nil)] ->
         (* The deque binding spans the match arm, including the
            head and tail names that were scoped while lowering it. *)
         used := Names.add head.name (Names.add tail.name !used);
         List_match (scrutinee, fresh_local state matched.ty, nil, head, tail, cons)
     | [Some false; Some true], [_, [], no; _, [], yes]
     | [Some true; Some false], [_, [], yes; _, [], no] -> conditional scrutinee yes no
     | _, [constructor, fields, Local selected] ->
         let names = match constructor.fields with
           | Some names -> Some names
           | None when constructor.tuple -> Some (List.mapi (fun index _ -> string_of_int index) fields)
           | _ -> None in
         (match names, List.find_index (fun (field : local) -> field.id = selected.id) fields with
          | Some names, Some index -> Project (scrutinee, Internal_error.nth names index, selected)
          | _ -> Match (scrutinee, branches))
     | _ -> Match (scrutinee, branches))
  and partial_value state constant arguments =
    let {Rust_definition.callable_names; _} = state.Rust_definition.signature in
    let {Rust_definition.locals; _} = state.Rust_definition.naming in
    let {Rust_definition.clone_variables; static_variables; forced_repeated; escaping_callbacks; _} = state.Rust_definition.ownership in
    let {Rust_definition.reference_parameters; _} = state.Rust_definition.callbacks in
    Search_control.step control;
    let expected, result = function_type (type_of constant) in
    let arity, _ = match Terms.find_opt constant !callable_results with
      | Some shape -> shape
      | None -> refuse Problem.FunctionalDependency "partial helper has no recovered definition" in
    let supplied = List.length arguments in
    if arity > List.length expected || supplied >= arity ||
       Option.is_some (Mapping.operation_entry input.mappings constant) ||
       List.exists mapped_boundary (result :: expected) then
      refuse Problem.FunctionalHigherOrder "returned partial helpers require unmapped callable boundaries";
    let missing = List.filteri (fun index _ -> index >= supplied) expected in
    if List.exists is_function missing then
      refuse Problem.FunctionalHigherOrder "returned partial helpers require first-order remaining arguments";
    let parameters = List.map (fresh_local state) missing in
    (* Evaluate non-local supplied expressions once, outside the closure,
       in source order. Already-bound callbacks are captured directly, and
       a named first-order function is passed as the function itself. *)
    let bound = ref [] in
    let mode index = Option.bind (Terms.find_opt constant !callable_requirements) (List.assoc_opt index) in
    let supplied_values = List.mapi (fun index (argument : Functional_ir.expression) ->
        let argument_type = Internal_error.nth expected index in
        let callback = is_function argument_type && not (shared_parameter constant index)
                       && match Functional_ir.local argument, Functional_ir.global argument with
          | Some binding, _ -> Locals.mem binding.id callable_names
          | None, Some callback -> named_callback callback && Option.is_some (mode index)
          | None, None -> false in
        if callback then callback_argument state constant index argument else
          let value = expression state argument in
          let callable = is_function argument_type && not (shared_parameter constant index) in
          let declared = Option.value ~default:argument_type
              (Option.bind (Terms.find_opt constant !parameter_types) (fun types -> List.nth_opt types index)) in
          let adapted, adapter = if callable then declared_adapter state declared argument_type
            else false, (fun local -> Local local) in
          (* A closure capturing nothing, such as a constructor's, is
             given in place to every call the closure makes: it costs
             nothing to build, and shared it would be borrowed through
             its [Rc] where it could be copied. *)
          match[@warning "-4"] value, mode index, callback_lending constant index with
          | Shared_callable (Closure ({captures = []; initializers = []; _} as closure)), Some (Once | Repeated), []
            when callable && not adapted -> Closure {closure with escaping = false}
          | Shared_callable (Closure ({captures = []; initializers = []; _} as closure)), Some Borrowed, []
            when callable && not adapted -> Borrow (Closure {closure with escaping = false})
          | _ ->
            let local = fresh_local state argument_type in
            bound := (local, value) :: !bound;
            if callable then begin
              match mode index, callback_lending constant index with
              (* A callable value given where the helper lends some of
                 its callback's arguments is called by a closure taking
                 those arguments by reference, copying them where the
                 callable consumes them. *)
              | Some (Once | Repeated | Borrowed as mode), (_ :: _ as lent) when not adapted ->
                  let parameters = List.map (fresh_local state) (fst (function_type argument_type)) in
                  reference_parameters := List.filteri (fun position _ -> List.mem position lent) parameters @
                                          !reference_parameters;
                  let closure = Closure {parameters = List.mapi (fun position (parameter : local) ->
                      parameter, if List.mem position lent then Shared (ty parameter.ty) else ty parameter.ty) parameters;
                      captures = [local]; repeatable = mode <> Once; escaping = false; result = None; initializers = [];
                      body = Invoke (local, List.map (fun parameter -> Local parameter) parameters)} in
                  if mode = Borrowed then Borrow closure else closure
              | _, _ :: _ ->
                  refuse Problem.FunctionalHigherOrder
                    "a Rust callback receiving arguments by reference is given only as an abstraction, a callback parameter or a callable value"
              | (Some Once | Some Repeated), [] when not adapted -> Borrow (Dereference (Local local))
              | Some Borrowed, [] when not adapted -> Borrow (Borrow (Dereference (Local local)))
              (* An owned callback, such as the step a fold stores in
                 the closures it builds, is an owned adapter calling the
                 shared callable evaluated once outside the closure. *)
              | Some (Escaping _), [] -> adapter local
              | Some (Once | Repeated | Borrowed), [] -> refuse Problem.FunctionalHigherOrder
                  "returned partial helpers borrow callbacks only at their declared shape"
              | None, [] -> refuse Problem.FunctionalHigherOrder "returned partial helpers have no callback representation"
            end
            else Local local) arguments in
    let destination = match Terms.find_opt constant !values with
      | Some destination -> destination
      | None -> refuse Problem.FunctionalDependency "partial helper has no placed definition" in
    clone_variables := Names.union !clone_variables
        (Option.value ~default:Names.empty (Terms.find_opt constant !clone_requirements));
    static_variables := Names.union !static_variables
        (Option.value ~default:Names.empty (Terms.find_opt constant !static_requirements));
    (* A helper returning a function, such as a fold into a state
       transformer, is called at its callable boundary, and the
       callable it returns receives the remaining arguments. *)
    let direct = List.filteri (fun index _ -> index < arity - supplied) parameters in
    let rest = List.filteri (fun index _ -> index >= arity - supplied) parameters in
    let actual = List.map2 encode (List.filteri (fun index _ -> index < arity) expected)
        (supplied_values @ List.map (fun local -> Local local) direct) in
    let call = Call (qualified destination, lend constant actual) in
    let body = if rest = [] then decode result call else begin
        if not (Terms.mem constant !settled) then unsettled_uses := Terms.add constant () !unsettled_uses;
        decode result (Invoke_value (call, List.map (fun local -> Local local) rest))
      end in
    let free = List.fold_left (fun free (local : local) -> Locals.remove local.id free) (uses body) parameters in
    let captures = Locals.bindings free |> List.map (fun (id, _) -> Locals.find id !locals) in
    List.iter (fun (local : local) ->
        if is_function local.ty && Locals.mem local.id callable_names then begin
          if shared_callback state local then
            refuse Problem.FunctionalHigherOrder "returned partial helpers cannot capture borrowed recursive callbacks";
          escaping_callbacks := Locals.add local.id () !escaping_callbacks;
          forced_repeated := Locals.add local.id true !forced_repeated
        end;
        if not (Locals.mem local.id callable_names) then List.iter (fun name ->
            static_variables := Names.add name !static_variables) (variables local.ty)) captures;
    let closure = Shared_callable (Closure {parameters = List.map (fun local -> local, ty local.ty) parameters;
        captures; repeatable = true; escaping = true; result = None; initializers = []; body}) in
    List.fold_left (fun body (local, value) -> Let (local, value, body)) closure !bound
  (* A callee's declared parameter type may group a callable's
     arguments differently from its instance: a fold's [α → β] at a
     function [β] takes one argument and returns a stored callable,
     whereas a local callable of the instance type takes every argument
     at once. The result says whether the two differ, and gives the
     owned closure presenting a local callable of the instance type in
     the declared form, converting function arguments it receives in
     the declared form back to the instance form. *)
  and declared_adapter state declared instance =
    let {Rust_definition.static_variables; _} = state.Rust_definition.ownership in
    Search_control.step control;
    let substitution = Syntax.type_match declared instance [] in
    let instantiate declared = substitute_types substitution declared in
    let rec shape declared =
      if is_function declared then
        let arguments, result = function_type declared in
        Callable (List.map shape arguments, shape result)
      else ty (instantiate declared) in
    let adapted declared = shape declared <> ty (instantiate declared) in
    let remaining declared = fst (function_type (instantiate (snd (function_type declared)))) in
    let rec to_declared ~owned declared (local : local) =
      let arguments = fst (function_type declared) and rest = List.map (fresh_local state) (remaining declared) in
      let parameters = List.map (fun argument -> fresh_local state (instantiate argument), shape argument) arguments in
      let converted = List.map2 (fun (parameter, _) argument -> from_declared argument parameter) parameters arguments in
      let body, result = match rest with
        | [] -> Invoke (local, converted), None
        | _ -> Shared_callable (Closure {parameters = List.map (fun (item : local) -> item, ty item.ty) rest;
                 captures = local :: List.map fst parameters; repeatable = true; escaping = true; result = None;
                 initializers = []; body = Invoke (local, converted @ List.map (fun item -> Local item) rest)}),
               Some (ty (instantiate (snd (function_type declared)))) in
      let closure = Closure {parameters; captures = [local]; repeatable = true; escaping = true; result; initializers = []; body} in
      if owned then closure else Shared_callable closure
    and from_declared declared (local : local) =
      if not (adapted declared) then Local local else
      let arguments = fst (function_type declared) and rest = List.map (fresh_local state) (remaining declared) in
      let parameters = List.map (fun argument -> fresh_local state (instantiate argument)) arguments in
      let converted = List.map2 (fun parameter argument ->
          if adapted argument then to_declared ~owned:false argument parameter else Local parameter) parameters arguments in
      let call = Invoke (local, converted) in
      Shared_callable (Closure {parameters = List.map (fun (item : local) -> item, ty item.ty) (parameters @ rest);
          captures = [local]; repeatable = true; escaping = true; result = None; initializers = [];
          body = if rest = [] then call else Invoke_value (call, List.map (fun item -> Local item) rest)}) in
    adapted declared, fun local ->
      let arguments, result = function_type instance in
      if List.exists mapped_boundary (result :: arguments) then
        refuse Problem.FunctionalHigherOrder "Rust escaping callbacks require unmapped boundaries";
      List.iter (fun name -> static_variables := Names.add name !static_variables) (variables instance);
      to_declared ~owned:true declared local
  (* The selected external contract of a quotient operation, the source
     types of the operands a call omits, and its call at all of its
     operands' values. *)
  and quotient_call operation operands =
    let selected = match Mapping.operation input.mappings (Functional_operation.source operation) with
      | Some selected -> selected
      | None -> refuse Problem.QuotientOperationMapping "selected quotient operation lost its external contract" in
    (match selected.target, Rust_program.current_destination program with
     | "crate" :: path, Some caller when Rust_program.located program ~file:caller.file path ->
         raise (Refused [Problem.make ?primary:selected.contract.source Problem.MappingNamespace
             "A quotient operation cannot delegate to a generated declaration"])
     | _ -> ());
    let quotient = Internal_error.expected "Functional_operation.quotient" (Functional_operation.quotient operation) in
    let types = Source_quotient_operation.argument_types quotient in
    let remaining = List.filteri (fun index _ -> index >= List.length operands) types in
    selected, remaining, (fun arguments -> decode (Source_quotient_operation.result_type quotient)
        (Call (external_path selected, List.map2 encode types arguments)))
  (* The natural model's conversion for a native array operation. *)
  and array_conversion (role : Natural_model.role) name = match Option.bind natural (fun model ->
      Option.map (natural_path model) (Natural_model.path model role)) with
    | Some path -> path
    | None -> refuse Problem.MappingNaturalOperation
        ("Rust array operations need the natural model's " ^ name ^ " role")
  (* An entry read or repeated is cloned from the array. *)
  and array_cloned state operation =
    let {Rust_definition.clone_variables; _} = state.Rust_definition.ownership in
    List.iter (fun name -> clone_variables := Names.add name !clone_variables)
      (variables (Array_operation.array operation))
  (* A native array operation given only some of its operands is the
     closure of the rest, the supplied ones evaluated once, before it; the
     ownership pass clones what it captures for each call. A fold takes its
     combiner as a callback, so it is always given all of its operands. *)
  and partial_array state operation operands ~stored ~repeated ~escaping =
    let conversion = array_conversion and cloned () = array_cloned state operation in
    let inputs = fst (function_type (type_of (Array_operation.source operation))) in
    let remaining = List.filteri (fun index _ -> index >= List.length operands) inputs in
    let array_type = Array_operation.array operation in
    let call arguments = match Array_operation.kind operation, arguments with
      | Index, [array; position] ->
          cloned ();
          Vector (Vector_get (conversion Natural_model.Index "index", named_local state "index" Syntax.nat_type),
                  [Borrow array; Borrow position])
      | Length, [array] -> Vector (Vector_length (conversion Natural_model.Of_index "of_index"), [Borrow array])
      | Update, [array; position; entry] ->
          Vector (Vector_set (conversion Natural_model.Index "index", named_local state "updated" array_type,
                              named_local state "index" Syntax.nat_type, named_local state "slot" (Internal_error.nth inputs 2)),
                  [array; Borrow position; entry])
      | Push, [array; entry] -> Vector (Vector_push (named_local state "extended" array_type), [array; entry])
      | Make, [count; entry] -> cloned (); Vector (Vector_make (conversion Natural_model.Index "index"), [Borrow count; entry])
      | Fold, _ -> refuse Problem.FunctionalHigherOrder
          "a Rust native array fold takes its combiner as a callback, so it must be applied to all of its operands"
      | (Index | Length | Update | Push | Make), _ ->
          refuse Problem.FunctionalOperationArity "a native array operation has another number of operands" in
    partial_call state call operands remaining ~stored ~repeated ~escaping
  and partial_natural state path operands remaining ~borrows ~stored ~repeated ~escaping =
    partial_call state (fun arguments -> Call (path, List.map (operand ~borrows) arguments))
      operands remaining ~stored ~repeated ~escaping
  (* A partial call is the closure of its remaining operands. Evaluate
     supplied operands before constructing the closure. The ownership pass
     clones retained values for repeatable callbacks. *)
  and partial_call state call operands remaining ~stored ~repeated ~escaping =
    Search_control.step control;
    let supplied = List.map (fun (operand : Functional_ir.expression) ->
        let argument = expression state operand in
        fresh_local state operand.ty, argument) operands in
    let parameters = List.map (fresh_local state) remaining in
    let body = call (List.map (fun local -> Local local) (List.map fst supplied @ parameters)) in
    let captures = List.map fst supplied in
    let closure = Closure {parameters = List.map (fun local -> local, ty local.ty) parameters;
        captures; repeatable = repeated; escaping; result = None; initializers = []; body} in
    let closure = if stored then Shared_callable closure else closure in
    List.fold_right (fun (local, value) body -> Let (local, value, body)) supplied closure
  and callback_argument state ?mode callee index (value : Functional_ir.expression) =
    let {Rust_definition.code; callable_names; _} = state.Rust_definition.signature in
    let {Rust_definition.locals; _} = state.Rust_definition.naming in
    let {Rust_definition.clone_variables; static_variables; forced_repeated; escaping_callbacks; clone_callbacks; _} = state.Rust_definition.ownership in
    let {Rust_definition.lending; fixed; reference_parameters; _} = state.Rust_definition.callbacks in
    Search_control.step control;
    let mode = match mode, Option.bind (Terms.find_opt callee !callable_requirements) (List.assoc_opt index) with
      | Some mode, _ | None, Some mode -> mode
      | None, None when term_equal callee code.source ->
          refuse Problem.FunctionalHigherOrder "a Rust recursive call must forward its callback parameter unchanged"
      | None, None -> refuse Problem.FunctionalHigherOrder "Rust helper has no selected callback representation at this argument" in
    let escaping = match mode with Escaping clone -> Some clone | Once | Repeated | Borrowed -> None in
    let repeated = mode <> Once in
    (* The arguments the callee passes the callback by reference. *)
    let lent = if term_equal callee code.source then [] else callback_lending callee index in
    (* A callback that consumes an argument the callee lends is the
       closure it lowers to, taking that argument by reference and
       copying it where the callback moves it. *)
    let wrapped value =
      let rec wrapped = function
        | Borrow value -> Borrow (wrapped value)
        | Let (local, bound, body) -> Let (local, bound, wrapped body)
        | Shared_callable value -> Shared_callable (wrapped value)
        | Closure closure -> Closure (wrapped_closure closure)
        | Local _ | Callback _ | Owned_callback _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _
        | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
        | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _
        | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Match _ | Vector _ ->
            refuse Problem.FunctionalHigherOrder
                 "a Rust callback receiving arguments by reference is given only as a closure"
      and wrapped_closure closure =
        let references = List.filteri (fun position _ -> List.mem position lent) closure.parameters in
        reference_parameters := List.map fst references @ !reference_parameters;
        {closure with parameters = List.mapi (fun position (local, parameter) ->
             local, if List.mem position lent then Shared parameter else parameter) closure.parameters} in
      if lent = [] then value else wrapped value in
    (* A shared reference to an owned callback, closure or function. *)
    let borrowed value = if mode = Borrowed then Borrow value else value in
    (* The owned adapter that stores a shared callable [local] of the
       instance type as the callee's parameter declares it: a fold's
       [α → β] at a function [β] takes one argument and returns the stored
       callable of the rest, where the instance takes them all at once. *)
    let stored (local : local) =
      let declared = Option.value ~default:local.ty
          (Option.bind (Terms.find_opt callee !parameter_types) (fun types -> List.nth_opt types index)) in
      snd (declared_adapter state declared local.ty) local in
    (* A constructor, bare or given some of its fields, lowers to the
       closure building its value, after the supplied fields are bound;
       as a callback that closure is passed itself. *)
    let rec constructor_closure = function
      | Shared_callable closure -> closure
      | Let (local, value, body) -> Let (local, value, constructor_closure body)
      | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
      | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
      | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
      | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Closure _
      | Match _ | Vector _) as other -> other in
    (* A local callable passed on. *)
    let passed_on (local : local) =
        (* A callback parameter passed on receives its arguments as
           the first callee it reaches passes them; a local callable
           takes them by value. *)
        let taken =
          if Locals.mem local.id callable_names && not (term_equal callee code.source) then
            match Hashtbl.find_opt fixed local.id with
            | Some positions -> positions
            | None -> Hashtbl.replace fixed local.id lent; Hashtbl.replace lending local.id lent; lent
          else if Locals.mem local.id callable_names then lent
          else [] in
        (* Given to a callee that lends different arguments, it is
           called by a closure taking the arguments as the callee
           passes them: one the callable takes by reference is lent
           to it, and one only the callee lends is copied where the
           callable consumes it. *)
        if taken <> lent then begin
          if Option.is_some escaping then
            refuse Problem.FunctionalHigherOrder
              "a Rust stored callback is passed on to a callee receiving different arguments by reference";
          let parameters = List.map (fresh_local state) (fst (function_type local.ty)) in
          reference_parameters := List.filteri (fun position _ -> List.mem position lent) parameters @
                                  !reference_parameters;
          if Locals.mem local.id callable_names && not (shared_callback state local) && repeated then
            forced_repeated := Locals.add local.id true !forced_repeated;
          borrowed (Closure {parameters = List.mapi (fun position (parameter : local) ->
              parameter, if List.mem position lent then Shared (ty parameter.ty) else ty parameter.ty) parameters;
              captures = [local]; repeatable = repeated; escaping = false; result = None; initializers = [];
              body = Invoke (local, List.map (fun parameter -> Local parameter) parameters)})
        end else
        (match escaping with
         (* A local shared callable, such as a closure's argument, is
            passed through an owned adapter calling it. *)
         | Some _ when not (Locals.mem local.id callable_names) -> stored local
         | Some clone ->
             if shared_callback state local then
               refuse Problem.FunctionalHigherOrder "Rust escaping callbacks require an owned callback parameter";
             escaping_callbacks := Locals.add local.id () !escaping_callbacks;
             forced_repeated := Locals.add local.id true !forced_repeated;
             if clone then clone_callbacks := Locals.add local.id () !clone_callbacks;
             Owned_callback local
         | None ->
             if not (Locals.mem local.id callable_names) then
               borrowed (Borrow (Dereference (Local local)))
             else if shared_callback state local then Callback local else begin
               if repeated then forced_repeated := Locals.add local.id true !forced_repeated;
               borrowed (Callback local)
             end) in
    (* The callback parameter at this position, which a self call passes
       on in place of an erased predicate: erased values are all alike. *)
    let forwarded = if not (term_equal callee code.source) then None else
        match List.nth_opt state.Rust_definition.signature.parameters index with
        | Some (parameter : local) when Locals.mem parameter.id callable_names -> Some parameter
        | Some _ | None -> None in
    match value.node with
    | Erased _ when Option.is_some forwarded -> passed_on (Internal_error.expected "forwarded" forwarded)
    | Erased _ ->
        let parameters = List.map (fresh_local state) (fst (function_type (Functional_ir.present_carriers carrier value.ty))) in
        let closure = Closure {parameters = List.mapi (fun position (local : local) ->
            local, if List.mem position lent then Shared (ty local.ty) else ty local.ty) parameters;
            captures = []; repeatable = repeated; escaping = Option.is_some escaping; result = None; initializers = [];
            body = Reference "()"} in
        if Option.is_some escaping then closure else borrowed closure
    | Operation (operation, operands) ->
        wrapped (match Functional_operation.kind operation, natural with
         | Natural kind, Some model ->
             let role, arity, _ = Natural_lowering.describe kind in
             if List.length operands >= arity then
               refuse Problem.FunctionalOperationArity "a natural callback must be partially applied";
             check_natural_result kind value.ty;
             let path = match Natural_model.path model role with
               | Some path -> natural_path model path
               | None -> refuse Problem.MappingNaturalOperation
                   ("the Rust natural model does not supply the callback " ^ Natural_model.role_name role) in
             (* A test borrows its operands, so as a callback it is a closure
                taking them by value. *)
             let borrows = natural_test kind in
             if operands = [] && not borrows && lent = [] then borrowed (Reference path)
             else borrowed (partial_natural state path operands (fst (function_type value.ty))
                 ~borrows ~stored:false ~repeated ~escaping:(Option.is_some escaping))
         | Quotient_operation, _ ->
             let _, remaining, call = quotient_call operation operands in
             if remaining = [] then
               refuse Problem.FunctionalOperationArity "a quotient callback must be partially applied";
             borrowed (partial_call state call operands remaining
                 ~stored:false ~repeated ~escaping:(Option.is_some escaping))
         | Array _, _ ->
             let array_operation = Internal_error.expected "Functional_operation.array" (Functional_operation.array operation) in
             if List.length operands >= Array_operation.arity array_operation then
               refuse Problem.FunctionalOperationArity "a native array callback must be partially applied";
             borrowed (partial_array state array_operation operands
                 ~stored:false ~repeated ~escaping:(Option.is_some escaping))
         | (Unsigned_addition | Unsigned_encode | Unsigned_decode | Natural _ | Enumeration_equality
           | Boolean_connective _ | List_scan _ | Option_alternative), _ ->
             refuse Problem.FunctionalHigherOrder "this operation has no native callback representation")
    | Local binding -> passed_on (bind state binding)
    (* A constructor passed as a callback is the closure applying it. *)
    | Global constant when Terms.mem constant constructors ->
        wrapped (borrowed (constructor_closure (expression state value)))
    | Global constant ->
        let destination = match Terms.find_opt constant !values with Some destination -> destination
          | None -> refuse Problem.FunctionalDependency "Rust callback function has no placed definition" in
        let expected = fst (function_type (type_of constant)) in
        if List.exists is_function expected then
          refuse Problem.FunctionalHigherOrder "Rust higher-order function items need an additional callable representation";
        (match Terms.find_opt constant !callable_results with
         | Some (arity, _) when arity = List.length expected -> ()
         | _ -> refuse Problem.FunctionalHigherOrder
             "Rust named callbacks cannot cross a callable-return boundary");
        clone_variables := Names.union !clone_variables
          (Option.value ~default:Names.empty (Terms.find_opt constant !clone_requirements));
        static_variables := Names.union !static_variables
          (Option.value ~default:Names.empty (Terms.find_opt constant !static_requirements));
        (* An escaping callback is ['static], and so is a function item
           instantiated at the type variables of its type. *)
        if Option.is_some escaping then
          List.iter (fun name -> static_variables := Names.add name !static_variables) (variables value.ty);
        (* A function lending a parameter, or given an argument the
           callee lends, is passed as a closure calling it. *)
        if Terms.mem constant !lent_parameters || lent <> [] then begin
          let parameters = List.map (fresh_local state) expected in
          wrapped @@ borrowed (Closure {parameters = List.map (fun (local : local) -> local, ty local.ty) parameters;
              captures = []; repeatable = true; escaping = Option.is_some escaping; result = None; initializers = [];
              body = Call (qualified destination, lend constant (List.map (fun local -> Local local) parameters))})
        end else
        borrowed (Reference (qualified destination))
    | (Apply _ | Lambda _) when Option.is_some escaping ->
        (* An owned adapter implements Fn over the stored Rc callable;
           Rc itself does not implement the Fn trait. A function
           argument, such as a node's family of children, reaches it
           as a shared callable and is passed on as one. *)
        let callback = expression state value in
        let local = fresh_local state value.ty in
        wrapped (Let (local, callback, stored local))
    | Lambda _ ->
        (* A callee whose parameter is a generic function, such as a map
           over a list, takes a callback of its declared arguments; the
           rest of a curried lambda is the stored callable it returns. A
           lambda opening with fewer, such as [λm (k, v). t], whose pair
           pattern leaves [uncurry (λk v. t)] after its first argument,
           takes the others too and applies its body's value to them, as
           a stored closure does: a helper short of them, such as
           [uncurry], is called with them. *)
        let expected = arity (Option.value ~default:value.ty
            (Option.bind (Terms.find_opt callee !parameter_types) (fun types -> List.nth_opt types index))) in
        let bindings, body = Functional_ir.lambdas ~limit:expected value in
        let parameters = List.fold_right (fun binding found -> bind state binding :: found) bindings [] in
        let arguments, _ = function_type value.ty in
        let given = List.length parameters in
        let missing = List.filteri (fun position _ -> position >= given && position < expected) arguments
                      |> List.map (fresh_local state) in
        (* The applied value takes its arguments owned, and returns no
           further callable. *)
        if given + List.length missing <> expected
           || (missing <> [] && (List.length arguments > expected || List.exists (fun position -> position >= given) lent
                                 || List.exists mapped_boundary (body.ty :: arguments))) then
          refuse Problem.FunctionalHigherOrder "Rust callback closures must expose their complete argument list";
        let parameters = parameters @ missing in
        let references = List.filteri (fun position _ -> List.mem position lent) parameters in
        reference_parameters := references @ !reference_parameters;
        let result = if missing = [] && Option.is_some (Functional_ir.opened 1 body) then Some (ty body.ty) else None in
        let body = match missing with
          | [] -> expression state body
          | _ ->
              let missing = List.map (fun local -> Local local) missing in
              let head, arguments = Functional_ir.applications body in
              (match Functional_ir.global head with
               | Some constant
                 when not (Terms.mem constant constructors) && Terms.mem constant !values &&
                      (match Terms.find_opt constant !callable_results with
                       | Some (arity, _) -> List.length arguments + List.length missing = arity
                       | None -> false) ->
                   helper_call state constant (helper_arguments state constant arguments @ missing)
               | Some _ | None -> Invoke_value (expression state body, missing)) in
        let free = List.fold_left (fun free (local : local) -> Locals.remove local.id free) (uses body) parameters in
        let captures = Locals.bindings free |> List.map (fun (id, _) -> Locals.find id !locals) in
        (* A captured callable parameter keeps its parameter's
           representation; a callable held as a value, such as a
           let-bound returned closure, is captured as that value. *)
        List.iter (fun (local : local) ->
            if is_function local.ty && Locals.mem local.id callable_names &&
               not (shared_callback state local) && (repeated || Option.value ~default:0 (Locals.find_opt local.id free) > 1) then
              forced_repeated := Locals.add local.id true !forced_repeated) captures;
        borrowed (Closure {parameters = List.map (fun (local : local) -> local,
                   if List.memq local references then Shared (ty local.ty) else ty local.ty) parameters;
                 captures; repeatable = repeated; escaping = false; result; initializers = []; body})
    | Apply _ ->
        wrapped @@
        let head, arguments = Functional_ir.applications value in
        (match Functional_ir.global head, Functional_ir.local head with
         | Some constant, _ when (match Terms.find_opt constant constructors with
             | Some (_, List_constructor true, _, _) -> true
             | Some (_, (Named_constructor _ | Boolean_literal _ | Record_constructor _ | Tuple_constructor
                        | Option_constructor _ | List_constructor false | Array_constructor), _, _) | None -> false) ->
             let expected, result = function_type (type_of constant) in
             if List.length arguments <> 1 || List.length expected <> 2 ||
                List.exists is_function expected || List.exists mapped_boundary (result :: expected) then
               refuse Problem.FunctionalHigherOrder "Rust partial native-list constructors require first-order unmapped boundaries";
             let element = fresh_local state (Internal_error.head expected) in
             let tail = fresh_local state (Internal_error.nth expected 1) in
             let temporary_element = fresh_local state element.ty and temporary_tail = fresh_local state tail.ty in
             let body = List_cons (Local element, Local tail, temporary_element, temporary_tail) in
             let closure = Closure {parameters = [tail, ty tail.ty]; captures = [element];
               repeatable = repeated; escaping = false; result = None; initializers = []; body} in
             borrowed (Let (element, expression state (Internal_error.head arguments), closure))
         | Some constant, _ when Terms.mem constant constructors ->
             borrowed (constructor_closure (expression state value))
         | Some constant, _ when
             (match Terms.find_opt constant !callable_results with
              | Some (arity, result) -> is_function result && List.length arguments = arity
              | None -> false) ->
             (* A returned [impl Fn] is itself the callback. *)
             borrowed (match expression state value with
               | Shared_callable returned -> returned
               | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
               | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _
               | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _
               | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke _
               | Invoke_value _ | Box _ | Closure _ | Let _ | Match _ | Vector _) as stored -> Borrow (Dereference stored))
         (* Any other named head is a helper, no constructor. *)
         | Some constant, _ ->
             let expected, result = function_type (type_of constant) in
             let supplied = List.length arguments in
             (match Terms.find_opt constant !callable_results with
              | Some (arity, _) when arity <> List.length expected ->
                  refuse Problem.FunctionalHigherOrder "Rust partial callbacks cannot cross a callable-return boundary"
              | _ -> ());
             if supplied >= List.length expected || Option.is_some (Mapping.operation input.mappings constant) ||
                List.exists mapped_boundary (result :: expected) ||
                not (List.for_all2 (fun argument expected ->
                    match (argument : Functional_ir.expression).node with
                    | Local _ -> true
                    (* A named callback is lowered by the rules above:
                       a constructor as the closure building its value,
                       an unmapped helper as its function item. *)
                    | Global constant when is_function expected && Terms.mem constant constructors -> true
                    | Global constant when is_function expected ->
                        Option.is_none (Mapping.operation_entry input.mappings constant) &&
                        not (mapped_boundary (type_of constant)) &&
                        (match Terms.find_opt constant !callable_results with
                         | Some (arity, _) -> arity = List.length (fst (function_type (type_of constant)))
                         | None -> false)
                    (* A partial application or an abstraction supplied
                       as a callback is itself lowered as a callback. *)
                    | Apply _ -> true
                    | Lambda _ -> is_function expected
                    | Global _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _
                    | Present _ | Construct _ | Erased _ -> not (is_function expected)) arguments (List.filteri (fun index _ -> index < supplied) expected)) then
               refuse Problem.FunctionalHigherOrder "Rust partial callbacks require an unmapped helper and boundaries, and first-order values, named callbacks, partial applications or abstractions";
             let missing = List.filteri (fun index _ -> index >= supplied) expected in
             if List.exists is_function missing then
               refuse Problem.FunctionalHigherOrder "Rust partial callbacks need first-order remaining arguments";
             (* A first-order argument is evaluated once, before the
                closure, which captures its value. *)
             let evaluated = ref [] in
             let provided = List.mapi (fun index (argument : Functional_ir.expression) ->
                 if is_function (Internal_error.nth expected index) && not (shared_parameter constant index) then
                   callback_argument state constant index argument
                 else
                   (* A field the helper borrows is read in place each
                      time the closure runs. *)
                   let borrowed_field () = match Functional_ir.applications argument with
                     | head, [record] -> (match Functional_ir.global head with
                         | Some selector ->
                             Option.is_some (Functional_ir.local record) && Option.is_some (selector_index selector) &&
                             List.mem index (Option.value ~default:[] (Terms.find_opt constant !lent_parameters))
                         | None -> false)
                     | _ -> false in
                   if Option.is_some (Functional_ir.local argument) || borrowed_field () then expression state argument
                   else begin
                     let local = fresh_local state argument.ty in
                     evaluated := (local, expression state argument) :: !evaluated;
                     Local local
                   end) arguments in
             let parameters = List.map (fresh_local state) missing in
             let destination = match Terms.find_opt constant !values with Some destination -> destination
               | None -> refuse Problem.FunctionalDependency "native callback names an unplaced helper" in
             clone_variables := Names.union !clone_variables
               (Option.value ~default:Names.empty (Terms.find_opt constant !clone_requirements));
             static_variables := Names.union !static_variables
               (Option.value ~default:Names.empty (Terms.find_opt constant !static_requirements));
             let actual = List.map2 encode expected (provided @ List.map (fun local -> Local local) parameters) in
             let body = decode result (Call (qualified destination, lend constant actual)) in
             let free = List.fold_left (fun free (local : local) -> Locals.remove local.id free) (uses body) parameters in
             let captures = Locals.bindings free |> List.map (fun (id, _) -> Locals.find id !locals) in
             List.iter (fun (local : local) ->
                 if is_function local.ty && Locals.mem local.id callable_names &&
                    not (shared_callback state local) && (repeated || Option.value ~default:0 (Locals.find_opt local.id free) > 1) then
                   forced_repeated := Locals.add local.id true !forced_repeated) captures;
             let closure = Closure {parameters = List.map (fun (local : local) -> local, ty local.ty) parameters;
               captures; repeatable = repeated; escaping = false; result = None; initializers = []; body} in
             borrowed (List.fold_left (fun body (local, value) -> Let (local, value, body)) closure !evaluated)
         | None, Some binding ->
             let local = bind state binding in
             let expected, result = function_type local.ty in
             let supplied = List.length arguments in
             if not (is_function local.ty) || supplied >= List.length expected ||
                List.exists is_function expected || List.exists mapped_boundary (result :: expected) ||
                not (List.for_all (fun argument -> Option.is_some (Functional_ir.local argument)) arguments) then
               refuse Problem.FunctionalHigherOrder
                 "Rust partial callable parameters require first-order unmapped boundaries and already-evaluated locals";
             let missing = List.filteri (fun index _ -> index >= supplied) expected in
             let provided = List.map (expression state) arguments in
             let parameters = List.map (fresh_local state) missing in
             let body = Invoke (local, provided @ List.map (fun local -> Local local) parameters) in
             let free = List.fold_left (fun free (local : local) -> Locals.remove local.id free) (uses body) parameters in
             let captures = Locals.bindings free |> List.map (fun (id, _) -> Locals.find id !locals) in
             if Locals.mem local.id callable_names && not (shared_callback state local) && repeated then
               forced_repeated := Locals.add local.id true !forced_repeated;
             borrowed (Closure {parameters = List.map (fun (local : local) -> local, ty local.ty) parameters;
               captures; repeatable = repeated; escaping = false; result = None; initializers = []; body})
         | None, None -> refuse Problem.FunctionalHigherOrder "Rust partial callbacks require a selected named helper")
    | Match _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _ | Present _ | Construct _ ->
        refuse Problem.FunctionalHigherOrder "Rust captured callback expressions and partial applications need an additional callable representation" in
  expression
