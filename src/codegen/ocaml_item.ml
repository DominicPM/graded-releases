[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Ocaml_ir
open Ocaml_rewrite

module Locals = Map.Make (Int)

(* A literal within a 64-bit [int] is passed to the model's small literal,
   when it has one, rather than parsed from its digits. *)
let natural_literal model digits =
  match Natural_model.path model Small_literal, Natural_model.path model Literal with
  | Some path, _ when Natural_lowering.fits ~bound:"4611686018427387903" digits ->
      External_call (path, [Integer_literal digits])
  | _, Some path -> External_call (path, [Decimal_string digits])
  | _, None -> refuse Problem.MappingNaturalOperation "the OCaml natural model does not supply literals"

let lower program types views forms eliminations arrays unsigned_operations ~values ~order_free ~parameter_bindings
    ~deferred_constants =
  let context = Ocaml_program.context program in
  let control = control context and input = input context in
  let variables = Type_parameters.names ~control in
  let begin_item = begin_item context and complete = complete context in
  let carrier = carrier context and native_natural = native_natural context in
  let natural = Ocaml_types.natural types in
  let unsigned = Ocaml_views.unsigned views and unsigned_in = Ocaml_views.unsigned_in views in
  let expression_unsigned = Ocaml_views.expression_unsigned views and unsigned_refusal = Ocaml_views.refusal in
  let conversions = Mapping.representations input.mappings in
  let rec function_type source =
    Search_control.step control;
    match source with
    | Type_application (symbol, [argument; result], _) when symbol_equal symbol Syntax.function_symbol ->
        let arguments, result = function_type result in argument :: arguments, result
    | Type_application _ | Type_variable _ -> [], source in
  let codata = codata context in
  let native_codata = native_codata context and codata_boundary = codata_boundary context in
  let qualified = Ocaml_program.qualified program and codata_path = Ocaml_program.codata_path program in
  let constructors = Ocaml_constructors.table forms in
  let eliminated = Ocaml_eliminations.eliminated eliminations in
  let ownership = Ocaml_arrays.ownership arrays in
  let in_place = Ocaml_arrays.in_place arrays and array_representation = Ocaml_arrays.representation arrays in
  let owns = Ocaml_arrays.owns arrays and claims = Ocaml_arrays.claims arrays in
  let slot_path = Ocaml_arrays.slot arrays in
  let variable_scope () = Ocaml_types.variable_scope types and variable = Ocaml_types.variable types in
  let ty = Ocaml_types.ty types and native_constructor = Ocaml_types.native_constructor types in
  let boundary_type = Ocaml_types.boundary_type types and converts = Ocaml_types.converts types in
  let encode = Ocaml_types.encode types and decode = Ocaml_types.decode types in
  let value_names = values in
  let local_reserved = Terms.fold (fun _ (destination : Layout.destination) names ->
      Names.add destination.name names) value_names Names.empty in
  let unsigned_identities = ref Terms.empty and unsigned_functions = ref Terms.empty in
  let protected_terms = Mapping.protected_terms input.mappings in
  fun (definition : Functional_program.definition) ->
    let code = definition.code in
    begin_item code.source;
    variable_scope ();
    List.iter (fun name -> ignore (variable name)) (variables (type_of code.source));
    let destination = Terms.find code.source value_names in
    let requested = List.fold_left (fun found (id, name) -> Locals.add id name found) Locals.empty
        (Option.value ~default:[] (Terms.find_opt code.source parameter_bindings)) in
    let locals = ref Locals.empty
    and used = ref (Locals.fold (fun _ name found -> Names.add name found) requested
                      (Names.union (Names.of_list Ocaml_backend.stdlib_values) local_reserved)) in
    let fresh hint =
      (* A source binder such as [P] names an OCaml variable [p]. *)
      let hint = String.uncapitalize_ascii hint in
      let hint = if Ocaml_backend.policy.identifier hint && not (List.mem hint Ocaml_backend.reserved) then hint else "argument" in
      let rec find index = Search_control.step control;
        let name = Layout.numbered hint index in
        if Names.mem name !used then find (index + 1) else (used := Names.add name !used; name) in
      find 0 in
    let bind (binding : Functional_ir.binding) =
      match Locals.find_opt binding.id !locals with Some name -> name | None ->
        let name = match Locals.find_opt binding.id requested with Some name -> name | None -> fresh binding.name in
        locals := Locals.add binding.id name !locals; name in
    let parameters = List.map bind code.parameters in
    let leading, source_body = Functional_ir.lambdas code.body in
    let parameters = parameters @ List.map bind leading in
    let mentioned_unsigned = match unsigned_in (type_of code.source) with Some _ as found -> found
      | None -> expression_unsigned code.body in
    (* A word function exposes selected views only as whole arguments or
       as its whole result; its other arguments and result contain no
       view. Every value of a view type in its body is normalized: a
       parameter normalized on entry, a selected checked operation, a
       view's own decode, a saturated call of an earlier word function,
       or a match or local definition built from such values. A view's
       own encode reads a normalized value as a natural, and every other
       subexpression has a type containing no view. *)
    let unsigned_parameters = match mentioned_unsigned with Some mentioned ->
      let bindings = code.parameters @ leading and body = source_body in
      let arguments, result = function_type (type_of code.source) in
      let unsupported () = unsigned_refusal mentioned
          "Selected views are supported only as whole parameters and results; every viewed value must be a normalized parameter, a selected checked source operation, a view's own decode, or a saturated call of a generated word function, chosen by matches on other types; composite and callable boundaries require separate models" in
      let whole source = Option.is_some (unsigned source) || Option.is_none (unsigned_in source) in
      if List.length bindings <> List.length arguments || not (List.for_all whole (result :: arguments)) then unsupported ();
      if Option.is_some (Mapping.operation_entry input.mappings code.source) ||
         List.exists (term_equal code.source) protected_terms then unsupported ();
      if not (unsigned_body_admissible ~control ~viewed_type:(fun ty -> Option.is_some (unsigned ty))
                ~mentions_unsigned:(fun ty -> Option.is_some (unsigned_in ty))
                ~unsigned_function:(fun helper -> Terms.mem helper !unsigned_functions)
                ~protected:(fun helper -> List.exists (term_equal helper) protected_terms)
                ~arity:(fun helper -> List.length (fst (function_type (type_of helper))))
                ~formals:(List.filter_map (fun (binding : Functional_ir.binding) ->
                             if Option.is_some (unsigned binding.ty) then Some binding.id else None) bindings) body) then unsupported ();
      unsigned_functions := Terms.add code.source () !unsigned_functions;
      Some (List.filter_map (fun (binding : Functional_ir.binding) ->
          Option.map (fun (view : unsigned_binding) -> bind binding, view.storage) (unsigned binding.ty)) bindings)
    | None -> None in
    let check_natural_result = check_natural_result context in
    (* The natural model's literal roles only build the value they are
       given: its contract makes them exact and their allocation succeed. *)
    let literal_role path = match natural with
      | Some model -> List.exists (fun role -> Natural_model.path model role = Some path)
                        [Natural_model.Small_literal; Natural_model.Literal]
      | None -> false in
    (* Reading an already-bound value, building a closure or building a
       natural literal has no observable effects. A lambda body runs only
       when called. *)
    let rec inert = function
      | Global name -> not (Names.mem name deferred_constants)
      | Local _ | External_value _ | Decimal_string _ | Integer_literal _ | Lambda _ | Delay _ -> true
      | External_call (path, [(Integer_literal _ | Decimal_string _)]) when literal_role path -> true
      | Construct (_, fields) -> List.for_all inert fields
      | Apply _ as call ->
          let rec spine arguments = function
            | Apply (f, x) -> spine (x :: arguments) f
            | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_call _ | External_value _
            | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
            | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as head -> head, arguments in
          (match spine [] call with
           | Global name, arguments ->
               (match Native_names.find_opt name order_free with
                | Some arity -> List.length arguments <= arity && List.for_all inert arguments
                | None -> false)
           | (Local _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
           | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
           | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _), _ -> false)
      | External_call _ | Let_tuple _ | Project _ | Force _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _
      | Equal _ | Unsigned_input _ | Word _ | Match _ -> false in
    (* A computed operand is named for the value it computes: the operation
       that returns it, the field it reads or the constructor it builds. *)
    let operand_hint = function
      | External_call (path, _) | External_value path -> List.nth_opt (List.rev path) 0 |> Option.value ~default:"operand"
      | Project (_, field, _) | Force (_, field, _) -> field
      | Construct (Named_constructor name, _) -> name
      | Construct ((Boolean_literal _ | Record_constructor _ | Tuple_constructor | Option_constructor _ | List_constructor _), _)
      | Apply _ | Global _ | Local _ | Decimal_string _ | Integer_literal _ | Lambda _ | Let_tuple _
      | Delay _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> "operand" in
    (* Native multi-argument calls and constructor applications have
       unspecified operand order in OCaml. Sequence computed operands in
       source order; inert operands do not require a binding. *)
    let ordered_operands arguments call =
      let computed = List.length (List.filter (fun argument -> not (inert argument)) arguments) in
      if computed < 2 then call arguments else
        (* Once earlier computed operands are bound, the last one can be
           evaluated directly at the call: all other operands are inert. *)
        let arguments, captures, _ = List.fold_right (fun argument (arguments, captures, seen) ->
            match argument with
            | _ when inert argument -> argument :: arguments, None :: captures, seen
            | _ when not seen -> argument :: arguments, None :: captures, true
            | _ ->
                let name = fresh (operand_hint argument) in
                Local name :: arguments, Some (name, argument) :: captures, true)
          arguments ([], [], false) in
        List.fold_right (fun captured body -> match captured with
            | None -> body | Some (name, argument) -> Let_tuple ([name], argument, body))
          captures (call arguments) in
    (* A presented natural is zero when it equals the literal zero, and
       otherwise the successor of its predecessor, bound to [predecessor]
       when [if_successor] uses it. Only the branch taken is evaluated. *)
    let natural_test scrutinee if_zero (predecessor, if_successor) =
      let model = Internal_error.expected "natural" natural in
      let path role = match Natural_model.path model role with
        | Some path -> path
        | None -> refuse Problem.MappingNaturalOperation
            "testing an OCaml natural needs the model's literal, equality and predecessor" in
      let tested, bind_scrutinee = match local_of scrutinee with
        | Some name -> name, Fun.id
        | None -> let name = fresh "n" in name, (fun body -> Let_tuple ([name], scrutinee, body)) in
      let is_zero = External_call (path Natural_model.Equal, [Local tested; natural_literal model "0"]) in
      let if_successor = if Names.mem predecessor (local_uses if_successor) then
          Let_tuple ([predecessor], External_call (path Predecessor, [Local tested]), if_successor)
        else if_successor in
      bind_scrutinee (conditional is_zero if_zero if_successor) in
    (* The native match of [scrutinee], of source type [ty], with a
       branch for each constructor, whose [branch arity] binds its fields
       and gives its body, of source type [result]. A Boolean is matched
       by a conditional and a tuple by binding its fields. *)
    let native_match ty scrutinee result branches =
      let branches = List.map (fun (constructor, branch) ->
          let name, arity = match Terms.find_opt constructor constructors with Some found -> found
            | None -> refuse Problem.FunctionalConstructor "a native case matches a constructor with no selected native datatype" in
          let name = native_constructor name in
          (* A branch's names are in scope only within it: a sibling
             branch may bind the same names. *)
          let outer = !used in
          let fields, body = branch arity in
          (* The erased native tree does not retain parameter types:
             reconstructing a phantom-parameter value may change its
             type despite identical constructor fields. Require exact
             source types while they are still available here. *)
          let body = if type_equal ty result then
              reuse_matched_constructor ~control ~scrutinee ~form:name ~fields body
            else body in
          used := outer;
          name, fields, body) branches in
      (* A peephole over nested IR shapes, each guarded: an exhaustive
         pattern would enumerate the IR at every nested position. *)
      match[@warning "-4"] branches with
      | [(Boolean_literal false, [], no); (Boolean_literal true, [], yes)]
      | [(Boolean_literal true, [], yes); (Boolean_literal false, [], no)] -> conditional scrutinee yes no
      | [Tuple_constructor, [field], Local value] when field = value -> scrutinee
      | [Tuple_constructor, fields, body] -> Let_tuple (fields, scrutinee, body)
      | _ -> Match (scrutinee, branches) in
    let rec expression (value : Functional_ir.expression) =
      Search_control.step control;
      match value.node with
      | Operation (operation, [left; right]) when Functional_operation.kind operation = Unsigned_addition ->
          let storage = match unsigned left.ty with Some binding -> binding.storage
            | None -> refuse Problem.FunctionalOperation "selected source operation has no selected OCaml unsigned view" in
          ordered_operands [expression left; expression right]
            (fun operands -> Word (Ocaml_unsigned.addition unsigned_operations operation storage, operands))
      | Operation (operation, [operand]) when Functional_operation.kind operation = Unsigned_encode ->
          let storage = match unsigned operand.ty with Some binding -> binding.storage
            | None -> refuse Problem.FunctionalOperation "an encoded value has no selected OCaml unsigned view" in
          let model = match natural with Some model -> model
            | None -> refuse Problem.MappingNatural "encoding an unsigned view needs a selected OCaml natural model" in
          Ocaml_unsigned.encode_natural unsigned_operations model storage (expression operand)
      | Operation (operation, [operand]) when Functional_operation.kind operation = Unsigned_decode ->
          let storage = match unsigned value.ty with Some binding -> binding.storage
            | None -> refuse Problem.FunctionalOperation "a decoded value has no selected OCaml unsigned view" in
          Ocaml_unsigned.decode_natural unsigned_operations storage operand
      | Operation (operation, [left; right]) when Functional_operation.kind operation = Enumeration_equality ->
          ordered_operands [expression left; expression right] (function
            | [left; right] -> Equal (Structural, left, right) | _ -> Internal_error.violated "an enumeration equality has two operands")
      (* The second operand of a bound connective is evaluated only when
         the first does not decide, as OCaml's own [&&] and [||] do. *)
      | Operation (operation, [left; right]) when Functional_operation.kind operation = Boolean_connective Conjunction ->
          Conjoin (expression left, expression right)
      | Operation (operation, [left; right]) when Functional_operation.kind operation = Boolean_connective Disjunction ->
          Disjoin (expression left, expression right)
      (* The second operand of a bound alternative is evaluated only in
         the branch where the first is absent. *)
      | Operation (operation, [first; second]) when Functional_operation.kind operation = Option_alternative ->
          let present = fresh "present" in
          Match (expression first, [Option_constructor false, [], expression second;
                                    Option_constructor true, [present], Construct (Option_constructor true, [Local present])])
      (* A bound scan is OCaml's own, which tests the entries in order
         and stops at the first that decides it. *)
      | Operation (operation, [test; list]) when Functional_operation.kind operation = List_scan Exists ->
          ordered_operands [expression test; expression list] (fun operands ->
              External_call (["Stdlib"; "List"; "exists"], operands))
      | Operation (operation, [test; list]) when Functional_operation.kind operation = List_scan For_all ->
          ordered_operands [expression test; expression list] (fun operands ->
              External_call (["Stdlib"; "List"; "for_all"], operands))
      | Operation (operation, operands) when Functional_operation.kind operation = Quotient_operation ->
          let selected = match Mapping.operation input.mappings (Functional_operation.source operation) with
            | Some selected -> selected
            | None -> refuse Problem.QuotientOperationMapping "selected quotient operation lost its external contract" in
          let quotient = Internal_error.expected "Functional_operation.quotient" (Functional_operation.quotient operation) in
          let remaining = List.filteri (fun index _ -> index >= List.length operands)
              (Source_quotient_operation.argument_types quotient) in
          let operands = List.map (fun (operand : Functional_ir.expression) -> encode operand.ty (expression operand)) operands in
          (* A constant, such as a runtime's zero, is a value, not a call. *)
          (match selected.kind, operands, remaining with
           | Mapping.Constant, [], [] -> decode value.ty (External_value selected.target)
           | (Constant | Function), _, [] ->
               ordered_operands operands (fun operands -> decode value.ty (External_call (selected.target, operands)))
           | (Constant | Function), _, _ ->
               (* A partial call is the closure of its remaining operands;
                  the supplied ones are evaluated once, before it. *)
               let supplied = List.map (fun operand -> if inert operand then None, operand else
                   let name = fresh (operand_hint operand) in Some (name, operand), Local name) operands in
               let parameters = List.map (fun _ -> fresh "operand") remaining in
               let call = decode (Source_quotient_operation.result_type quotient) (External_call (selected.target,
                   List.map snd supplied @ List.map2 (fun ty name -> encode ty (Local name)) remaining parameters)) in
               List.fold_right (fun (captured, _) body -> match captured with
                   | None -> body | Some (name, operand) -> Let_tuple ([name], operand, body))
                 supplied (List.fold_right (fun name body -> Lambda (name, body)) parameters call))
      (* A native array operation calls the support module's own, its
         indices converted through the natural model: an index too large
         for an [int] reads nothing and updates nothing, as beyond the
         end, and making that many entries fails. *)
      | Operation (operation, operands) when Option.is_some (Functional_operation.array operation) ->
          let operation = Internal_error.expected "Functional_operation.array" (Functional_operation.array operation) in
          let arity = Array_operation.arity operation in
          if List.length operands > arity then
            refuse Problem.FunctionalOperationArity "a native array operation is applied to more than its operands";
          (* A partial call is the closure of its remaining operands: the
             supplied ones are evaluated once, before it, and every call
             of it acts on them afresh, so it neither claims nor owns an
             array, and a linear array is copied before it is updated. *)
          let partial = List.length operands < arity in
          let claims value = not partial && claims value and owns value = not partial && owns value in
          let updated array =
            if partial && array_representation = Ocaml_array.Linear then
              External_call (Ocaml_array.path array_representation "copy", [array])
            else array in
          let conversion role = match Option.bind natural (fun model -> Natural_model.path model role) with
            | Some path -> path
            | None -> refuse Problem.MappingNaturalOperation
                ("OCaml array operations need the natural model's " ^ Natural_model.role_name role ^ " role") in
          let index position = External_call (conversion Natural_model.Index, [position]) in
          let call name arguments = External_call (Ocaml_array.path array_representation name, arguments) in
          let update = if claims value then "owned_set" else "set" in
          (* The slot of a natural an index denotes is that index. *)
          let of_index = Option.bind natural (fun model -> Natural_model.path model Natural_model.Of_index) in
          let slotted position = Option.map (fun slot -> match position with
            | External_call (path, [index]) when Some path = of_index -> index, Fun.id
            | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
            | External_value _ | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _
            | Conditional _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) ->
                position, (fun position -> External_call (slot, [position]))) slot_path in
          let lowered operands =
              match Array_operation.kind operation, operands with
              | Native_array_package.Index, [array; position] when Option.is_some slot_path ->
                  let position, slot = Internal_error.expected "slotted" (slotted position) in
                  let read array = call "get" [array; slot position] in
                  if inert array then read array else
                    let name = fresh "array" in Let_tuple ([name], array, read (Local name))
              | Update, [array; position; entry] when Option.is_some slot_path ->
                  let position, slot = Internal_error.expected "slotted" (slotted position) in
                  let bound hint value body = if inert value then body value else
                      let name = fresh hint in Let_tuple ([name], value, body (Local name)) in
                  bound "array" (updated array) (fun array -> bound "position" position (fun position -> bound "entry" entry (fun entry ->
                      call update [array; slot position; entry])))
              | Native_array_package.Index, [array; position] ->
                  let read array =
                    let slot = fresh "index" in
                    Match (index position, [Option_constructor true, [slot], call "get" [array; Local slot];
                                            Option_constructor false, [], Construct (Option_constructor false, [])]) in
                  (* Even an unrepresentable index must evaluate the
                     supplied array before it is tested. *)
                  if inert array then read array else
                    let name = fresh "array" in Let_tuple ([name], array, read (Local name))
              | Length, [array] -> External_call (conversion Natural_model.Of_index, [call "length" [array]])
              | Update, [array; position; entry] ->
                  (* Every operand is evaluated before the index is
                     tested, and the array is named once, for both
                     outcomes. *)
                  let bound hint value body = if inert value then body value else
                      let name = fresh hint in Let_tuple ([name], value, body (Local name)) in
                  bound "array" (updated array) (fun array -> bound "position" position (fun position -> bound "entry" entry (fun entry ->
                      let slot = fresh "index" in
                      Match (index position, [Option_constructor true, [slot], call update [array; Local slot; entry];
                                              Option_constructor false, [], array]))))
              | Push, [array; entry] -> call (if claims value then "owned_push" else "push") [updated array; entry]
              | Make, [size; entry] ->
                  call (if owns value then "owned_make" else "make") [External_call (["Stdlib"; "Option"; "get"], [index size]); entry]
              | Fold, [combine; initial; array] -> call "fold" [combine; initial; array]
              | (Native_array_package.Index | Length | Update | Push | Make | Fold), _ ->
                  refuse Problem.FunctionalOperationArity "a native array operation has another number of operands" in
          if not partial then ordered_operands (List.map expression operands) lowered
          else
            let supplied = List.map (fun operand -> let operand = expression operand in
                if inert operand then None, operand else
                  let name = fresh (operand_hint operand) in Some (name, operand), Local name) operands in
            let parameters = List.init (arity - List.length operands) (fun _ -> fresh "operand") in
            let call = lowered (List.map snd supplied @ List.map (fun name -> Local name) parameters) in
            List.fold_right (fun (captured, _) body -> match captured with
                | None -> body | Some (name, operand) -> Let_tuple ([name], operand, body))
              supplied (List.fold_right (fun name body -> Lambda (name, body)) parameters call)
      | Operation (operation, operands) ->
          let constructor arity arguments =
            match Terms.find_opt (Functional_operation.source operation) constructors with
            | Some (form, actual) when actual = arity -> Construct (native_constructor form, arguments)
            | _ -> refuse Problem.FunctionalOperation
                "natural constructors require an unselected Peano datatype representation" in
          let unsupported () = refuse Problem.FunctionalOperation
              "this OCaml backend lowers selected unsigned additions and unmapped natural constructors" in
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
               let path = match Natural_model.path model role with Some path -> path
                 | None -> refuse Problem.MappingNaturalOperation
                     ("the OCaml natural model does not supply the operation " ^ Natural_model.role_name role) in
               let arguments = List.map expression operands in
               (match literal, arguments with
                | Some digits, _ -> natural_literal model digits
                | None, [] when arity > 0 -> External_value path
                | None, _ -> ordered_operands arguments (fun arguments -> External_call (path, arguments)))
           | Natural kind, None ->
               (match kind, operands with
                | Natural_operation.Literal "0", [] -> constructor 0 []
                | Successor, [operand] -> constructor 1 [expression operand]
                (* The bare successor is the function building its successor. *)
                | Successor, [] -> let name = fresh "natural" in Lambda (name, constructor 1 [Local name])
                | (Add | Subtract | Multiply | Equal | Compare | Divide_remainder | Successor | Predecessor | Literal _), _ ->
                    unsupported ())
           | (Unsigned_addition | Unsigned_encode | Unsigned_decode | Quotient_operation | Enumeration_equality | Array _
             | Boolean_connective _ | List_scan _ | Option_alternative), _ -> unsupported ())
      | Represent (_, element) -> expression element
      | Restrict restriction -> expression restriction.value
      | Measure measurement -> expression measurement.dictionary
      | Present presentation -> expression presentation.computed
      | Let definition ->
          let bound = expression definition.bound in
          let name = bind definition.binding in
          Let_tuple ([name], bound, expression definition.within)
      | Construct fields ->
          let binding, arguments = match native_codata value.ty with Some found -> found
            | None -> refuse Problem.FunctionalCodata "a codata value under an external observation contract is not constructed natively" in
          let layer = Named (qualified binding.layer, List.map ty arguments) in
          let field (field : Functional_ir.codata_field) =
            let names = List.map bind field.arguments in
            List.fold_right (fun name body -> Lambda (name, body)) names (expression field.result) in
          Delay (Construct (Record_constructor (binding.fields, layer), List.map field fields))
      | Observe call when Option.is_some (native_codata call.observed.ty) ->
          let binding, arguments = Internal_error.expected "native_codata" (native_codata call.observed.ty) in
          let layer = Named (qualified binding.layer, List.map ty arguments) in
          let observed = Force (expression call.observed, Internal_error.nth binding.fields call.observation.position, layer) in
          List.fold_left (fun observed index -> Apply (observed, expression index)) observed call.indices
      | Observe call ->
          let view = match codata call.observed.ty with Some view -> view
            | None -> refuse Problem.FunctionalCodata "codata observations require a selected external observation contract" in
          if not (List.for_all codata_boundary (call.observation.result :: call.observation.indices)) then
            refuse Problem.FunctionalCodata "codata observer boundaries require ground first-order native types without external conversions";
          let target = match Codata_external.observer view call.observation.constant with Some target -> target
            | None -> refuse Problem.FunctionalCodata "the selected codata contract does not cover the observation" in
          let arguments = List.map expression (call.observed :: call.indices) in
          if List.length arguments <= 1 then External_call (codata_path view target, arguments) else
            let captures = List.map (fun value -> fresh "observation", value) arguments in
            let call = External_call (codata_path view target, List.map (fun (name, _) -> Local name) captures) in
            List.fold_right (fun (name, value) body -> Let_tuple ([name], value, body)) captures call
      | Local binding -> Local (bind binding)
      (* A proposition is never evaluated: its presentation is [()], and
         a predicate's is the function that ignores its arguments. *)
      | Erased _ -> List.fold_left (fun body _ -> Lambda ("_", body))
          (Construct (Tuple_constructor, [])) (fst (function_type (Functional_ir.present_carriers carrier value.ty)))
      | Lambda (binding, body) -> let name = bind binding in Lambda (name, expression body)
      (* A presented natural is zero when it equals the literal zero, and
         otherwise the successor of its predecessor. *)
      | Match matching when native_natural matching.scrutinee.ty ->
          let zero, successor = match Natural_lowering.branches matching with
            | Some branches -> branches
            | None -> refuse Problem.FunctionalConstructor "a natural match needs its zero and successor branches" in
          let scrutinee = expression matching.scrutinee in
          let if_zero = expression zero.body in
          (match successor.fields with
           | [field] ->
               let predecessor = bind field in
               natural_test scrutinee if_zero (predecessor, expression successor.body)
           | _ -> refuse Problem.FunctionalConstructor "a natural successor branch binds one predecessor")
      (* A native array is matched by converting it to the list it wraps. *)
      | Match ({scrutinee; branches = [branch]; _} : Functional_ir.matching) when (match Terms.find_opt branch.constructor constructors with
          | Some (Array_template, _) -> true
          | Some ((Named_template _ | Boolean_template _ | Record_template _ | Tuple_template | Option_template _
                  | List_template _), _) | None -> false) ->
          let scrutinee = expression scrutinee in
          (match branch.fields with
           | [list] ->
               let list = bind list in
               let entries = External_call (Ocaml_array.path array_representation "to_list", [scrutinee]) in
               let body = expression branch.body in
               (match local_of body with
                | Some value when value = list -> entries
                | Some _ | None -> Let_tuple ([list], entries, body))
           | _ -> refuse Problem.FunctionalConstructor "a native array branch binds the one list it wraps")
      | Match matching ->
          let scrutinee = expression matching.scrutinee in
          (* A record's one branch giving one of its fields reads it. *)
          let projected = match matching.branches with
            | [source] ->
                (match Terms.find_opt source.constructor constructors, Functional_ir.local source.body with
                 | Some ((Record_template _ as template), _), Some selected ->
                     (match native_constructor template with
                      | Record_constructor (names, annotation) ->
                          Option.map (fun index -> Project (scrutinee, Internal_error.nth names index, annotation))
                            (List.find_index (fun (field : Functional_ir.binding) -> field.id = selected.id) source.fields)
                      | Named_constructor _ | Boolean_literal _ | Tuple_constructor | Option_constructor _
                      | List_constructor _ -> None)
                 | Some ((Named_template _ | Boolean_template _ | Tuple_template | Option_template _ | List_template _
                         | Array_template), _), Some _
                 | Some _, None | None, _ -> None)
            | _ -> None in
          (match projected with
           | Some projection -> projection
           | None ->
               native_match matching.scrutinee.ty scrutinee value.ty (List.map (fun (branch : Functional_ir.branch) ->
                   branch.constructor, (fun arity ->
                     if arity <> List.length branch.fields then
                       refuse Problem.FunctionalConstructor "native case field count differs from its constructor";
                     let fields = List.map bind branch.fields in
                     fields, expression branch.body)) matching.branches))
      | Apply _ | Global _ ->
          let head, arguments = Functional_ir.applications value in
          match eliminated head arguments with
          | Some (handlers, scrutinee, constructors) ->
              (* A saturated case analysis by a datatype's eliminator is
                 a match of its scrutinee: no handler is evaluated unless
                 its branch is taken, however much computing it would
                 take. A handler's fields are the abstractions it opens
                 with, or fresh names it is applied to. *)
              let opened hint count handler =
                let bindings, body = Functional_ir.lambdas ~limit:count handler in
                let fields = List.map bind bindings in
                let rest = List.init (count - List.length fields) (fun _ -> fresh hint) in
                fields @ rest, List.fold_left (fun f field -> Apply (f, Local field)) (expression body) rest in
              let tested = expression scrutinee in
              (match constructors, handlers with
               | None, [if_zero; if_successor] ->
                   let if_zero = expression if_zero in
                   (match opened "predecessor" 1 if_successor with
                    | [predecessor], if_successor -> natural_test tested if_zero (predecessor, if_successor)
                    | _ -> refuse Problem.FunctionalConstructor "a natural successor handler takes one predecessor")
               | None, _ -> refuse Problem.FunctionalConstructor "a natural case takes its zero value and successor handler"
               | Some constructors, _ ->
                   native_match scrutinee.ty tested value.ty (List.map2 (fun (constructor : Functional_ir.constructor) handler ->
                       constructor.constant, (fun arity -> opened "field" arity handler)) constructors handlers))
          | None ->
          let arguments = List.map expression arguments in
          (* An application evaluates a computed head, then its computed
             operands in source order, and only then calls the head
             with all of them, as the ownership analysis assumes: even
             a callee taking fewer parameters runs its first layer
             after every later operand, so an operand reading an array
             that layer updates in place reads it as passed. OCaml
             applies a head to all its operands at once, so a call
             needs no binding beyond those sequencing its operands. *)
          let application head arguments =
            let call head arguments = List.fold_left (fun f x -> Apply (f, x)) head arguments in
            let named = match head with
              | Local _ | Global _ -> true
              | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _ | Lambda _
              | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
              | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> false in
            if named then ordered_operands arguments (call head)
            else if List.for_all inert arguments then call head arguments
            else let name = fresh "function" in
              Let_tuple ([name], head, ordered_operands arguments (call (Local name))) in
          match Functional_ir.global head with
          | Some constant when (match Terms.find_opt constant constructors with
              | Some (Array_template, _) -> true
              | Some ((Named_template _ | Boolean_template _ | Record_template _ | Tuple_template | Option_template _
                      | List_template _), _) | None -> false) ->
              (match arguments with
               | [] -> External_value (Ocaml_array.path array_representation "of_list")
               | [list] -> External_call (Ocaml_array.path array_representation
                                            (if owns value then "owned_of_list" else "of_list"), [list])
               | _ -> refuse Problem.FunctionalConstructor "native array constructor is overapplied")
          | Some constant when Terms.mem constant constructors ->
              let name, arity = Terms.find constant constructors in
              let name = native_constructor name in
              if List.length arguments > arity then refuse Problem.FunctionalConstructor "native constructor is overapplied";
              let extra = List.init (arity - List.length arguments) (fun _ -> fresh "field") in
              let construct arguments =
                let body = Construct (name, arguments @ List.map (fun name -> Local name) extra) in
                List.fold_right (fun name body -> Lambda (name, body)) extra body in
              if extra = [] then ordered_operands arguments construct else
                (* Supplied fields are evaluated once, in source order,
                   before the partial constructor becomes a callable. *)
                let arguments, captures = List.split (List.map (fun value ->
                    if inert value then value, None else
                      let name = fresh "captured" in Local name, Some (name, value)) arguments) in
                List.fold_right (fun captured body -> match captured with
                    | None -> body | Some (name, value) -> Let_tuple ([name], value, body))
                  captures (construct arguments)
          | Some constant when conversions <> [] ->
              let argument_types, result_type = function_type (type_of constant) in
              if List.length arguments > List.length argument_types then
                refuse Problem.MappingCallable "represented Boolean helper is overapplied";
              let destination = match Terms.find_opt constant value_names with Some destination -> destination
                | None -> refuse Problem.FunctionalDependency "native expression names an unplaced helper" in
              let supplied = List.length arguments in
              let given_types = List.filteri (fun index _ -> index < supplied) argument_types
              and later_types = List.filteri (fun index _ -> index >= supplied) argument_types in
              let call = application (Global (qualified destination)) (List.map2 encode given_types arguments) in
              if later_types = [] then decode result_type call
              else if not (List.exists converts (result_type :: later_types)) then call
              else
                (* The helper is applied to the supplied arguments once,
                   so that one whose equations take only those computes
                   its callable result once, and the callable converts
                   its own arguments and result at each application. *)
                let names = List.map (fun _ -> fresh "argument") later_types in
                let partial = fresh "partial" in
                let later = List.map2 (fun source name -> encode source (Local name)) later_types names in
                Let_tuple ([partial], call, List.fold_right (fun name body -> Lambda (name, body)) names
                  (decode result_type (application (Local partial) later)))
          | Some constant when Option.is_some unsigned_parameters && Terms.mem constant !unsigned_identities ->
              (match arguments with [argument] -> argument
               | _ -> refuse Problem.MappingUnsignedScope "a checked unary identity helper was not saturated")
          | Some constant ->
              (match Terms.find_opt constant value_names with
               | Some destination -> application (Global (qualified destination)) arguments
               | None -> refuse Problem.FunctionalDependency "native expression names an unplaced helper")
          | None -> application (expression head) arguments in
    let operation = Mapping.operation input.mappings code.source in
    let body = match operation with
      | None -> expression source_body
      | Some operation ->
          if operation.arity <> List.length parameters then raise (Refused [Problem.make ?primary:operation.contract.source
              Problem.MappingCallable (operation.contract.label ^
                ": mapped OCaml functions must expose every first-order parameter; returning a callable needs a separate boundary representation")]);
          (match operation.kind with Mapping.Constant -> External_value operation.target
           | Function -> External_call (operation.target, List.map (fun name -> Local name) parameters)) in
    let rec leading names = function
      | Lambda (name, body) -> leading (name :: names) body
      | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _
      | External_value _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _
      | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as body -> List.rev names, body in
    let extra, body = leading [] body in
    let parameters = parameters @ extra in
    let parameters, body = if conversions = [] || Option.is_some operation then parameters, body else
      let argument_types, result_type = function_type (type_of code.source) in
      let missing = List.length argument_types - List.length parameters in
      if missing < 0 then refuse Problem.MappingCallable "native conversion boundary exposes too many arguments";
      let extra = List.init missing (fun _ -> fresh "argument") in
      let decoded types names body = List.fold_right2 (fun source name body -> match Mapping.representation input.mappings source with
          | None -> body | Some _ -> Let_tuple ([name], decode source (Local name), body)) types names body in
      let given = List.length parameters in
      let outer = List.filteri (fun index _ -> index < given) argument_types
      and inner = List.filteri (fun index _ -> index >= given) argument_types in
      (* A callable result is computed once from the equations' own
         parameters, and its arguments and result are converted at each
         application, as a call converts them. *)
      let body =
        if extra = [] then encode result_type body
        else if not (List.exists converts (result_type :: inner)) then body
        else
          let result = fresh "result" in
          let applied = List.fold_left (fun f name -> Apply (f, Local name)) (Local result) extra |> encode result_type in
          Let_tuple ([result], body, List.fold_right (fun name body -> Lambda (name, body)) extra (decoded inner extra applied)) in
      parameters, decoded outer parameters body in
    (* Only unary identities may be eliminated at call sites. A projection
       with other supplied arguments must not discard their evaluation. *)
    (match unsigned_parameters, parameters, local_of body with
     | Some [name, _], [_], Some selected when name = selected ->
         unsigned_identities := Terms.add code.source () !unsigned_identities
     | _ -> ());
    let body = match unsigned_parameters with
      | Some parameters ->
          let used = local_uses body in
          List.fold_right (fun (name, storage) body ->
              if not (Names.mem name used) || Ocaml_word.narrowing storage = Exact then body else
              let raw = if String.starts_with ~prefix:"__graded_word_" name then fresh "unsigned_input" else name in
              let value = match Ocaml_word.input storage ~name:raw with
                | Ok value -> value | Error problems -> raise (Refused problems) in
              let normalized = Let_tuple ([name], Unsigned_input (raw, value), body) in
              if raw = name then normalized else Let_tuple ([raw], Local name, normalized)) parameters body
      | None -> body in
    (* Updating in place, a root's entry copies each array it consumes
       from its caller, who keeps it. *)
    let body = match ownership with
      | Some analysis when in_place ->
          List.fold_right (fun index body -> match List.nth_opt parameters index with
              | Some name -> Let_tuple ([name], External_call (Ocaml_array.path array_representation "copy", [Local name]), body)
              | None -> refuse Problem.FunctionalRepresentation "a root's entry copies a parameter it does not take")
            (Functional_ownership.entries analysis code.source) body
      | _ -> body in
    let result = {name = destination.name; parameters; signature = boundary_type (type_of code.source);
     body; recursive = (Option.is_some definition.recursion || Option.is_some definition.corecursion) && Option.is_none operation; destination;
     documentation = Functional_native.definition_documentation
         (List.map (fun (binding : Functional_native.datatype_binding) -> binding.documentation) input.datatypes) definition} in
    complete code.source; result
