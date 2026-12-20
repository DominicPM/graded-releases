[@@@warning "+4"]

type datatype_field = {name : string; visibility : Layout.visibility; projection : Source_normalisation.receipt option}
type datatype_representation = Variant | Record of datatype_field list | Tuple
  | Native_boolean of {false_constructor : Graded.Kernel.term; true_constructor : Graded.Kernel.term}
  | Native_option of {none_constructor : Graded.Kernel.term; some_constructor : Graded.Kernel.term}
  | Native_list of {nil_constructor : Graded.Kernel.term; cons_constructor : Graded.Kernel.term}
  | Native_array of {constructor : Graded.Kernel.term}
type codata_binding = {
  source : Graded.Kernel.simple_type;
  destination : Layout.destination;
  layer : Layout.destination;
  fields : string list;
  cell : Layout.destination option;
  documentation : Doc_ir.t option;
}
type datatype_binding = {
  source : Graded.Kernel.simple_type;
  scheme : Graded.Kernel.simple_type option;
  destination : Layout.destination;
  representation : datatype_representation option;
  layout_source : Graded.Source.range option;
  constructors : (Graded.Kernel.term * string) list;
  constructor_documentation : (Graded.Kernel.term * Doc_ir.t) list;
  documentation : Doc_ir.t option;
}
type parameter_binding = {constant : Graded.Kernel.term; names : string list; source : Graded.Source.range option}
type input = {source : Functional_program.t; values : Layout.binding list; datatypes : datatype_binding list;
              codata : codata_binding list; parameters : parameter_binding list; mappings : Mapping.t}
module Terms = Map.Make (struct type t = Graded.Kernel.term let compare = Graded.Kernel.term_compare end)
module Names = Set.Make (String)
(* Documentation a member inherits from the same source block as its
   datatype, which renders on the datatype once. *)
let repeats (parent : Doc_ir.t option) (document : Doc_ir.t) = match parent with
  | None -> false
  | Some parent -> Graded.Source.compare_range parent.source document.source = 0
      && String.equal parent.original document.original && parent.blocks = document.blocks
let inherited binding document = repeats binding.documentation document
let definition_documentation parents (definition : Functional_program.definition) =
  Option.bind definition.symbol.documentation (fun document ->
      let document = Doc_ir.of_documentation document in
      if List.exists (fun parent -> repeats parent document) parents then None else Some document)
let field_documentation ?control input binding field =
  let open Graded in
  let control = Search_control.resolve control in
  Option.bind field.projection (fun receipt ->
      let constant = (Source_normalisation.entry receipt).constant in
      List.find_map (fun context ->
          Search_control.step control;
          if Source_selection.declares context constant then
            Theory.documentation context {Documentation.kind = Constant;
              name = Ident.of_string (fst (Syntax.destruct_constant constant))}
          else None) (input.source.theory :: input.source.contexts)
      |> Option.map Doc_ir.of_documentation
      |> Option.fold ~none:None ~some:(fun document -> if inherited binding document then None else Some document))
let operations_valid ?control input =
  let open Graded in
  let open Kernel in
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  if not (Mapping.same_entries ~control input.source.mappings input.mappings) then
    let selected = match Mapping.entries input.mappings with [] -> Mapping.entries input.source.mappings | entries -> entries in
    let primary = List.find_map (fun entry ->
        Search_control.step control;
        let origins = Mapping_entry.origins entry in
        match origins.selection, origins.declaration with
        | Some source, _ | None, Some source -> Some source
        | None, None -> Option.bind (Mapping.external_contract entry) (fun contract -> contract.source)) selected in
    Error [Problem.make ?primary Problem.MappingSelection
        "native mappings differ from the immutable selection used to check the source program"]
  else
  let operations = Mapping.operations input.mappings in
  if List.is_empty operations then Ok () else
  let definitions = List.fold_left (fun found (definition : Functional_program.definition) ->
      Search_control.step control;
      Terms.add definition.code.source () found) Terms.empty input.source.order in
  let used_quotients = ref Terms.empty in
  let rec collect = function
    | [] -> ()
    | (expression : Functional_ir.expression) :: pending ->
        Search_control.step control;
        (* Only a quotient operation is reported. *)
        (match[@warning "-4"] expression.node with
         | Operation (operation, _) when Option.is_some (Functional_operation.quotient operation) ->
             used_quotients := Terms.add (Functional_operation.source operation) () !used_quotients
         | _ -> ());
        collect (Functional_ir.children expression @ pending) in
  collect (List.map (fun (definition : Functional_program.definition) -> definition.code.body) input.source.order);
  let rec first_order ty =
    Search_control.step control;
    match ty with
    | Type_variable _ -> true
    | Type_application (symbol, arguments, _) -> not (symbol_equal symbol Syntax.function_symbol)
        && List.for_all first_order arguments in
  let rec signature ty =
    Search_control.step control;
    (* Only a function type has arguments to check. *)
    match[@warning "-4"] ty with
    | Type_application (symbol, [argument; result], _) when symbol_equal symbol Syntax.function_symbol ->
        first_order argument && signature result
    | _ -> first_order ty in
  let errors = List.filter_map (fun (operation : Mapping.operation) ->
      Search_control.step control;
      let name = Mapping.operation_name operation in
      let error code message = Some (Problem.make ?primary:operation.contract.source code
          ("operation mapping for " ^ name ^ " (" ^ operation.contract.label ^ "): " ^ message)) in
      if not (Terms.mem operation.source definitions || Terms.mem operation.source !used_quotients) then
        (* Only two constants, or calls of them, can be the same one. *)
        let other_instance = Terms.exists (fun constant _ ->
            match[@warning "-4"] fst (Syntax.strip_applications constant), fst (Syntax.strip_applications operation.source) with
            | Constant (actual, _), Constant (mapped, _) -> symbol_equal actual mapped
            | _ -> false) definitions in
        error (if other_instance then Problem.MappingInstance else Problem.MappingUnused)
          (if other_instance then "operation mapping does not match a recovered type instance of " ^ name ^
             "; select the actual typed constant rather than a different schematic or ground instance"
           else "operation mapping does not name a recovered functional definition: " ^ name)
      else if not (signature (type_of operation.source)) then
        error Problem.MappingCallable "external functional operations require first-order argument and result types; callable boundaries need a separate representation contract"
      else None) operations in
  if List.is_empty errors then Ok () else Error errors
let parameter_bindings ?control ?(separate_type_namespace = false) ~(policy : Layout.policy) input =
  let control = Graded.Search_control.resolve control in
  let definitions = List.fold_left (fun found (definition : Functional_program.definition) ->
      Terms.add definition.code.source definition.code found) Terms.empty input.source.order in
  let occupied = List.fold_left (fun found (binding : Layout.binding) -> Names.add binding.destination.name found)
      Names.empty input.values in
  let occupied = if separate_type_namespace then occupied else
      List.fold_left (fun found (binding : datatype_binding) -> Names.add binding.destination.name found)
        occupied input.datatypes in
  let seen = ref Terms.empty and errors = ref [] in
  let bindings = List.filter_map (fun (binding : parameter_binding) ->
      Graded.Search_control.step control;
      let fail message = errors := Problem.make ?primary:binding.source Problem.LayoutParameters message :: !errors; None in
      if Terms.mem binding.constant !seen then fail "parameter names repeat a functional declaration"
      else begin
        seen := Terms.add binding.constant () !seen;
        match Terms.find_opt binding.constant definitions with
        | None -> fail "parameter names do not name a recovered functional declaration"
        | Some code ->
            (* Only a lambda binds a parameter. *)
            let[@warning "-4"] rec leading found (body : Functional_ir.expression) = match body.node with
              | Lambda (parameter, body) -> leading (parameter :: found) body
              | _ -> List.rev found in
            let parameters = code.parameters @ leading [] code.body in
            if List.length binding.names <> List.length parameters then
              fail "explicit parameter names must match the recovered parameters and leading source lambdas"
            else if List.length binding.names <> List.length (List.sort_uniq String.compare binding.names) then
              fail "explicit parameter names must be distinct"
            else if List.exists (fun name -> not (policy.identifier name) || List.mem name policy.reserved) binding.names then
              fail "explicit parameter names must be valid non-reserved target identifiers"
            else if List.exists (fun name -> Names.mem name occupied) binding.names then
              fail "explicit parameter names must not shadow placed global items"
            else Some (binding.constant, List.map2 (fun (parameter : Functional_ir.binding) name -> parameter.id, name) parameters binding.names)
      end) input.parameters in
  if List.is_empty !errors then Ok bindings else Error (List.rev !errors)
type state = Lowering | Lowered | Failed | Blocked | Serialized
type cause = Generation_failure
(** A reference to the complete diagnostics of the enclosing generation. *)
type event = {constant : Graded.Kernel.term; state : state; problems : Problem.t list; cause : cause option}
let event_json event =
  let module J = Graded_wire.Json in
  let state = match event.state with Lowering -> "lowering" | Lowered -> "lowered" | Failed -> "failed"
    | Blocked -> "blocked" | Serialized -> "serialized" in
  J.Object ["kind", J.String "native-functional"; "symbol", Symbol_reference.json event.constant;
    "state", J.String state; "problems", J.Array (List.map Problem.json event.problems);
    "blockedBy", Option.fold ~none:J.Null ~some:(function Generation_failure ->
      J.Object ["scope", J.String "generation"; "field", J.String "problems"]) event.cause]
let documentation_valid binding =
  let seen = ref [] and errors = ref [] in
  List.iter (fun (constant, _) ->
      if List.exists (Graded.Kernel.term_equal constant) !seen ||
         not (List.exists (fun (actual, _) -> Graded.Kernel.term_equal constant actual) binding.constructors) then
        errors := Problem.make Problem.DocumentationConstructor
          "constructor documentation repeats a symbol or names an unplaced constructor" :: !errors;
      seen := constant :: !seen) binding.constructor_documentation;
  if List.is_empty !errors then Ok () else Error (List.rev !errors)
let constructor_documents binding =
  List.filter (fun (_, document) -> not (inherited binding document)) binding.constructor_documentation
