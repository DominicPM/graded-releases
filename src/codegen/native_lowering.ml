[@@@warning "+4"]

open Graded
open Kernel

exception Refused of Problem.t list

let refuse code message = raise (Refused [Problem.make code message])

let required = function
  | Ok value -> value
  | Error problems -> raise (Refused problems)

module Terms = Set.Make (struct type t = term let compare = term_compare end)

type t = {
  control : Search_control.t;
  input : Functional_native.input;
  report : Functional_native.event -> unit;
  mutable active : term option;
  mapping_context : Mapping_entry.context;
  natural_view : Mapping_natural.view option;
  natural : Natural_model.t option;
  carrier : simple_type -> simple_type option;
  layout : Datatype_layout.t Lazy.t;
  mutable refusals : Problem.t list;
  mutable unavailable : Terms.t;
  shared : (term * term) list Lazy.t;
}

let control context = context.control
let input context = context.input
let mapping_context context = context.mapping_context
let natural_view context = context.natural_view
let natural context = context.natural
let carrier context = context.carrier

let event context constant state problems =
  context.report {Functional_native.constant; state; problems; cause = None}

let begin_item context constant =
  context.active <- Some constant;
  event context constant Lowering []

let complete context constant =
  event context constant Lowered [];
  context.active <- None

let blaming context constant work =
  let outer = context.active in
  context.active <- Some constant;
  let result = work () in
  context.active <- outer;
  result

let within context (group : Datatype_layout.group) work = match group.constructors with
  | [] -> work ()
  | (constructor, _, _) :: _ -> blaming context constructor.constant work

(* A definition that is not lowered leaves nothing for a caller to call:
   neither its own item nor that of an instance sharing it. *)
let withhold context constant =
  context.unavailable <- List.fold_left (fun unavailable (instance, generic) ->
      if term_equal generic constant then Terms.add instance unavailable else unavailable)
      (Terms.add constant context.unavailable) (Lazy.force context.shared)

let independently context lower (definition : Functional_program.definition) =
  if List.exists (fun called -> Terms.mem called context.unavailable) definition.code.globals then begin
    withhold context definition.code.source;
    None
  end else
    match lower definition with
    | lowered -> Some lowered
    | exception Refused problems ->
        Option.iter (fun constant -> event context constant Failed problems) context.active;
        context.active <- None;
        context.refusals <- context.refusals @ problems;
        withhold context definition.code.source;
        None

let refused context = if context.refusals <> [] then raise (Refused context.refusals)

let run ?control ~on_event ~support (input : Functional_native.input) lower =
  let control = Search_control.resolve control in
  let progress = ref None in
  Search_control.observe control @@ fun () ->
  try
    required (Functional_program.validate_execution ~control input.source);
    required (Mapping_consumption.require_supported ~control ~support input.mappings);
    required (Functional_native.operations_valid ~control input);
    let mapping_context = Functional_program.mapping_context ~control input.source in
    required (Mapping.validate mapping_context input.mappings);
    let natural_view = required (Mapping_natural.find mapping_context input.mappings) in
    let natural = Option.bind natural_view Mapping_natural.model in
    let codes = List.map (fun (definition : Functional_program.definition) -> definition.code) input.source.order in
    let carrier = Functional_ir.carriers ~mappings:input.mappings ~theory:input.source.theory codes in
    let layout = lazy (required (Datatype_layout.build ~control input)) in
    let shared = lazy (Functional_program.shared_instances ~control input.source) in
    let context = {control; input; report = on_event; active = None; mapping_context; natural_view; natural; carrier; layout;
                   refusals = []; unavailable = Terms.empty; shared} in
    progress := Some context;
    Ok (lower context)
  with Refused problems ->
    Option.iter (fun context ->
        Option.iter (fun constant -> event context constant Failed problems) context.active) !progress;
    Error problems

let mapping_support ~backend ~language ~unsigned ~control entry =
  Search_control.step control;
  let admitted target_backend primary code message =
    if target_backend = backend then Ok () else Error [Problem.make ?primary code message] in
  let presentation what =
    "the selected " ^ what ^ " presentation was not admitted for the " ^ language ^ " backend" in
  let selection = (Mapping_entry.origins entry).selection in
  match Mapping_unsigned.project entry, Mapping_presentation.project entry, Mapping_array.project entry,
        Option.bind (Mapping_natural.project entry) (fun view ->
            Option.map (fun _ -> view) (Mapping_natural.model view)),
        Codata_external.project entry with
  | Some view, _, _, _, _ -> unsigned view
  | None, Some view, _, _, _ ->
      admitted (Mapping_presentation.target view).backend selection Problem.MappingBackend (presentation "datatype")
  | None, None, Some view, _, _ ->
      admitted (Mapping_array.target view).backend selection Problem.MappingBackend (presentation "array")
  | None, None, None, Some view, _ ->
      admitted (Mapping_natural.target view).backend selection Problem.MappingBackend (presentation "natural")
  | None, None, None, None, Some view ->
      admitted (Codata_external.backend view) (Codata_external.contract view).source Problem.CodataBackend
        "codata observation contract was selected for a different target backend"
  | None, None, None, None, None ->
      Mapping_consumption.require_external_entries ~control ~backend ~consumer:"general typed generator" [entry]

let native_natural context source =
  Option.is_some context.natural
  && type_equal (Functional_ir.present_carriers context.carrier source) Syntax.nat_type

let opaque_quotient context source =
  Option.is_some (Mapping.representation context.input.mappings source)
  && Option.is_some (Source_quotient.find context.input.source.theory source)

let codata context source =
  Option.bind (Mapping.representation_entry context.input.mappings source) Codata_external.project

let native_codata context source =
  if Option.is_some (codata context source) then None
  else match source with
    | Type_variable _ -> None
    | Type_application (symbol, arguments, _) ->
        let declared (binding : Functional_native.codata_binding) = match binding.source with
          | Type_variable _ -> None
          | Type_application (other, _, _) ->
              if symbol_equal symbol other then Some (binding, arguments) else None in
        List.find_map declared context.input.codata

let codata_fields context source =
  match Source_codata.find context.input.source.theory source with
  | None -> []
  | Some (instance : Source_codata.t) ->
      List.concat_map (fun (observation : Source_codata.observation) ->
          observation.indices @ [observation.result]) instance.observations

let codata_boundary context =
  Codata_external.first_order_boundary ~control:context.control
    ~codata:(fun source -> Option.is_some (codata context source))
    ~represented:(fun source -> Option.is_some (Mapping.representation_entry context.input.mappings source))

let datatype_layout context = Lazy.force context.layout

module Types = Map.Make (struct type t = simple_type let compare = type_compare end)

type runtime = {
  order : Functional_program.definition list;
  operations : Terms.t;
  types : unit Types.t;
}

let runtime context =
  let control = context.control and source = context.input.source in
  let order = Functional_program.runtime_order ~control source in
  let types = List.fold_left (fun found (definition : Functional_program.definition) ->
      List.fold_left (fun found (datatype : Functional_ir.datatype) -> Types.add datatype.ty () found)
        found definition.code.datatypes) Types.empty order in
  let operations = Terms.of_list (Functional_program.runtime_operations ~control source) in
  {order; operations; types}

let runtime_order runtime = runtime.order
let runtime_operation runtime operation = Terms.mem operation runtime.operations

let runtime_group runtime (group : Datatype_layout.group) =
  List.exists (fun (datatype : Functional_ir.datatype) -> Types.mem datatype.ty runtime.types) group.instances

module Locals = Set.Make (Int)

let unsigned_body_admissible ~control ~viewed_type ~mentions_unsigned ~unsigned_function ~protected ~arity ~formals body =
  let rec admissible normalized (value : Functional_ir.expression) =
    Search_control.step control;
    if viewed_type value.ty then viewed normalized value
    else not (mentions_unsigned value.ty) && begin match value.node with
      | Let definition when viewed_type definition.binding.ty ->
          viewed normalized definition.bound
          && admissible (Locals.add definition.binding.id normalized) definition.within
      | Local _ | Global _ | Apply _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _
      | Observe _ | Measure _ | Present _ | Construct _ | Erased _ -> List.for_all (admissible normalized) (Functional_ir.children value)
    end
  and viewed normalized (value : Functional_ir.expression) = match value.node with
    | Local binding -> Locals.mem binding.id normalized
    | Operation (operation, ([_; _] as operands)) when Functional_operation.kind operation = Unsigned_addition ->
        List.for_all (viewed normalized) operands
    | Operation (operation, [operand]) when Functional_operation.kind operation = Unsigned_decode ->
        admissible normalized operand
    | Operation _ -> false
    | Global helper -> unsigned_function helper
    | Apply _ ->
        let head, arguments = Functional_ir.applications value in
        (match Functional_ir.global head with
         | Some helper ->
             unsigned_function helper && not (protected helper)
             && List.length arguments = arity helper
             && List.for_all (admissible normalized) arguments
         | None -> false)
    | Match matching ->
        admissible normalized matching.scrutinee
        && List.for_all (fun (branch : Functional_ir.branch) -> viewed normalized branch.body) matching.branches
    | Let definition ->
        if viewed_type definition.binding.ty then
          viewed normalized definition.bound
          && viewed (Locals.add definition.binding.id normalized) definition.within
        else admissible normalized definition.bound && viewed normalized definition.within
    | Lambda _ | Represent _ | Restrict _ | Observe _ | Measure _ | Present _ | Construct _ | Erased _ -> false in
  admissible (Locals.of_list formals) body

let constructor_linker linker links (entity : Graded.Documentation.entity) =
  match linker entity with
  | None when entity.kind = Constant ->
      List.assoc_opt (Ident.to_string entity.name) links
      |> Option.map (fun name -> {Doc_ir.name; uri = None})
  | destination -> destination

let rec result_type = function
  | Type_application (symbol, [_; result], _) when symbol_equal symbol Syntax.function_symbol -> result_type result
  | Type_application _ | Type_variable _ as result -> result

let check_natural_result context kind source_type =
  let result_type = result_type source_type in
  let comparison () = refuse Problem.MappingNaturalResult "natural comparison requires its selected native Boolean layout" in
  match kind with
  | Natural_operation.Equal | Compare ->
      let truth = (Mapping_natural.entry (Internal_error.expected "context.natural_view" context.natural_view)).truth in
      (match Datatype_layout.find (datatype_layout context) result_type, truth with
       | Some group, Some truth -> (match group.binding.representation with
           | Some (Native_boolean polarity) when term_equal polarity.true_constructor truth -> ()
           | Some (Native_boolean _ | Variant | Record _ | Tuple | Native_option _ | Native_list _ | Native_array _)
           | None -> comparison ())
       | (Some _ | None), (Some _ | None) -> comparison ())
  | Divide_remainder ->
      (match Datatype_layout.find (datatype_layout context) result_type with
       | Some group when group.binding.representation = Some Functional_native.Tuple -> ()
       | Some _ | None -> refuse Problem.MappingNaturalResult "natural division requires its selected native tuple layout")
  | Add | Subtract | Multiply | Successor | Predecessor | Literal _ -> ()
