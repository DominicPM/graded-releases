[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Ocaml_ir

module Types = Map.Make (struct type t = simple_type let compare = type_compare end)

type t = {
  control : Search_control.t;
  bindings : (simple_type * unsigned_binding) list;
  views : unsigned_binding Types.t;
  mutable used : unit Types.t;
}

let create context =
  let control = control context and input = input context in
  let bindings = Mapping.entries input.mappings |> List.filter_map (fun packed ->
      Search_control.step control;
      Option.map (fun view ->
          let entry = Mapping_unsigned.entry view in
          let storage = match Ocaml_word.storage_request entry (Mapping_unsigned.target view) with
            | Ok storage -> storage
            | Error problems -> raise (Refused problems) in
          entry.source_type, {view; storage; origins = Mapping_entry.origins packed}) (Mapping_unsigned.project packed)) in
  let views = List.fold_left (fun found (source, binding) -> Types.add source binding found) Types.empty bindings in
  {control; bindings; views; used = Types.empty}

let selected views source = Types.mem source views.views

let unsigned views source = match Types.find_opt source views.views with
  | None -> None
  | Some binding -> views.used <- Types.add source () views.used; Some binding

let rec unsigned_in views source =
  Search_control.step views.control;
  match unsigned views source with
  | Some _ as found -> found
  | None -> match source with
    | Type_variable _ -> None
    | Type_application (_, arguments, _) -> List.find_map (unsigned_in views) arguments

let rec expression_unsigned views (value : Functional_ir.expression) =
  Search_control.step views.control;
  let within = expression_unsigned views in
  match unsigned_in views value.ty with
  | Some _ as found -> found
  | None -> match value.node with
    | Local _ | Global _ | Erased _ -> None
    | Apply (first, second) -> (match within first with Some _ as found -> found | None -> within second)
    | Operation (_, operands) -> List.find_map within operands
    | Represent (_, element) -> within element
    | Restrict restriction -> within restriction.value
    | Measure measurement -> within measurement.dictionary
    | Present presentation -> within presentation.computed
    | Let definition -> List.find_map within [definition.bound; definition.within]
    | Observe call -> List.find_map within (call.observed :: call.indices)
    | Construct fields -> List.find_map (fun (field : Functional_ir.codata_field) -> within field.result) fields
    | Lambda (_, body) -> within body
    | Match matching -> List.find_map within
        (matching.scrutinee :: List.map (fun (branch : Functional_ir.branch) -> branch.body) matching.branches)

let refusal binding message =
  let entry = Mapping_unsigned.entry binding.view in
  let primary = match binding.origins.selection with Some _ as origin -> origin | None -> binding.origins.declaration in
  raise (Refused [Problem.make ?primary Problem.MappingUnsignedScope
      ("OCaml unsigned view " ^ Ident.to_string entry.name ^ ": " ^ message)])

let used views ~instance =
  List.iter (fun (source, binding) -> if not (Types.mem source views.used || instance source) then
      refusal binding "Unsigned view does not name a used source type") views.bindings;
  List.filter_map (fun (source, binding) -> if Types.mem source views.used then Some binding else None) views.bindings
