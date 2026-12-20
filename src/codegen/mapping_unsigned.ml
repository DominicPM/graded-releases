[@@@warning "+4"]

open Graded
module R = Native_mapping_registry
module M = Native_natural_model
type view = {entry : R.entry; target : R.target}
let entry view = view.entry
let target view = view.target
let evidence {entry;target} =
  let witness label origin theorem = {Mapping_entry.label;theorem;origin} in
  let model = M.certificate entry.model in
  let request = Printf.sprintf "unsigned representation %s (%s unsigned %d %s)"
      (Ident.to_string entry.name) target.backend target.storage_bits
      (match target.narrowing with R.Exact -> "exact" | R.Mask -> "mask") in
  [witness request entry.certificate.origin entry.certificate.theorem;
   witness "logical width" None entry.width_equality;
   witness "representation definition" None entry.representation_definition;
   witness "representation laws" None entry.representation_laws;
   witness "natural model" model.origin model.theorem;
   witness "natural model definition" None (M.definition entry.model);
   witness "natural model laws" None (M.laws entry.model)]
let protection {entry;_} =
  {Mapping_entry.types=[];terms=[entry.encode;entry.decode;M.addition entry.model;
      M.powers_of_two entry.model;M.remainder entry.model]}
let validate (context:Mapping_entry.context) {entry;target} =
  let primary = match target.origin with Some _ as origin -> origin | None -> entry.origin in
  let refuse message = Error [Problem.make ?primary
      Problem.MappingUnsigned message] in
  try
    R.admit ~control:context.control ~bound:(context.world) (Theory.signature context.theory) entry;
    if R.admits_target entry target then Ok ()
    else refuse "Unsigned view does not retain one of its requested containers with the derived narrowing"
  with Kernel.Refused message | Refusal.Refused message -> refuse message
let provider = Mapping_entry.provider ~name:"checked-unsigned-view"
    ~subject:(fun {entry;_} -> Mapping_entry.Representation entry.source_type)
    ~validate ~evidence ~protection
let pack ?selection (entry:R.entry) (target:R.target) =
  let selection = match selection with Some _ -> selection | None -> target.origin in
  Mapping_entry.pack ?declaration:entry.origin ?selection provider {entry;target}
let project = Mapping_entry.project provider
let resolve (context:Mapping_entry.context) mappings ty =
  Search_control.observe context.control @@ fun () ->
  Search_control.step context.control;
  match Mapping.representation_entry mappings ty with
  | None -> Ok None
  | Some packed ->
      match project packed with
      | None -> Ok None
      | Some view ->
          match Mapping_entry.validate context packed with
          | Error problems -> Error problems
          | Ok () when Kernel.type_equal view.entry.source_type ty -> Ok (Some view)
          | Ok () -> Error [Problem.make Problem.MappingUnsigned
              "Unsigned view does not match the exact requested source type"]

(* A family is instantiated in its declaring theory: the context of its
   qualified name whose own catalogue holds this very family. *)
let declaring ~contexts theory family =
  let name = R.family_name family in
  let owner = match List.rev (Ident.components name) with _ :: owner -> List.rev owner | [] -> [] in
  List.find_opt (fun context ->
      Theory_name.components (Theory.name context) = owner
      && match Target_mapping_registry.find (Theory.environment context).target_mappings name with
      | Some package -> (match Native_unsigned_package.project_family package with
          | Some declared -> Syntax.compare_thm (R.family_certificate declared).theorem (R.family_certificate family).theorem = 0
          | None -> false)
      | None -> false) (theory :: contexts)
let pack_family ?selection ?capacity ~backend family =
  let declaration = R.family_origin family in
  let selection = match selection with Some _ -> selection | None -> declaration in
  let label = Ident.to_string (R.family_name family) in
  let validate (context:Mapping_entry.context) =
    try
      R.admit_family ~control:context.control ~bound:(context.world) (Theory.signature context.theory) family;
      if List.exists (fun (request:R.request) -> request.backend = backend) (R.family_requests family) then Ok ()
      else Error [Problem.make ?primary:selection Problem.MappingBackend
          ("family " ^ label ^ " has no storage request for backend " ^ backend)]
    with Kernel.Refused message | Refusal.Refused message -> Error [Problem.make ?primary:selection Problem.MappingUnsigned message] in
  let instantiate (context:Mapping_entry.context) ~contexts ty =
    let refuse code message = Error [Problem.make ?primary:selection
        ~related:(Option.to_list (Option.map (fun source -> source, "view family declared here") declaration)) code
        (Printf.sprintf "%s at %s: %s" label
           (Printer.string_of_type_in (Printer.options (Theory.syntax context.theory)) (Theory.scope context.theory) ty)
           message)] in
    match declaring ~contexts context.theory family with
    | None -> refuse Problem.MappingFamily "the family's declaring theory is not in the checked import closure"
    | Some owner ->
        match Native_mapping_check.instantiate ~control:context.control ~world:context.world owner family ty with
        | Error Not_instance -> refuse Problem.MappingFamily "the type is not a ground instance of the family"
        | Error (Dictionary reason) -> refuse Problem.MappingFamily ("no canonical class dictionary: " ^ reason)
        | Error (Width reason) -> refuse Problem.MappingWidth reason
        | Error (Storage reason) -> refuse Problem.MappingStorage reason
        | Error (Evidence reason) -> refuse Problem.MappingUnsigned reason
        | Ok entry ->
            match R.target ?capacity entry ~backend with
            | target -> Ok (pack ?selection entry target)
            | exception (Kernel.Refused message | Refusal.Refused message) -> refuse Problem.MappingStorage message in
  (* A family over one class dictionary presents that dictionary at run time
     by its width, so code generic over the width reads it from there. *)
  let measure = match R.family_dictionaries family with
    | [dictionary] -> Some (dictionary, R.family_width family)
    | _ -> None in
  Mapping_entry.family ?declaration ?selection ?measure ~name:"checked-unsigned-view-family" ~label
    ~pattern:(R.family_type family) ~validate ~instantiate ()
