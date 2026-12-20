[@@@warning "+4"]

module R = Native_mapping_registry
module M = Native_natural_model
module P = Target_mapping_package
let describe (entry:R.entry) =
  let witness label origin theorem = {P.label;origin;theorem} in
  let model = M.certificate entry.model in
  {P.name=entry.name;origin=entry.origin;types=[entry.source_type];
   terms=[entry.encode;entry.decode;M.addition entry.model;M.powers_of_two entry.model;M.remainder entry.model];
   evidence=[witness ("source representation " ^ Ident.to_string entry.certificate.fact) entry.certificate.origin entry.certificate.theorem;
     witness "logical width" None entry.width_equality;
     witness "representation definition" None entry.representation_definition;
     witness "representation laws" None entry.representation_laws;
     witness ("natural model " ^ Ident.to_string model.fact) model.origin model.theorem;
     witness "natural model definition" None (M.definition entry.model);
     witness "natural model laws" None (M.laws entry.model)]}
let validate (context:P.context) entry =
  match context.bound with
  | None -> R.validate ~control:context.control context.signature entry
  | Some bound -> R.admit ~control:context.control ~bound context.signature entry
let same_requests control = List.equal (fun (a:R.request) (b:R.request) ->
    Search_control.step control; a.backend=b.backend && a.containers=b.containers)
let same control (left:R.entry) (right:R.entry) =
  Search_control.step control;
  left.width=right.width && same_requests control left.requests right.requests
let provider = P.provider ~name:"checked-unsigned-representation" ~describe ~validate ~same
    ~map_origins:(fun control relocate entry -> R.map_entry_origins ~control relocate entry)
let pack = P.pack provider
let project = P.project provider

(* Family maps mention the class dictionaries, so the description closes them
   over those dictionaries. *)
let describe_family family =
  let witness label origin theorem = {P.label;origin;theorem} in
  let model = R.family_model family and certificate = R.family_certificate family in
  let closed term = Syntax.make_abstractions (R.family_dictionaries family, term) in
  {P.name=R.family_name family;origin=R.family_origin family;types=[R.family_type family];
   terms=List.map closed [R.family_width family;R.family_encode family;R.family_decode family]
         @ [M.addition model;M.powers_of_two model;M.remainder model];
   evidence=[witness ("source representation family " ^ Ident.to_string certificate.fact) certificate.origin certificate.theorem;
     witness ("natural model " ^ Ident.to_string (M.certificate model).fact) (M.certificate model).origin (M.certificate model).theorem;
     witness "natural model definition" None (M.definition model);
     witness "natural model laws" None (M.laws model)]}
let validate_family (context:P.context) family =
  match context.bound with
  | None -> R.validate_family ~control:context.control context.signature family
  | Some bound -> R.admit_family ~control:context.control ~bound context.signature family
let same_family control left right =
  Search_control.step control;
  same_requests control (R.family_requests left) (R.family_requests right)
let family_provider = P.provider ~name:"checked-unsigned-representation-family" ~describe:describe_family
    ~validate:validate_family ~same:same_family
    ~map_origins:(fun control relocate family -> R.map_family_origins ~control relocate family)
let pack_family = P.pack family_provider
let project_family = P.project family_provider
