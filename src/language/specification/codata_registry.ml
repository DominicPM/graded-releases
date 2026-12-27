[@@@warning "+4"]

type mapping = { constant : Kernel.term; computation : Kernel.thm; equations : Kernel.thm list; reductions : Kernel.thm list;
  admissibility : Kernel.thm; separating : Kernel.thm; composition : Kernel.thm;
  components : mapping list; constructors : Kernel.term list }
type observation = { name : Ident.t; constant : Kernel.term; result : Codata_spec.result; mapping : mapping option }
type t = {
  ty : Kernel.simple_type;
  observations : observation list;
  coinduct : Kernel.thm;
  representation_coinduct : Kernel.thm;
  inhabited : Kernel.thm;
  unfold : Kernel.term;
  unfold_simps : Kernel.thm list;
  state_ty : Kernel.simple_type;
  layer_ty : Kernel.simple_type;
}
let observation ~mapping ~name ~constant ~result =
  if Option.is_some mapping <> Codata_spec.is_nested result then
    invalid_arg "codata registry: an observation has a layer mapping exactly when its result is nested";
  {name;constant;result;mapping}
let make ~ty ~observations ~coinduct ~representation_coinduct ~inhabited ~unfold ~unfold_simps ~state_ty ~layer_ty =
  let arrow arguments result = List.fold_right (fun domain range -> Syntax.make_function_type (domain,range)) arguments result in
  List.iter (fun observation ->
    let result = match observation.result with
      | Codata_spec.Value field -> field
      | Recursive indices -> arrow indices ty
      | Nested {parameter;body} -> Kernel.substitute_types [ty,Kernel.to_type_variable parameter] body in
    if not (Kernel.type_equal (Kernel.type_of observation.constant) (arrow [ty] result)) then
      invalid_arg "codata registry: observation type disagrees with its carrier") observations;
  if not (Kernel.type_equal (Kernel.type_of unfold) (arrow [arrow [state_ty] layer_ty;state_ty] ty)) then
    invalid_arg "codata registry: corecursor type disagrees with its layer";
  if List.length unfold_simps <> List.length observations then
    invalid_arg "codata registry: each observation needs a corecursor equation";
  let rec mapping_theorems mapping =
    if not (List.for_all Syntax.is_constant mapping.constructors) then
      invalid_arg "codata registry: layer constructors must be constants";
    mapping.computation :: mapping.admissibility :: mapping.separating :: mapping.composition ::
      mapping.equations @ mapping.reductions @ List.concat_map mapping_theorems mapping.components in
  List.iter (fun theorem ->
    if Kernel.hypotheses theorem <> [] || Kernel.context theorem <> [] then
      invalid_arg "codata registry: a generated theorem is not closed")
    (coinduct :: representation_coinduct :: inhabited :: unfold_simps @ List.concat_map (fun observation -> match observation.mapping with
      | None -> []
      | Some mapping -> mapping_theorems mapping) observations);
  {ty;observations;coinduct;representation_coinduct;inhabited;unfold;unfold_simps;state_ty;layer_ty}
module Names = Shared_map.Make (String)
type state = t Names.t
let empty = Names.empty
let entries state = List.map (fun (name, entry) -> Ident.of_string name, entry) (Names.bindings state)
let find state name = match Names.find_opt (Ident.to_string name) state with
  | Some entry -> entry
  | None -> Refusal.refuse ("no codata type " ^ Ident.to_string name)
let register state name entry =
  let name = Ident.to_string name in
  if Names.mem name state then Refusal.refuse ("codata " ^ name ^ " is already registered");
  Names.add name entry state
let same_theorem a b = Syntax.compare_thm a b = 0
let same_terms = List.equal Kernel.term_equal
let same_theorems = List.equal same_theorem
let same_types = List.equal Kernel.type_equal
let rec same_mapping (a : mapping) (b : mapping) =
  Kernel.term_equal a.constant b.constant && same_theorem a.computation b.computation
  && same_theorems a.equations b.equations && same_theorems a.reductions b.reductions
  && same_theorem a.admissibility b.admissibility && same_theorem a.separating b.separating
  && same_theorem a.composition b.composition && List.equal same_mapping a.components b.components
  && same_terms a.constructors b.constructors
let same_result a b = match a, b with
  | Codata_spec.Value a, Codata_spec.Value b -> Kernel.type_equal a b
  | Codata_spec.Recursive a, Codata_spec.Recursive b -> same_types a b
  | Codata_spec.Nested a, Codata_spec.Nested b -> Kernel.type_equal a.parameter b.parameter && Kernel.type_equal a.body b.body
  | (Codata_spec.Value _ | Codata_spec.Recursive _ | Codata_spec.Nested _), _ -> false
let same_observation (a : observation) (b : observation) =
  Ident.to_string a.name = Ident.to_string b.name && Kernel.term_equal a.constant b.constant
  && same_result a.result b.result && Option.equal same_mapping a.mapping b.mapping
let same_entry a b =
  Kernel.type_equal a.ty b.ty && List.equal same_observation a.observations b.observations
  && same_theorem a.coinduct b.coinduct && same_theorem a.representation_coinduct b.representation_coinduct
  && same_theorem a.inhabited b.inhabited && Kernel.term_equal a.unfold b.unfold
  && same_theorems a.unfold_simps b.unfold_simps && Kernel.type_equal a.state_ty b.state_ty
  && Kernel.type_equal a.layer_ty b.layer_ty
let merge states = Context_merge.named_maps ~kind:"codata" ~empty ~union:Names.union ~for_all:Names.for_all ~find_opt:Names.find_opt ~equal:same_entry states
