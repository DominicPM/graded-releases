let certificate width =
  Printf.sprintf {|/// The %d-bit words in the natural model, at their proved dimension.
lemma word_%d_natural_representation:
  shows natural_representation plus_nat.add powers_of_two (mod) %d
    (unsigned : word %d → ℕ) (from_natural : ℕ → word %d)
using word_natural_representation[where α = %d]
by simp
|} width width width width width width
(* With [evaluation], the view names the finite addition law of
   Language.Extraction.NaturalEvaluation, which the theory must then open. *)
let declaration ?(evaluation = false) ~width ~rust ~ocaml () =
  certificate width ^ Printf.sprintf {|
/// A %d-bit fixture view with explicit storage requests.
native_mapping word_%d : word %d where
  unsigned_bitvector %d
  encode (unsigned)
  decode (from_natural)
  model natural_arithmetic_model
%s  certificate word_%d_natural_representation
  target rust unsigned %s
  target ocaml unsigned %s
|} width width width width (if evaluation then "  evaluation add_evaluates_model\n" else "") width rust ocaml
let containers_32_64 ?evaluation widths =
  String.concat "" (List.map (fun width ->
      let request = if width < 32 then "32" else string_of_int width in
      declaration ?evaluation ~width ~rust:request ~ocaml:request ()) widths)
let library_view (loaded : Graded.Theory_loader.entry) =
  List.assoc (Graded.Theory_name.of_string "Language.Extraction.Mappings.UnsignedWord") loaded.dependencies
let instance theory width =
  let open Graded in
  let ty = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) (Printf.sprintf "word %d" width) in
  let families = List.filter_map Native_unsigned_package.project_family
      (Target_mapping_registry.entries (Theory.environment theory).target_mappings) in
  let refusal = function
    | Native_mapping_check.Not_instance -> "not an instance" | Dictionary message | Width message
    | Storage message | Evidence message -> message in
  match families with
  | [family] ->
      (match Native_mapping_check.instantiate theory family ty with
       | Ok entry -> entry
       | Error problem -> failwith (Printf.sprintf "the view family does not instantiate at word %d: %s" width (refusal problem)))
  | _ -> failwith "the theory declares exactly one view family"
