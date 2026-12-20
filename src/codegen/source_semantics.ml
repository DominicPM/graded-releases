[@@@warning "+4"]

open Graded
open Kernel

(* The format of the digested fields, which changes with what they cover. *)
let format = "graded-export-semantics-1"

(* A digest of length-prefixed fields, so that no two field lists share one. *)
let digest_fields fields =
  let buffer = Buffer.create 128 in
  List.iter (fun field ->
      Buffer.add_string buffer (string_of_int (String.length field));
      Buffer.add_char buffer ':';
      Buffer.add_string buffer field) fields;
  Digest.BLAKE256.string (Buffer.contents buffer)

module Term_nodes = Hashtbl.Make (struct type t = term let equal = ( == ) let hash = node_hash end)
module Type_nodes = Hashtbl.Make (struct type t = simple_type let equal = ( == ) let hash = Hashtbl.hash end)
module Names = Set.Make (String)

(* Structural digests of terms and types, each a digest of its node's tag
   and its children's digests. A node is digested once however often it is
   shared, and its digest depends on its structure alone, never on how the
   term happens to be shared in memory. The names of the constants and
   type constructors met are collected for the closure. *)
type walker = {
  terms : string Term_nodes.t;
  types : string Type_nodes.t;
  mutable constants : Names.t;
  mutable constructors : Names.t;
}

let rec type_digest walker ty =
  match Type_nodes.find_opt walker.types ty with
  | Some digest -> digest
  | None ->
      let digest = match ty with
        | Type_variable name -> digest_fields ["variable"; name]
        | Type_application (symbol, arguments, _) ->
            walker.constructors <- Names.add symbol.name walker.constructors;
            digest_fields ("type" :: symbol.name :: List.map (type_digest walker) arguments) in
      Type_nodes.replace walker.types ty digest;
      digest

let rec term_digest walker term =
  match Term_nodes.find_opt walker.terms term with
  | Some digest -> digest
  | None ->
      let digest = match term with
        | Variable v -> digest_fields ["variable"; v.var_name; type_digest walker v.var_ty]
        | Constant (symbol, ty) ->
            walker.constants <- Names.add symbol.name walker.constants;
            digest_fields ["constant"; symbol.name; type_digest walker ty]
        | Application (f, x, _) -> digest_fields ["application"; term_digest walker f; term_digest walker x]
        | Abstraction (v, body, _) ->
            digest_fields ["abstraction"; v.var_name; type_digest walker v.var_ty; term_digest walker body] in
      Term_nodes.replace walker.terms term digest;
      digest

let theorem_digest walker theorem =
  digest_fields (World_name.name (grade theorem) :: term_digest walker (conclusion theorem)
                 :: List.map (term_digest walker) (hypotheses theorem))

(* Every declaration the roots reach, each by name with a digest of its
   meaning: a constant by its generic type and its definition or unique
   specification, a type constructor by its representation constant and
   laws. What a meaning mentions is reached in turn. *)
let closure walker signature =
  let rec visit done_constants done_constructors entries =
    let constants = Names.diff walker.constants done_constants in
    let constructors = Names.diff walker.constructors done_constructors in
    if Names.is_empty constants && Names.is_empty constructors then entries else
    let constant_entries = List.map (fun name ->
        let ty = Option.fold ~none:"primitive" ~some:(type_digest walker) (constant_type_opt signature name) in
        let meaning = Option.fold ~none:"undefined" ~some:(theorem_digest walker) (definition signature name) in
        name, digest_fields ["constant"; name; ty; meaning]) (Names.elements constants) in
    let constructor_entries = List.map (fun name ->
        let meaning = match type_definition signature name with
          | None -> ["primitive"]
          | Some (representation, injective, range) ->
              [representation; theorem_digest walker injective; theorem_digest walker range] in
        name, digest_fields ("type constructor" :: name :: meaning)) (Names.elements constructors) in
    visit (Names.union done_constants constants) (Names.union done_constructors constructors)
      (constant_entries @ constructor_entries @ entries) in
  List.sort (fun (first, _) (second, _) -> String.compare first second) (visit Names.empty Names.empty [])

let statements theorems = List.concat_map (fun theorem -> hypotheses theorem @ [conclusion theorem]) theorems

let digest ?configuration theory (plan : Plan.t) =
  let planned = List.concat_map (fun (symbol : Plan.symbol) -> symbol.constant :: statements symbol.equations)
      plan.symbols in
  let mapped = List.concat_map (fun entry ->
      statements (List.map (fun (evidence : Mapping_entry.evidence) -> evidence.theorem) (Mapping_entry.evidence entry)))
      (Mapping.entries plan.mappings) in
  let operated = statements (Functional_operation.selected_evidence plan.operations) in
  let walker = {terms = Term_nodes.create 4096; types = Type_nodes.create 1024;
                constants = Names.empty; constructors = Names.empty} in
  let roots = List.map (term_digest walker) (planned @ mapped @ operated) in
  let declarations = closure walker (Theory.signature theory) in
  (* An absent configuration is distinct from an empty one. *)
  let configuration = match configuration with None -> ["none"] | Some text -> ["configuration"; text] in
  Digest.BLAKE256.to_hex (digest_fields (format :: configuration @ [digest_fields roots]
      @ List.concat_map (fun (name, meaning) -> [name; meaning]) declarations))
