(* The library's checked presentations of Booleans, optional values, pairs and
   naturals, and their profile selection. *)
let imports = {|import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.Maybe
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
|}
let boolean = "Language.Extraction.Mappings.Boolean.boolean"
let option = "Language.Extraction.Mappings.Maybe.option"
let tuple = "Language.Extraction.Mappings.Product.tuple"
let natural = "Language.Extraction.Mappings.Natural.natural"

(* The packages [names], qualified by their declaring theory, selected in
   [target]. *)
let select (target : Graded_codegen.Profile.target) names =
  let source = Graded.Source.whole (Graded.Source.make ~uri:"memory:///presentations.toml" ~version:0 "mappings") in
  {target with mappings = target.mappings @ List.map (fun package ->
       {Graded_codegen.Profile.package; source}) names}

(* The selected mappings, for [Plan.build], and the consumed target. *)
let assemble ?base ?world ~backend theory target names =
  match Graded_codegen.Mapping_configuration.assemble ?base ?world ~backend theory (select target names) with
  | Ok assembled -> assembled
  | Error problems -> failwith (String.concat "\n" (List.map Graded_codegen.Problem.text problems))

(* The selected mappings alone, for a backend's own compatibility profile. *)
let mappings ?base ?world ~backend theory names =
  let profile = if backend = "rust" then Graded_codegen.Compatibility.rust.id else Graded_codegen.Compatibility.ocaml.id in
  fst (assemble ?base ?world ~backend theory {Graded_codegen.Profile.name = backend; profile; file = None; options = [];
      implementations = []; symbols = []; operations = []; representations = []; mappings = []; quotients = []; natural = None; datatypes = []} names)
