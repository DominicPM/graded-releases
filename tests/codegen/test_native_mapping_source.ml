(** Source declarations register checked packages, preserving import boundaries. *)
open Graded
open Check
module R = Native_mapping_registry
let request ?(width = 32) ?(containers = "32") ?evaluation ?(certificate = "word_32_natural_representation") () =
  Printf.sprintf {|/// A checked source word view with independently requested target storage.
native_mapping word32 : word 32 where
  unsigned_bitvector %d
  encode (unsigned)
  decode (from_natural)
  model natural_arithmetic_model
%s  certificate %s
  target rust unsigned %s
  target ocaml unsigned %s
|} width (Option.fold ~none:"" ~some:(Printf.sprintf "  evaluation %s\n") evaluation) certificate containers containers
let view_family ?(context = "dimension α ⇒ ") ?(width = "(dimension_of (univ : set α))")
    ?(certificate = "word_natural_representation") ?(rust = "8 16 32 64") () =
  Printf.sprintf {|/// A checked view of the words of every finite dimension.
native_mapping word_view : %sword α where
  unsigned_bitvector %s
  encode (unsigned)
  decode (from_natural)
  model natural_arithmetic_model
  certificate %s
  target rust unsigned %s
  target ocaml unsigned 63 64
|} context width certificate rust
let header = {|theory NativePackageExample where
import Arithmetic.Natural.Addition
import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Language.Extraction.NaturalEvaluation
open import Sets.Finite.Dimension
open import Sets.Set.Basic

|} ^ Word_views.certificate 19 ^ "\n" ^ Word_views.certificate 32 ^ "\n"
let foundation = Foundation.create (Bootstrap.create ())
let loader = ref (Theory_loader.create ?verifier:(Library_fixture.verifier ()) foundation)
let load ?(facade = false) text =
  let workspace = Graded_editor.Workspace.create "../src/mathematics" in
  let read name = match Theory_name.to_string name with
    | "NativePackageExample" -> Ok (Source.make ~uri:"memory:///NativePackageExample.grd" ~version:0 text)
    | "NativePackageFacade" -> Ok (Source.make ~uri:"memory:///NativePackageFacade.grd" ~version:0
        "theory NativePackageFacade where\nimport NativePackageExample\n")
    | "NativePackageRoot" -> Ok (Source.make ~uri:"memory:///NativePackageRoot.grd" ~version:0
        "theory NativePackageRoot where\nimport NativePackageFacade\n")
    | _ -> Graded_editor.Workspace.read workspace name in
  let result = Theory_loader.load !loader ~read
      (Theory_name.of_string (if facade then "NativePackageRoot" else "NativePackageExample")) in
  (match result with Ok (current, _) -> loader := current | Error _ -> ());
  result
let loaded_entry = function Ok (_, entry) -> entry | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
let entries theory = List.filter_map Native_unsigned_package.project (Target_mapping_registry.entries (Theory.environment theory).target_mappings)
let refused expected text = match load text with
  | Ok _ -> false
  | Error diagnostic ->
      let message = Diagnostic.to_string diagnostic in
      let rec includes at = at + String.length expected <= String.length message &&
        (String.sub message at (String.length expected) = expected || includes (at + 1)) in
      includes 0
let () =
  run "checked source mapping declaration" (fun () ->
      let checked = loaded_entry (load (header ^ request ())) in
      let package = List.hd (entries checked.theory) in
      check "canonical package name" (Ident.to_string package.name = "NativePackageExample.word32");
      check "source package retains declared width" (package.width = 32);
      check "both backend requests remain separate" (List.map (fun (request : R.request) -> request.backend) package.requests = ["rust"; "ocaml"]);
      check "declaration origin retained" (Option.is_some package.origin);
      check "certificate origin retained" (Option.is_some package.certificate.origin);
      check "mapping documentation retained" (Option.is_some
          (Theory.documentation checked.theory {Documentation.kind = Mapping; name = package.name}));
      check "mapping references resolve normally" (List.length
          (Theory.resolve_entities checked.theory (Some Documentation.Mapping) package.name) = 1);
      check "target origin retained" (List.for_all (fun (request : R.request) -> Option.is_some request.origin) package.requests);
      let original = (Theory.environment checked.theory).target_mappings in
      check "unchanged origin mapping preserves metadata sharing" (Target_mapping_registry.map_origins Fun.id original == original);
      refused_with "bare parser request has no registration authority"
        "native mapping: use checked source declaration processing to reconstruct its width evidence"
        (fun () -> let text = request () in
          let text = String.sub text (String.index text '\n' + 1) (String.length text - String.index text '\n' - 1) in
          let command = Parser.parse_command (Theory.syntax checked.theory) ~scope:(Theory.scope checked.theory) text in
          ignore (Theory.apply checked.theory command));
      check "a view without an evaluation law has none" (Option.is_none (Native_natural_model.evaluation package.model));
      let evaluated = List.hd (entries (loaded_entry (load (header ^ request ~evaluation:"add_evaluates_model" ()))).theory) in
      check "the model's evaluation law is retained" (match Native_natural_model.evaluation evaluated.model with
        | Some law -> Ident.to_string law.fact = "Language.Extraction.NaturalEvaluation.add_evaluates_model"
                      && Option.is_some law.origin
        | None -> false);
      check "an evaluation law holds under every model"
        (refused "arithmetic-model premise" (header ^ request ~evaluation:"natural_arithmetic_model" ()));
      check "bad source width rejected" (refused "cannot prove the requested logical width" (header ^ request ~width:31 ()));
      check "wrong source certificate rejected" (refused "cannot prove" (header ^ request ~certificate:"word_19_natural_representation" ()));
      check "unknown certificate rejected" (refused "unknown certificate" (header ^ request ~certificate:"missing" ()));
      check "storage cannot truncate source width" (refused "exceeds every container" (header ^ request ~containers:"8 16" ()));
      check "containers are listed in ascending order" (refused "strictly ascending" (header ^ request ~containers:"64 32" ()));
      check "a container is listed once" (refused "strictly ascending" (header ^ request ~containers:"32 32" ()));
      let wider = List.hd (entries (loaded_entry (load (header ^ request ~containers:"64" ()))).theory) in
      check "a wider container derives its masking"
        ((R.target wider ~backend:"rust").narrowing = R.Mask && (R.target wider ~backend:"rust").storage_bits = 64);
      let importer = loaded_entry (load ~facade:true (header ^ request ())) in
      check "private packages do not leak through facade" (entries importer.theory = []));
  run "view families instantiate at each checked width" (fun () ->
      let families theory = List.filter_map Native_unsigned_package.project_family
          (Target_mapping_registry.entries (Theory.environment theory).target_mappings) in
      let checked = loaded_entry (load (header ^ view_family ())) in
      let family = match families checked.theory with [family] -> family | _ -> failwith "one family is declared" in
      check "a family registers no ground package" (entries checked.theory = []);
      check "a family keeps its class dictionary" (List.length (R.family_dictionaries family) = 1);
      let word width = Parser.parse_type (Theory.syntax checked.theory) ~scope:(Theory.scope checked.theory) (Printf.sprintf "word %d" width) in
      let instance width = match Native_mapping_check.instantiate checked.theory family (word width) with
        | Ok entry -> entry | Error _ -> failwith "the family instantiates" in
      let twelve = instance 12 and full = instance 64 in
      check "the width is the checked dimension" (twelve.width = 12 && full.width = 64);
      check "the instance is an ordinary admitted package"
        (R.admit ~bound:World.intuitionistic (Theory.signature checked.theory) twelve; Kernel.type_equal twelve.source_type (word 12));
      check "each instance chooses its own container"
        ((R.target twelve ~backend:"rust").storage_bits = 16 && (R.target full ~backend:"rust").narrowing = R.Exact);
      check "a type outside the family is no instance"
        (Native_mapping_check.instantiate checked.theory family Syntax.nat_type = Error Native_mapping_check.Not_instance);
      check "the superseded narrowing keyword is not a container"
        (refused "found “mask”" (header ^ view_family ~rust:"32 mask" ()));
      check "a family certificate must be the natural-model view"
        (refused "arithmetic-model representation certificate" (header ^ view_family ~certificate:"word_representation" ()));
      check "a family certificate quantifies its dictionaries"
        (refused "quantify exactly the declared class dictionaries" (header ^ view_family ~certificate:"word_32_natural_representation" ()));
      check "a family needs its class context" (refused "dictionar" (header ^ view_family ~context:"" ()));
      check "a family ladder is checked at the declaration" (refused "strictly ascending" (header ^ view_family ~rust:"64 8" ()));
      check "a family states its width as a term" (refused "width as a term" (header ^ view_family ~width:"32" ())));
  run "the library default is a replaceable view family" (fun () ->
      let theory = Library_fixture.load foundation "Language.Extraction.Mappings.UnsignedWord" in
      let family = match List.filter_map Native_unsigned_package.project_family
          (Target_mapping_registry.entries (Theory.environment theory).target_mappings) with
        | [family] -> family | _ -> failwith "the library declares one word view family" in
      check "the family is the word view"
        (Ident.to_string (R.family_name family) = "Language.Extraction.Mappings.UnsignedWord.word_view");
      check "the library declares no ground package" (entries theory = []);
      let word width = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) (Printf.sprintf "word %d" width) in
      let widths = [4; 5; 12; 19; 28; 32; 64] in
      let instances = List.map (fun width -> match Native_mapping_check.instantiate theory family (word width) with
          | Ok entry -> entry | Error _ -> failwith "the family instantiates") widths in
      check "each instance has its checked width" (List.map (fun entry -> entry.R.width) instances = widths);
      List.iter (fun backend ->
          let chosen = R.select ~bound:World.intuitionistic (Theory.signature theory) ~backend instances in
          check "every backend request remains explicit" (List.length chosen = List.length widths);
          List.iter (fun (entry, target) -> check "subword masking matches each chosen container"
              (if entry.R.width = target.R.storage_bits then target.narrowing = R.Exact else target.narrowing = R.Mask)) chosen;
          (* Rust uses the smallest primitive; OCaml uses int up to 62 bits and Int64 above. *)
          let smallest width = if backend = "rust" then List.find (fun bits -> width <= bits) [8; 16; 32; 64]
            else if width <= 62 then 63 else 64 in
          check "each width takes its smallest idiomatic container"
            (List.for_all (fun (entry, target) -> target.R.storage_bits = smallest entry.R.width) chosen))
        ["rust"; "ocaml"];
      check "the source declaration retains authentic documentation"
        (Option.is_some (Theory.documentation theory {Documentation.kind = Mapping; name = R.family_name family})));
  finish ()
