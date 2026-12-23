(** Ground source representation admission is independent of native execution. *)
open Graded
open Check
open Kernel
open Syntax
module R = Native_mapping_registry

(* Ground certificates at the widths exercised here, each instantiating the
   library's family certificate. *)
let theory = (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "WordCertificates"
    ({|theory WordCertificates where
import Arithmetic.Natural.Addition
import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Sets.Finite.Dimension

|} ^ String.concat "\n" (List.map Word_views.certificate [4; 5; 19; 32; 64]))).theory
let fact name = match Theory.resolve_fact theory (Ident.of_string name) with
  | Some fact -> fact | None -> failwith ("missing fixture fact " ^ name)
let theorem name = List.hd (fact name).theorems
let maps theorem = match snd (strip_applications (conclusion theorem)) with
  | [_; _; _; _; encode; decode] -> encode, decode
  | _ -> failwith "expected source representation instance"
let request ?(backend = "example-backend") containers = {R.backend; containers; origin = None}
let package ?(name = "Test.word32") ?(width = 32) ?(requests = [request [32]]) certificate =
  let encode, decode = maps (theorem certificate) in
  let source_type, _ = destruct_function_type (type_of encode) in
  Native_mapping_check.unsigned theory ~name:(Ident.of_string name) ~source_type ~width ~encode ~decode
    ~model:(Ident.of_string "Language.Extraction.BitVector.natural_arithmetic_model")
    ~certificate:(fact certificate).name ~requests ~origin:None
let copy ?certificate ?encode ?source_type entry =
  R.make (Theory.signature theory) ~name:entry.R.name
    ~source_type:(Option.value source_type ~default:entry.source_type) ~width:entry.width
    ~encode:(Option.value encode ~default:entry.encode) ~decode:entry.decode
    ~certificate:(Option.value certificate ~default:entry.certificate)
    ~model:entry.model ~width_equality:entry.width_equality ~requests:entry.requests ~origin:entry.origin

let () =
  run "actual ground word certificates" (fun () ->
      let wide = package "word_32_natural_representation" in
      let full = package ~name:"Test.word64" ~width:64 ~requests:[request [64]] "word_64_natural_representation" in
      let field = package ~name:"Test.field19" ~width:19 ~requests:[request [32]] "word_19_natural_representation" in
      let flags = package ~name:"Test.field4" ~width:4 ~requests:[request [32]] "word_4_natural_representation" in
      let index = package ~name:"Test.field5" ~width:5 ~requests:[request [32]] "word_5_natural_representation" in
      List.iter (R.admit ~bound:World.intuitionistic (Theory.signature theory)) [wide; full; field; flags; index];
      check "actual logical widths retained" (wide.width = 32 && full.width = 64 && field.width = 19);
      check "source evidence uses exact nominal map terms" (term_equal wide.encode (fst (maps wide.certificate.theorem)));
      let chosen ?capacity entry = R.target ?capacity entry ~backend:"example-backend" in
      check "target storage is separate" ((chosen field).storage_bits = 32);
      check "narrowing follows the width" ((chosen field).narrowing = R.Mask && (chosen wide).narrowing = R.Exact);
      let ladder = package ~name:"Test.field19" ~width:19 ~requests:[request [8; 16; 32; 64]] "word_19_natural_representation" in
      check "the smallest listed container holding the width is chosen"
        ((chosen ladder).storage_bits = 32 && (chosen ladder).narrowing = R.Mask);
      let immediate ~storage_bits = if storage_bits = 63 then Some 62 else Some storage_bits in
      let wide_ladder = package ~name:"Test.word64" ~width:64 ~requests:[request [63; 64]] "word_64_natural_representation" in
      let narrow_ladder = package ~name:"Test.field19" ~width:19 ~requests:[request [63; 64]] "word_19_natural_representation" in
      check "backend capacity decides which container holds the width"
        ((chosen ~capacity:immediate wide_ladder).storage_bits = 64 && (chosen ~capacity:immediate wide_ladder).narrowing = R.Exact
         && (chosen ~capacity:immediate narrow_ladder).storage_bits = 63 && (chosen ~capacity:immediate narrow_ladder).narrowing = R.Mask);
      check "a chosen container is admitted and another is not"
        (R.admits_target ladder (chosen ladder) && not (R.admits_target ladder {(chosen ladder) with storage_bits = 128})
         && not (R.admits_target ladder {(chosen ladder) with narrowing = R.Exact}));
      refused_reporting "an unsupported container is never substituted" "no container" (fun () ->
          R.target ~capacity:(fun ~storage_bits:_ -> None) ladder ~backend:"example-backend");
      refused_reporting "containers are listed in ascending order" "strictly ascending" (fun () ->
          package ~requests:[request [64; 32]] "word_32_natural_representation");
      refused_reporting "a container is listed once" "strictly ascending" (fun () ->
          package ~requests:[request [32; 32]] "word_32_natural_representation");
      refused_reporting "a request lists a container" "between 1 and 64 containers" (fun () ->
          package ~requests:[request []] "word_32_natural_representation");
      refused_reporting "wrong width cannot become metadata" "cannot prove" (fun () -> package ~width:31 "word_32_natural_representation");
      refused_reporting "a width above every container is refused at the declaration" "exceeds every container" (fun () ->
          package ~requests:[request [8; 16]] "word_32_natural_representation");
      refused_reporting "duplicate backend storage requests" "distinct" (fun () ->
          package ~requests:[request [32]; request [32]] "word_32_natural_representation");
      refused_reporting "zero width is outside the model" "between 1 and 4096" (fun () ->
          package ~width:0 "word_32_natural_representation");
      refused_reporting "unresolved type/dictionary parameter" "ground" (fun () ->
          Native_mapping_check.unsigned theory ~name:wide.name ~source_type:wide.source_type ~width:32
            ~encode:wide.encode ~decode:wide.decode
            ~model:(Ident.of_string "Language.Extraction.BitVector.natural_arithmetic_model") ~certificate:(fact "word_representation").name
            ~requests:wide.requests ~origin:None);
      refused_reporting "wrong representation certificate" "does not bind" (fun () ->
          copy ~certificate:{wide.certificate with theorem = theorem "word_19_natural_representation"} wide);
      let schematic = make_variable ("projection", type_of wide.encode) in
      refused_reporting "free projection cannot be admitted" "free variables" (fun () -> copy ~encode:schematic wide);
      refused_reporting "schematic source type" "ground nominal" (fun () -> copy ~source_type:alpha_type wide);
      let lifted = {wide.certificate with theorem = lift (World.classical) wide.certificate.theorem} in
      let classical = copy ~certificate:lifted wide in
      refused_reporting "current world is checked" "selected world" (fun () -> R.admit ~bound:World.intuitionistic (Theory.signature theory) classical);
      R.admit ~bound:(World.classical) (Theory.signature theory) classical;
      let arithmetic = Native_natural_model.certificate wide.model in
      let classical_model = Native_natural_model.make (Theory.signature theory)
          {arithmetic with theorem = lift (World.classical) arithmetic.theorem} in
      refused_reporting "arithmetic witness world is checked" "selected world" (fun () ->
          Native_natural_model.admit ~bound:World.intuitionistic (Theory.signature theory) classical_model);
      let other = Library_fixture.load (Foundation.create (Bootstrap.create ())) "Language.Extraction.Mappings.Word" in
      refused_reporting "printed names do not establish identity" "current signature" (fun () -> R.validate (Theory.signature other) wide);
      let alternative = package ~name:"Alternative.word32" "word_32_natural_representation" in
      let register state entry = Target_mapping_registry.register state (Native_unsigned_package.pack entry) in
      let state = Target_mapping_registry.merge [register Target_mapping_registry.empty wide; register Target_mapping_registry.empty alternative] in
      check "alternatives may be registered" (List.length (Target_mapping_registry.entries state) = 2);
      refused_reporting "selection requires an explicit override" "conflict" (fun () ->
          R.select ~bound:World.intuitionistic (Theory.signature theory) ~backend:"example-backend" [wide; alternative]);
      refused_reporting "absent backend request is precise" "has no storage request" (fun () ->
          R.select ~bound:World.intuitionistic (Theory.signature theory) ~backend:"another-backend" [wide]);
      check "own metadata subtraction" (List.length (Target_mapping_registry.entries (Target_mapping_registry.difference state (register Target_mapping_registry.empty wide))) = 1);
      let control = Search_control.start Search_control.default in
      let cancelled = ref false in
      let control_cancel = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      check "cancellation propagates" (try R.validate ~control:control_cancel (Theory.signature theory) wide; false with Search_control.Cancelled -> true);
      R.validate ~control (Theory.signature theory) wide;
      let limited = Search_control.start {Search_control.default with max_steps = 1} in
      check "resource exhaustion propagates" (try R.validate ~control:limited (Theory.signature theory) wide; false with Search_control.Resource_limit _ -> true));
  finish ()
