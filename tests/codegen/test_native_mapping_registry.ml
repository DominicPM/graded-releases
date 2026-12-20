(** Direct source-view receipts do not rely on predicate spelling or native code. *)
open Graded
open Check
open Kernel
open Syntax
module R = Native_mapping_registry
let source = {|theory RegistryViews where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Boolean.Basic
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Sets.Finite.Dimension

def forged_view : (ℕ → ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → (α → ℕ) → (ℕ → α) → prop where
  forged_view addition powers remainder width encode decode = ⊤
def bogus_encode : bool → ℕ where bogus_encode value = Zero
def bogus_decode : ℕ → bool where bogus_decode value = False
lemma forged:
  shows forged_view Prelude.Addition.plus_nat.add powers_of_two (mod)
    (Suc (Suc (Suc (Suc Zero)))) bogus_encode bogus_decode
by (simp add: forged_view.def)
lemma actual:
  shows natural_representation Prelude.Addition.plus_nat.add powers_of_two (mod)
    (Suc (Suc (Suc (Suc Zero)))) (unsigned : word 4 → ℕ) (from_natural : ℕ → word 4)
proof -
  have unsigned_representation (Suc (Suc (Suc (Suc Zero))))
      (unsigned : word 4 → ℕ) (from_natural : ℕ → word 4)
    using word_representation[where α = 4] by simp
  then show ?thesis by (rule unsigned_natural_representation)
qed
|}
let theory =
  let foundation = Foundation.create (Bootstrap.create ()) in
  (Library_fixture.load_text foundation "RegistryViews" source).theory
let evidence name =
  let fact = Theory.fact theory (Ident.of_string name) in
  {Native_natural_model.fact=fact.name;theorem=List.hd fact.theorems;origin=None}
let model = Native_natural_model.make (Theory.signature theory)
    (evidence "Language.Extraction.BitVector.natural_arithmetic_model")
let package ?(name="Test.view") ?(width=4) ?(containers=[32]) ?(origin=None) certificate =
  let certificate = evidence ("RegistryViews." ^ certificate) in
  let source_width,encode,decode = match snd (strip_applications (conclusion certificate.theorem)) with
    | [_;_;_;w;e;d] -> w,e,d | _ -> assert false in
  let source_type,_ = destruct_function_type (type_of encode) in
  R.make (Theory.signature theory) ~name:(Ident.of_string name) ~source_type ~width ~encode ~decode ~model
    ~certificate ~width_equality:(reflexivity ~context:(Context.of_terms []) source_width)
    ~requests:[{R.backend="example";containers;origin=None}] ~origin
let () =
  run "direct source view admission and alternatives" (fun () ->
      let actual = package "actual" in
      R.admit ~bound:World.intuitionistic (Theory.signature theory) actual;
      check "actual source width and container retained" (actual.width=4 && (R.target actual ~backend:"example").storage_bits=32);
      refused_reporting "true predicate and constant maps cannot certify a view" "source model" (fun () -> package "forged");
      refused_reporting "width proof binds requested numeral" "static logical width" (fun () -> package ~width:5 "actual");
      refused_reporting "narrow container cannot hold source range" "exceeds every container" (fun () -> package ~containers:[3] "actual");
      check "subword masking is derived" ((R.target actual ~backend:"example").narrowing = R.Mask);
      let alternative = package ~name:"Alternative.view" "actual" in
      let register state entry = Target_mapping_registry.register state (Native_unsigned_package.pack entry) in
      let state = Target_mapping_registry.merge [register Target_mapping_registry.empty actual; register Target_mapping_registry.empty alternative] in
      check "explicit alternatives coexist" (List.length (Target_mapping_registry.entries state)=2);
      refused_reporting "selection refuses overlapping alternatives" "conflict" (fun () ->
          R.select ~bound:World.intuitionistic (Theory.signature theory) ~backend:"example" [actual;alternative]);
      check "own subtraction preserves other alternatives" (List.length (Target_mapping_registry.entries (Target_mapping_registry.difference state (register Target_mapping_registry.empty actual)))=1);
      refused_reporting "backend request must exist" "has no storage request" (fun () ->
          R.select ~bound:World.intuitionistic (Theory.signature theory) ~backend:"other" [actual]));
  run "unsigned provider uses the general source catalog" (fun () ->
      let actual = package "actual" in
      let packed = Native_unsigned_package.pack actual in
      Target_mapping_package.admit ~bound:World.intuitionistic (Theory.signature theory) packed;
      check "nominal source projection retains the original receipt"
        (match Native_unsigned_package.project packed with Some entry -> entry==actual | None -> false);
      check "all seven actual witnesses remain in the catalog"
        (List.length (Target_mapping_package.description packed).evidence=7);
      let provider = Target_mapping_package.provider ~name:"checked-unsigned-representation"
          ~describe:(fun () -> Target_mapping_package.description packed)
          ~validate:(fun _ () -> ()) ~same:(fun _ () () -> true)
          ~map_origins:(fun _ _ () -> ()) in
      let fake = Target_mapping_package.pack provider () in
      check "same provider spelling grants no unsigned projection"
        (Native_unsigned_package.project fake=None);
      let state = Target_mapping_registry.register Target_mapping_registry.empty packed in
      refused_reporting "same-name foreign provider conflicts" "conflicting target mapping" (fun () ->
          Target_mapping_registry.register state fake);
      let foreign = Theory.signature (Foundation.create (Bootstrap.create ())) in
      refused_reporting "catalog rejects foreign actual source identities" "foreign" (fun () ->
          Target_mapping_package.validate foreign packed));
  run "immutable source-view snapshots" (fun () ->
      let source = Source.make ~uri:"memory:///mapping.grd" ~version:1 "view" in
      let actual = package ~origin:(Some (Source.whole source)) "actual" in
      let initial = Theory.environment theory in
      let builder = Environment.create initial in
      (try Environment.transaction builder (fun () ->
           Environment.register_target_mapping builder (Native_unsigned_package.pack actual); failwith "rollback") with Failure _ -> ());
      check "failed transactions retain no package" (Target_mapping_registry.entries (Environment.snapshot builder).target_mappings = []);
      Environment.register_target_mapping builder (Native_unsigned_package.pack actual);
      let published = Environment.snapshot builder in
      check "earlier snapshots are immutable" (Target_mapping_registry.entries initial.target_mappings = []);
      check "published snapshot retains exact evidence" (Option.is_some (Target_mapping_registry.find published.target_mappings actual.name));
      let merged = Environment.merge [initial;published] in
      check "import joins retain checked packages" (List.length (Target_mapping_registry.entries merged.target_mappings)=1);
      check "own subtraction removes imported packages" (Target_mapping_registry.entries (Environment.difference published merged).target_mappings=[]);
      let theory,_ = Theory.run theory (fun environment -> Environment.register_target_mapping environment (Native_unsigned_package.pack actual)) in
      let same = Theory.map_origins Fun.id theory in
      check "identity relocation shares retained metadata"
        ((Theory.environment same).target_mappings == (Theory.environment theory).target_mappings);
      let current = Source.make ~uri:(Source.uri source) ~version:2 "\nview" in
      let moved = Theory.map_origins (fun (range : Source.range) ->
          if range.source != source then range else Source.range current (range.start+1) (range.stop+1)) theory in
      let entry = Option.get (Option.bind (Target_mapping_registry.find (Theory.environment moved).target_mappings actual.name) Native_unsigned_package.project) in
      check "retained package origins follow document relocation"
        (match entry.origin with Some range -> range.source == current && range.start=1 | None -> false));
  finish ()
