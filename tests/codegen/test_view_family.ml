(** A view family over every dimension is instantiated at each width a program
    reaches, through the ordinary checked mapping path. *)
open Graded
open Graded_codegen
open Check

let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 600.)
        ~description:"word view families" ~program:Sys.executable_name
        ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in find 0
let coded expected = function
  | Ok _ -> false
  | Error problems -> List.exists (fun (problem : Problem.t) -> problem.code = expected) problems
let fixture rust = Printf.sprintf {|theory ViewFamily where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Data.Sum.Basic
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Sets.Finite.Cardinality
open import Sets.Finite.Dimension
open import Sets.Set.Basic

/// The words of every finite dimension, stored in the smallest listed container.
native_mapping word_view : dimension α ⇒ word α where
  unsigned_bitvector (dimension_of (univ : set α))
  encode (unsigned)
  decode (from_natural)
  model natural_arithmetic_model
  certificate word_natural_representation
  target rust unsigned %s
  target ocaml unsigned 63 64

/// A one-element index type.
data single = Single

/// The size of a single index, kept folded.
def one_element : ℕ where
  one_element = 1

/// The single index has one element.
lemma single_cardinality:
  shows has_cardinality (univ : set single) one_element
proof -
  have univ = ({Single} : set single)
    by (auto simp: set_eq intro: single.cases)
  then show ?thesis
    by (simp add: one_element.def)
qed

/// The single index is a dimension whose size does not simplify to a numeral.
instance dimension single where
  def dimension_of : set single → ℕ where
    dimension_of = λs. one_element
by (simp add: dimension_of.def single_cardinality one_element.def)

/// Keep a twelve-bit immediate.
def keep12 : word 12 → word 12 where keep12 value = value
/// Keep a sixty-four-bit register.
def keep64 : word 64 → word 64 where keep64 value = value
/// Keep a word of a sum dimension.
def keep_sum : word (8 + 8) → word (8 + 8) where keep_sum value = value
/// Keep a word of any dimension.
def keep_any : dimension α ⇒ word α → word α where keep_any value = value
def width_any : dimension α ⇒ word α → ℕ where width_any value = dimension_of (univ : set α)
/// Keep a word whose dimension does not evaluate.
def keep_single : word single → word single where keep_single value = value
|} rust
let load rust = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "ViewFamily" (fixture rust)
let loaded = load "8 16 32 64"
let theory = loaded.theory
let profile = chosen (Profile.parse (Source.make ~uri:"memory:///view-family.toml" ~version:0 {|version = 1
theories = ["ViewFamily"]
roots = ["ViewFamily.keep12"]
[targets.native]
profile = "rust-2024-v1"
mappings = ["ViewFamily.word_view"]
|}))
let configured = List.hd profile.targets
let mappings ?capacity ?(theory = theory) backend =
  fst (chosen (Mapping_configuration.assemble ~backend ?capacity theory configured))
let target = snd (chosen (Mapping_configuration.assemble ~backend:"rust" theory configured))
let plan ?(loaded = loaded) ?(profile = Compatibility.rust.id) mappings names =
  Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts:(List.map snd loaded.Theory_loader.dependencies)
    loaded.theory (List.map (fun name -> "ViewFamily." ^ name) names)
let word width = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) (Printf.sprintf "word %d" width)
let view (built : Plan.t) ty = chosen (Mapping_unsigned.resolve (Mapping_entry.context theory) built.mappings ty)
let problems (built : Plan.t) = built.problems @ List.concat_map (fun (symbol : Plan.symbol) -> symbol.problems) built.symbols
let has code built = List.exists (fun (problem : Problem.t) -> problem.code = code) (problems built)
let () =
  run "family matching retains conflicts and observes the work budget" (fun () ->
      let family label pattern = Mapping_entry.family ~name:label ~label ~pattern
          ~validate:(fun _ -> Ok ())
          ~instantiate:(fun _ ~contexts:_ _ -> Error [Problem.make Problem.PartialEmpty "unexpected instantiation"]) () in
      let first = family "first" (Kernel.make_type_variable "a") in
      let second = family "second" (Kernel.make_type_variable "b") in
      check "identical patterns remain conflicting"
        (match Mapping.make_families [first; first] with
         | Error [problem] -> problem.code = Problem.MappingConflict
         | _ -> false);
      let mappings = chosen (Mapping.make_families [first; second]) in
      check "two matching ground families remain conflicting"
        (match Mapping.instantiate (Mapping_entry.context theory) ~contexts:[] mappings Syntax.nat_type with
         | Error [problem] -> problem.code = Problem.MappingConflict
         | _ -> false);
      check "a matching nonground instance has no family view"
        (match Mapping.instantiate (Mapping_entry.context theory) ~contexts:[] mappings (Kernel.make_type_variable "v") with
         | Ok unchanged -> Mapping.same_entries unchanged mappings
         | Error _ -> false);
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "matching families charges the caller's budget"
        (try ignore (Mapping.instantiate (Mapping_entry.context ~control theory) ~contexts:[] mappings Syntax.nat_type); false
         with Search_control.Resource_limit _ -> true));
  run "a selected family is kept for the planner" (fun () ->
      let selected = mappings "rust" in
      check "the profile selects one family and no ground view"
        (List.length (Mapping.families selected) = 1 && Mapping.entries selected = []);
      check "a backend without a request is refused at the selection"
        (coded Problem.MappingBackend (Mapping_configuration.resolve ~backend:"other" theory configured)));
  run "each reached width is instantiated with its own container" (fun () ->
      let built = plan (mappings "rust") ["keep12"; "keep64"] in
      check "the plan is admitted" (Plan.successful built);
      let storage width = Option.map (fun view ->
          let target = Mapping_unsigned.target view in target.storage_bits, target.narrowing) (view built (word width)) in
      check "twelve bits are masked in a u16" (storage 12 = Some (16, Native_mapping_registry.Mask));
      check "sixty-four bits fill a u64 exactly" (storage 64 = Some (64, Native_mapping_registry.Exact));
      check "instances carry the checked widths"
        (Option.map (fun view -> (Mapping_unsigned.entry view).width) (view built (word 12)) = Some 12);
      check "the instantiated map revalidates" (Result.is_ok (Mapping.validate (Mapping_entry.context theory) built.mappings));
      let source = Functional_program.build theory (Plan.functional_selection built) in
      check "the program lowers" (Functional_program.successful source);
      let generated = Generation.build ~registry:Backend.defaults ~target theory built in
      check "Rust generation succeeds" (Generation.successful generated);
      let text = match generated.candidate with
        | Some candidate -> String.concat "\n" (List.map (fun (artifact : Native.artifact) -> artifact.contents) candidate.artifacts)
        | None -> "" in
      check "each width uses its own primitive" (contains text "u16" && contains text "u64"));
  run "backend capacity chooses the OCaml containers" (fun () ->
      let (module B : Backend.S) = Option.get (Backend.find Backend.defaults Compatibility.ocaml.backend) in
      let capacity = B.unsigned_capacity ~profile:Compatibility.ocaml in
      let built = plan ~profile:Compatibility.ocaml.id (mappings ~capacity "ocaml") ["keep12"; "keep64"] in
      let storage width = Option.map (fun view -> (Mapping_unsigned.target view).storage_bits) (view built (word width)) in
      check "twelve bits use the immediate int and sixty-four bits Int64" (storage 12 = Some 63 && storage 64 = Some 64));
  run "a sum dimension is evaluated by the kernel" (fun () ->
      let built = plan (mappings "rust") ["keep_sum"] in
      let sum = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) "word (8 + 8)" in
      check "eight plus eight bits fill a u16 exactly"
        (Option.map (fun view -> (Mapping_unsigned.entry view).width, (Mapping_unsigned.target view).storage_bits)
           (view built sum) = Some (16, 16)));
  run "widths that are not static are refused precisely" (fun () ->
      let free = plan (mappings "rust") ["keep_any"; "width_any"] in
      check "a free width has no view: its word is a natural and its dictionary the width"
        (Plan.successful free);
      check "a dimension that does not evaluate is refused" (has Problem.MappingWidth (plan (mappings "rust") ["keep_single"]));
      let narrow = load "8" in
      let built = plan ~loaded:narrow (mappings ~theory:narrow.theory "rust") ["keep12"] in
      check "a width above every container is refused at the selection" (has Problem.MappingStorage built));
  finish ()
