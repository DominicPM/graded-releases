(** A selected view's own encode and decode become native conversions between
    its storage and the natural model, at the widths of a bit and a byte. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in find 0

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "ViewConversions" ({|theory ViewConversions where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
import Arithmetic.Natural.Division
open import Data.Boolean.Basic
open import Data.Word.Type
import Language.Extraction.Extraction
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Sets.Finite.Dimension
|} ^ Word_views.declaration ~width:1 ~rust:"8" ~ocaml:"63" ()
  ^ Word_views.declaration ~width:8 ~rust:"8" ~ocaml:"63" () ^ {|
/// The value of a byte.
def byte_value : word 8 → ℕ where
  byte_value value = unsigned value

/// Twice the value of a byte, computed over the naturals.
def double_value : word 8 → ℕ where
  double_value value = unsigned value + unsigned value

/// The value of a bit.
def bit_value : word 1 → ℕ where
  bit_value value = unsigned value

/// A Boolean as a bit.
fun bit_of : bool → word 1 where
  bit_of False = from_natural Zero |
  bit_of True = from_natural (Suc Zero)

/// A computed natural as a byte.
def byte_of : ℕ → word 8 where
  byte_of n = from_natural n
|})

let roots = List.map (( ^ ) "ViewConversions.") ["byte_value"; "double_value"; "bit_value"; "bit_of"]

let generate ?(roots = roots) backend =
  let profile, runtime, natural = if backend = "rust" then Compatibility.rust.id, "graded_rational", "Natural"
    else Compatibility.ocaml.id, "Graded_rational", "natural" in
  let roles = String.concat "" (List.map (fun (role, name) -> Printf.sprintf "%s = [%S, %S]\n" role runtime name)
      ["literal", "natural_literal"; "small_literal", "natural_of_small"; "add", "add_natural";
       "equal", "equal_natural"]) in
  let mappings = String.concat ", " (List.map (Printf.sprintf "%S")
      ["Language.Extraction.Mappings.Boolean.boolean"; "Language.Extraction.Mappings.Natural.natural";
       "Language.Extraction.Mappings.Product.tuple"; "ViewConversions.word_1"; "ViewConversions.word_8"]) in
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///view-conversions.toml" ~version:0
      (Printf.sprintf "version = 1\ntheories = [\"ViewConversions\"]\nroots = [%s]\nmappings = [%s]\n[targets.test]\nprofile = %S\n[targets.test.natural]\ntype = [%S, %S]\n%scontract = \"Exact naturals\"\n"
         (String.concat ", " (List.map (Printf.sprintf "%S") roots)) mappings profile runtime natural roles))) in
  let target = List.hd parsed.targets in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend theory target) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  Generation.build ~registry:Backend.defaults ~target theory plan

let candidate generated =
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.Generation.problems));
  Option.get generated.Generation.candidate

let source (candidate : Native.candidate) =
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents

let () =
  run "a view's own encode and decode are native conversions" (fun () ->
      let rust = candidate (generate "rust") and ocaml = candidate (generate "ocaml") in
      List.iter (fun (candidate : Native.candidate) ->
          check "the conversions are an explicit external assumption"
            (List.exists (fun assumption -> contains assumption "own encode and decode") candidate.assumptions))
        [rust; ocaml];
      check "Rust widens a byte to the small literal's u64" (contains (source rust) "natural_of_small(u64::from(");
      Native_client.exact_rust ~client:{|
fn main() {
    let n = graded_rational::natural_of_small;
    assert_eq!(byte_value(200u8), n(200));
    assert_eq!(byte_value(255u8), n(255));
    assert_eq!(double_value(200u8), n(400));
    assert_eq!(bit_value(1u8), n(1));
    // Raw storage bits above the width are not part of the bit.
    assert_eq!(bit_value(6u8), n(0));
    assert_eq!(bit_of(false), 0u8);
    assert_eq!(bit_of(true), 1u8);
}|} rust;
      let unit_name = String.capitalize_ascii (Filename.chop_extension (Filename.basename
          (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) ocaml.artifacts).path)) in
      Native_client.exact_ocaml ~client:("open " ^ unit_name ^ "\n" ^ {|
let n = Graded_rational.natural_of_small
let same left right = Graded_rational.equal_natural left right
let () =
  assert (same (byte_value 200) (n 200));
  assert (same (byte_value 255) (n 255));
  assert (same (double_value 200) (n 400));
  assert (same (bit_value 1) (n 1));
  assert (same (bit_value 6) (n 0));
  assert (bit_of false = 0);
  assert (bit_of true = 1)
|}) ocaml);
  run "decoding a computed natural needs a native reading of the model" (fun () ->
      List.iter (fun backend ->
          let generated = generate ~roots:["ViewConversions.byte_of"] backend in
          check "the computed decode is refused, not guessed"
            (Option.is_none generated.Generation.candidate && List.exists (fun (problem : Problem.t) ->
                 contains problem.message "native reading") generated.problems)) ["rust"; "ocaml"]);
  finish ()
