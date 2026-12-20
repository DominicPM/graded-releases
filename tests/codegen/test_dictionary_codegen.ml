(** Class dictionaries in native code: a class's dictionary type is the
    comprehension of the lawful bundles of its operations, presented by its
    operations record, so class-generic functions take their dictionaries
    as ordinary arguments. A proposition-valued operation is never
    evaluated, and is presented by the function returning the unit value; so
    is a set, a comprehension of predicates, such as the universe a class
    operation reads its type from. A specification computes by the equations
    a [code] lemma proves of it, and a class's operations record is read
    by its representation map. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "DictionaryClient" {|theory DictionaryClient where
open import Data.Boolean.Basic
import Data.Boolean.Equality
open import Data.Sum.Basic
open import Data.Word.Type
open import Foundations.DecidableEquality
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
import Language.Extraction.Mappings.UnsignedWord
open import Language.Extraction.Recursion
open import Sets.Finite.Dimension
open import Sets.Set.Basic

/// A shade, light or dark, and if light then perhaps bright.
data shade = Light bool | Dark
  deriving eq

/// A value in a box.
data box α = Box α
  deriving eq

/// Whether two values pass the test of their type's equality.
def same : eq α ⇒ α → α → bool where same x y = x == y

/// Types with a value to fall back on.
class fallback α where
  /// The value to fall back on.
  default_value : α

/// The fallback of a shade is the dark one.
instance fallback shade where
  def default_value : shade where default_value = Dark
by truth

/// The value itself, specified rather than defined.
specification kept : fallback α ⇒ α → α where kept x = x
  by (unique; (witness (λd : fallback α. λx : α. x) | intro); repeat (intro | ext); simp)

/// Keeping a value computes as the value itself.
lemma kept_code [code]:
    fixes α : {fallback}
      and x : α
    shows kept x = x
by (simp add: kept.spec)

/// The value itself when the flag holds, and the fallback otherwise.
def pick : fallback α ⇒ bool → α → α where
  pick flag x = (if flag then x else default_value)

/// Whether a value equals either of two others.
def either_same : eq α ⇒ α → α → α → bool where
  either_same x y z = (if x == y then True else x == z)

/// Types with a comparison and a test of it.
class ranking α where
  /// Whether the first value ranks at most the second.
  at_most : α → α → prop,
  /// The test of the comparison.
  at_most_test : α → α → bool

/// The dark shade ranks below the light ones.
instance ranking shade where
  def at_most : shade → shade → prop where at_most x y = (x = Dark ∨ y ≠ Dark)
  def at_most_test : shade → shade → bool where
    at_most_test x y = (if x == Dark then True else (if y == Dark then False else True))
by truth

/// The lower of two values, by the test of their comparison.
def lower : ranking α ⇒ α → α → α where
  lower x y = (if at_most_test x y then x else y)

/// Types with a flag read from a set of the type.
class flagged α where
  /// The flag of the type.
  flag_of : set α → bool

/// Shades are flagged.
instance flagged shade where
  def flag_of : set shade → bool where flag_of = λs. True
by truth

/// The flag of a value's type, read from its universe.
def flag : flagged α ⇒ α → bool where
  flag x = flag_of (univ : set α)

/// The width of a pair of words laid side by side, read from the universe of
/// the sum of their dimensions.
def joint_width : (dimension α, dimension β) ⇒ word α → word β → ℕ where
  joint_width x y = dimension_of (univ : set (α + β))
|}

let roots = List.map (( ^ ) "DictionaryClient.") ["same"; "either_same"; "eq_shade.equal"; "eq_box.equal"; "eq_shade"; "eq_box"; "pick"; "fallback_shade";
  "lower"; "ranking_shade"; "flag"; "flagged_shade"; "kept"; "fallback.rep_operations"]

let target backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///dictionary.toml" ~version:0
      (Printf.sprintf "version = 1\ntheories = [\"DictionaryClient\"]\nroots = [%s]\n[targets.test]\nprofile = %S\n"
         (String.concat ", " (List.map (Printf.sprintf "%S") roots)) profile))) in
  profile, List.hd parsed.targets

let generate backend =
  let profile, target = target backend in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let source (candidate : Native.candidate) =
  String.concat "\n" (List.filter_map (fun (artifact : Native.artifact) ->
      if artifact.role = Native.Source then Some artifact.contents else None) candidate.artifacts)

let contains text fragment =
  let length = String.length fragment in
  let rec scan index = index + length <= String.length text &&
    (String.sub text index length = fragment || scan (index + 1)) in
  scan 0

(* The corpus presentation of words of symbolic width: exact naturals, with a
   dimension's dictionary presented by its size. *)
let generate_mapped () =
  let module_name = "graded_rational" in
  let text = Printf.sprintf {|version = 1
theories = ["DictionaryClient"]
roots = ["DictionaryClient.joint_width"]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Natural.natural", "Language.Extraction.Mappings.Product.tuple", "Language.Extraction.Mappings.UnsignedWord.word_view"]
[targets.test]
profile = %S
[targets.test.natural]
type = [%S, "Natural"]
literal = [%S, "natural_literal"]
successor = [%S, "successor_natural"]
predecessor = [%S, "predecessor_natural"]
add = [%S, "add_natural"]
subtract = [%S, "subtract_natural"]
multiply = [%S, "multiply_natural"]
equal = [%S, "equal_natural"]
compare = [%S, "less_equal_natural"]
divrem = [%S, "divide_remainder_natural"]
contract = "Exact unbounded naturals under the documented runtime contract"
|} Compatibility.rust.id module_name module_name module_name module_name module_name module_name module_name module_name module_name module_name in
  let config = chosen (Profile.parse (Source.make ~uri:"memory:///dictionary-mapped.toml" ~version:0 text)) in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend:"rust" theory (List.hd config.targets)) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory
      ["DictionaryClient.joint_width"] in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let () =
  run "an erased value indexed only by a presented carrier's dimensions is written at the unit type" (fun () ->
      let rust = generate_mapped () in
      check "the erased universe of the dimensions' sum has unit type arguments"
        (contains (source rust) "|_argument: Sum<(), ()>| {}");
      Native_client.exact_rust ~client:{|fn main() {
    let n = graded_rational::natural_of_small;
    assert_eq!(joint_width(n(3), n(5), n(1), n(2)), n(8));
}|} rust);
  run "a class's dictionary type is a subtype over its operations record" (fun () ->
      let ty = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) "eq shade" in
      check "the dictionary type is found" (Option.is_some (Source_subtype.find theory ty)));
  run "class-generic functions take their dictionaries as arguments" (fun () ->
      let ocaml = generate "ocaml" and rust = generate "rust" in
      check "the dictionary is a value of the operations record"
        (contains (source ocaml) "let same eq_a x y =" && contains (source rust) "pub fn same<T>(eq_a: EqOperations");
      check "an instance is the record of its operations, built from its context's dictionaries"
        (contains (source ocaml) "let eq_box eq_a = Foundations.DecidableEquality.Eq.Mk_operations (equal eq_a)"
         && contains (source rust) "pub fn eq_box<T: Clone + 'static>(eq_a: EqOperations");
      check "the operations records of two classes of one theory are named after their classes"
        (contains (source rust) "pub enum FallbackOperations<" && contains (source rust) "pub enum RankingOperations<");
      check "a shared closure overflows the constructor it is the sole field of, as rustfmt lays it out"
        (contains (source rust) "MkOperations(Rc::new(|argument: Shade, argument_1: Shade| {\n");
      check "a proposition-valued operation is the function returning the unit value"
        (contains (source ocaml) "fun _ _ -> ()" && contains (source rust) "|_argument: Shade, _argument_1: Shade| {}");
      check "an erased predicate is written through its crate-root alias"
        (contains (source rust) "pub type Predicate<T> = Rc<dyn Fn(T)>;" &&
         contains (source rust) "Rc<dyn Fn(Predicate<T>) -> Bool>" &&
         not (contains (source rust) "Rc<dyn Fn(Rc<dyn Fn(T)>)"));

      Native_client.ocaml ~client:{|let () =
  let shades = eq_shade in
  let boxes = eq_box eq_shade in
  assert (same boxes (Box Dark) (Box Dark) = True && same boxes (Box Dark) (Box (Light False)) = False);
  assert (pick fallback_shade False (Light True) = Dark && pick fallback_shade True (Light True) = Light True);
  assert (same shades Dark Dark = True && same shades Dark (Light True) = False);
  assert (either_same shades Dark (Light True) Dark = True);
  assert (either_same shades (Light False) (Light True) Dark = False);
  assert (equal shades (Box (Light True)) (Box (Light True)) = True);
  assert (equal shades (Box (Light True)) (Box (Light False)) = False);
  assert (lower ranking_shade (Light True) Dark = Dark && lower ranking_shade Dark (Light True) = Dark);
  assert (flag flagged_shade Dark = True);
  assert (kept fallback_shade Dark = Dark)|} ocaml;
      Native_client.rust ~client:{|fn main() {
    let shades = eq_shade();
    let boxes = eq_box(shades.clone());
    assert!(matches!(same(boxes.clone(), Box(Shade::Dark), Box(Shade::Dark)), Bool::True));
    assert!(matches!(same(boxes, Box(Shade::Dark), Box(Shade::Light(Bool::False))), Bool::False));
    assert!(matches!(pick(fallback_shade(), Bool::False, Shade::Light(Bool::True)), Shade::Dark));
    assert!(matches!(same(shades.clone(), Shade::Dark, Shade::Dark), Bool::True));
    assert!(matches!(same(shades.clone(), Shade::Dark, Shade::Light(Bool::True)), Bool::False));
    assert!(matches!(either_same(shades.clone(), Shade::Dark, Shade::Light(Bool::True), Shade::Dark), Bool::True));
    assert!(matches!(either_same(shades.clone(), Shade::Light(Bool::False), Shade::Light(Bool::True), Shade::Dark), Bool::False));
    assert!(matches!(equal(shades.clone(), Box(Shade::Light(Bool::True)), Box(Shade::Light(Bool::True))), Bool::True));
    assert!(matches!(equal(shades, Box(Shade::Light(Bool::True)), Box(Shade::Light(Bool::False))), Bool::False));
    assert!(matches!(lower(ranking_shade(), Shade::Light(Bool::True), Shade::Dark), Shade::Dark));
    assert!(matches!(lower(ranking_shade(), Shade::Dark, Shade::Light(Bool::True)), Shade::Dark));
    assert!(matches!(flag(flagged_shade(), Shade::Dark), Bool::True));
    assert!(matches!(kept(fallback_shade(), Shade::Dark), Shade::Dark));
}|} rust);
  finish ()
