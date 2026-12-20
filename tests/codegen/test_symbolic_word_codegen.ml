(** Words of a symbolic width are their bounded natural values, and their
    dimension dictionaries the widths the selected view family reads from
    them, so code generic over the width runs in both backends. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "SymbolicWord" {|theory SymbolicWord where
import Arithmetic.Natural.Addition
import Data.Word.Ring
open import Data.Word.Type
import Language.Extraction.Extraction
open import Sets.Finite.Dimension
open import Sets.Set.Basic

/// The width of a word, read from its dimension.
def width_any : dimension α ⇒ word α → ℕ where
  width_any value = dimension_of (univ : set α)

/// The value of a word.
def value_any : dimension α ⇒ word α → ℕ where
  value_any value = unsigned value

/// Add two words of any width, wrapping around at the width.
def add_any : dimension α ⇒ word α → word α → word α where
  add_any x y = from_natural (unsigned x + unsigned y)

/// A dimension with a chosen half width.
class dimension α ⇒ halved α where
  /// Half the width.
  half_width : set α → ℕ

/// Sixteen halves to eight.
instance halved 16 where
  def half_width : set 16 → ℕ where
    half_width = λs. 8
by auto

/// The half width of a word.
def half_any : halved α ⇒ word α → ℕ where
  half_any value = half_width (univ : set α)

/// A dimension split into a low and a high part.
class dimension α ⇒ split α where
  /// The width of the low part.
  low_width : set α → ℕ,
  /// The width of the high part.
  high_width : set α → ℕ

/// Sixteen splits into five low and eleven high.
instance split 16 where
  def low_width : set 16 → ℕ where
    low_width = λs. 5
  def high_width : set 16 → ℕ where
    high_width = λs. 11
by auto

/// A product of two dimensions splits into its two factors. Its dimension
/// superclass field is the dictionary of the product, built from the
/// factors' dictionaries.
instance (dimension α, dimension β) ⇒ split (α × β) where
  def low_width : set (α × β) → ℕ where
    low_width = λs. dimension_of (univ : set α)
  def high_width : set (α × β) → ℕ where
    high_width = λs. dimension_of (univ : set β)
by auto
|}

(* The instances of a class hierarchy are records whose superclass fields are
   schematic dictionaries, and their operations take the dimension alone. *)
let roots = ["SymbolicWord.width_any"; "SymbolicWord.value_any"; "SymbolicWord.add_any";
             "Data.Word.Ring.uminus_word.negate"; "Data.Word.Ring.additive_comm_group_word";
             "Data.Word.Type.unsigned"; "SymbolicWord.half_any"; "SymbolicWord.halved_double_double_double_double_unit";
             "SymbolicWord.split.rep_operations"; "SymbolicWord.split_double_double_double_double_unit";
             "SymbolicWord.split_product"]

let generate backend =
  let profile, runtime, natural = if backend = "rust" then Compatibility.rust.id, "graded_rational", "Natural"
    else Compatibility.ocaml.id, "Graded_rational", "natural" in
  let roles = String.concat "" (List.map (fun (role, name) -> Printf.sprintf "%s = [%S, %S]\n" role runtime name)
      ["literal", "natural_literal"; "small_literal", "natural_of_small"; "successor", "successor_natural";
       "predecessor", "predecessor_natural"; "add", "add_natural"; "subtract", "subtract_natural";
       "multiply", "multiply_natural"; "equal", "equal_natural"; "compare", "less_equal_natural";
       "divrem", "divide_remainder_natural"]) in
  let mappings = String.concat ", " (List.map (Printf.sprintf "\"Language.Extraction.Mappings.%s\"")
      ["Boolean.boolean"; "Natural.natural"; "Product.tuple"; "UnsignedWord.word_view"]) in
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///symbolic-word.toml" ~version:0
      (Printf.sprintf "version = 1\ntheories = [\"SymbolicWord\"]\nroots = [%s]\nmappings = [%s]\n[targets.test]\nprofile = %S\n[targets.test.natural]\ntype = [%S, %S]\n%scontract = \"Exact naturals\"\n"
         (String.concat ", " (List.map (Printf.sprintf "%S") roots)) mappings profile runtime natural roles))) in
  let target = List.hd parsed.targets in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend theory target) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let contains text part =
  let rec loop index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || loop (index + 1)) in
  loop 0

let () =
  run "a deeply nested ground index type is named once" (fun () ->
      let candidate = generate "rust" in
      let source = (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents in
      check "the index type of the instance at 16 has a crate-root name"
        (contains source "pub type DoubleDoubleDoubleDoubleUnit = " &&
         contains source "HalvedOperations<DoubleDoubleDoubleDoubleUnit>"));
  run "a representation writes its callable fields by their names" (fun () ->
      let candidate = generate "rust" in
      let source = (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents in
      check "the first field of a type names it, in the representation's tuple"
        (contains source "pub type OpLowWidth<T> = Rc<dyn Fn(Predicate<T>) -> Natural>;" &&
         contains source "-> (Natural, (OpLowWidth<T>, OpLowWidth<T>))" &&
         not (contains source "OpHighWidth")));
  run "an erased predicate is built by a closure with an empty body" (fun () ->
      let candidate = generate "rust" in
      let source = (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents in
      check "no closure returns the unit value explicitly"
        (contains source "| {})" && not (contains source "| ())") && not (contains source "    ()\n")));
  run "a word of symbolic width is a natural, its dimension the width" (fun () ->
      Native_client.exact_rust ~preamble:"use crate::symbolic_word::*;\n" ~client:{|
fn main() {
    let n = graded_rational::natural_literal;
    assert_eq!(width_any(n("8"), n("3")), n("8"));
    assert_eq!(value_any(n("8"), n("200")), n("200"));
    assert_eq!(add_any(n("8"), n("200"), n("100")), n("44"));
    assert_eq!(add_any(n("16"), n("200"), n("100")), n("300"));
    assert_eq!(crate::data::word::type_::unsigned(n("7")), n("7"));
    assert_eq!(half_any(halved_double_double_double_double_unit(), n("3")), n("8"));
    let (_, (low, high)) = rep_operations(split_double_double_double_double_unit());
    let low: OpLowWidth<_> = low;
    assert_eq!(low(std::rc::Rc::new(|_| ())), n("5"));
    assert_eq!(high(std::rc::Rc::new(|_| ())), n("11"));
    let (width, (low, high)) = rep_operations(split_product::<(), ()>(n("3"), n("5")));
    let low: OpLowWidth<_> = low;
    assert_eq!(width, n("15"));
    assert_eq!(low(std::rc::Rc::new(|_| ())), n("3"));
    assert_eq!(high(std::rc::Rc::new(|_| ())), n("5"));
}|} (generate "rust");
      let candidate = generate "ocaml" in
      let source = List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts in
      let unit_name = String.capitalize_ascii (Filename.chop_extension (Filename.basename source.path)) in
      Native_client.exact_ocaml ~client:("open " ^ unit_name ^ "\nopen SymbolicWord\n" ^ {|
let n = Graded_rational.natural_literal
let () =
  assert (Graded_rational.equal_natural (width_any (n "8") (n "3")) (n "8"));
  assert (Graded_rational.equal_natural (value_any (n "8") (n "200")) (n "200"));
  assert (Graded_rational.equal_natural (add_any (n "8") (n "200") (n "100")) (n "44"));
  assert (Graded_rational.equal_natural (add_any (n "16") (n "200") (n "100")) (n "300"));
  assert (Graded_rational.equal_natural (half_any halved_double_double_double_double_unit (n "3")) (n "8"));
  let (width, (low, high)) = rep_operations (split_product (n "3") (n "5")) in
  assert (Graded_rational.equal_natural width (n "15"));
  assert (Graded_rational.equal_natural (low (fun _ -> ())) (n "3"));
  assert (Graded_rational.equal_natural (high (fun _ -> ())) (n "5"))
|}) candidate);
  finish ()
