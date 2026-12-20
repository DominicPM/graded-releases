(** Real library quotient arithmetic, checked through representative laws
    and executed only under explicit external model contracts. *)
open Graded
open Graded_codegen
open Kernel
open Check

let fixture = {|theory RationalProbe where
open import Algebra.Semiring
open import Arithmetic.Integer.Basic as Integer
open import Arithmetic.Integer.Order as IntegerOrder
open import Arithmetic.Integer.Representative
open import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Algebra
open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Decision
open import Arithmetic.Rational.Basic as Rational
open import Arithmetic.Rational.Order as RationalOrder
open import Arithmetic.Rational.Representative
open import Data.Boolean.Basic
open import Data.Product.Basic
open import Order.Linear
import Language.Extraction.Recursion
import Language.Extraction.Mappings.Boolean

def compute_multiply : ℚ → ℚ → ℚ where compute_multiply a b = Rational.multiplication a b
def compute_add : ℚ → ℚ → ℚ where compute_add a b = Rational.addition a b
def compute_compare : ℚ → ℚ → bool where compute_compare x y = RationalOrder.at_most_test x y
def compute_embed : ℕ → ℤ where compute_embed n = IntegerOrder.of_nat n
def compute_embed_zero : ℤ where compute_embed_zero = IntegerOrder.of_nat Zero
|}
let layout = {|
 [targets.native.symbols."RationalProbe.compute_compare"]
 modules = []
 [targets.native.symbols."Arithmetic.Integer.Order.decidable_order_int.compare"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Natural.Decision.at_most"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Natural.Decision.decidable_order_nat.compare"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Integer.Representative.integer_representative_at_most"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Rational.Representative.rational_representative_at_most"]
 visibility = "private"
 modules = []
 [targets.native.symbols."RationalProbe.compute_add"]
 modules = []
 [targets.native.symbols."Arithmetic.Integer.Basic.plus_int.add"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Rational.Basic.positive"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Integer.Representative.natural_representative"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Integer.Representative.integer_representative_add"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Rational.Representative.rational_representative_add"]
 visibility = "private"
 modules = []
 [targets.native.symbols."RationalProbe.compute_multiply"]
 modules = []
 [targets.native.symbols."Arithmetic.Integer.Basic.times_int.multiply"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Prelude.Addition.plus_nat.add"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Natural.Basic.mul"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Natural.Basic.times_nat.multiply"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Rational.Basic.denominator_product"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Integer.Representative.integer_representative_multiply"]
 visibility = "private"
 modules = []
 [targets.native.symbols."Arithmetic.Rational.Representative.rational_representative_multiply"]
 visibility = "private"
 modules = []
 [targets.native.datatypes."nat"]
 visibility = "private"
 modules = []
 [targets.native.datatypes."int × nat"]
 generic = true
 visibility = "private"
 modules = []
|}
let ocaml_interface = {|
type integer
type rational
val make : int -> int -> rational
val parts : rational -> int * int
val multiply_integer : integer -> integer -> integer
val add_integer : integer -> integer -> integer
val embed_natural : unit list -> integer
val multiply_rational : rational -> rational -> rational
val add_rational : rational -> rational -> rational
val integer_less_equal : integer -> integer -> bool
val less_equal : rational -> rational -> bool
|}
let ocaml_model = {|
type integer = bool * unit list
type rational = integer * unit list
let rec units n = if n = 0 then [] else () :: units (n - 1)
let product a b = List.concat_map (fun () -> b) a
let make n d =
  if d <= 0 then invalid_arg "positive denominator required";
  ((n < 0, units (abs n)), units (d - 1))
let parts ((negative, magnitude), denominator) =
  let n = List.length magnitude in (if negative then -n else n), List.length denominator + 1
let multiply_integer (a, x) (b, y) = (a <> b, product x y)
let rec subtract x y = match x, y with a, [] -> a | _ :: a, _ :: b -> subtract a b | [], _ -> []
let add_integer (sx, x) (sy, y) =
  if sx = sy then sx, x @ y else if List.length x >= List.length y then sx, subtract x y else sy, subtract y x
let embed_natural n = false, n
let multiply_rational (x, a) (y, b) = (multiply_integer x y, a @ b @ product a b)
let add_rational (x, a) (y, b) =
  (add_integer (multiply_integer x (false, () :: b)) (multiply_integer y (false, () :: a)), a @ b @ product a b)
let integer_less_equal (sx, x) (sy, y) =
  let sx = sx && x <> [] and sy = sy && y <> [] in
  if sx <> sy then sx else if sx then List.length x >= List.length y else List.length x <= List.length y
let less_equal (x, a) (y, b) = integer_less_equal (multiply_integer x (false, () :: b)) (multiply_integer y (false, () :: a))
|}
let rust_client = {|
mod model {
    #[derive(Clone)]
    pub struct Integer { negative: bool, magnitude: Vec<()> }
    #[derive(Clone)]
    pub struct Rational { numerator: Integer, denominator_minus_one: Vec<()> }
    impl Rational {
        pub fn make(n: i32, d: usize) -> Self {
            assert!(d > 0);
            Self { numerator: Integer { negative: n < 0, magnitude: vec![(); n.unsigned_abs() as usize] },
                   denominator_minus_one: vec![(); d - 1] }
        }
        pub fn parts(&self) -> (i32, usize) {
            let n = self.numerator.magnitude.len() as i32;
            (if self.numerator.negative { -n } else { n }, self.denominator_minus_one.len() + 1)
        }
    }
    pub fn multiply_integer(x: Integer, y: Integer) -> Integer {
        Integer { negative: x.negative != y.negative, magnitude: vec![(); x.magnitude.len() * y.magnitude.len()] }
    }
    pub fn add_integer(x: Integer, y: Integer) -> Integer {
        let a = x.magnitude.len(); let b = y.magnitude.len();
        if x.negative == y.negative { Integer { negative: x.negative, magnitude: vec![(); a + b] } }
        else if a >= b { Integer { negative: x.negative, magnitude: vec![(); a - b] } }
        else { Integer { negative: y.negative, magnitude: vec![(); b - a] } }
    }
    pub fn embed_natural(n: Vec<()>) -> Integer { Integer { negative: false, magnitude: n } }
    pub fn integer_less_equal(x: Integer, y: Integer) -> bool {
        let sx = x.negative && !x.magnitude.is_empty();
        let sy = y.negative && !y.magnitude.is_empty();
        if sx != sy { sx }
        else if sx { x.magnitude.len() >= y.magnitude.len() } else { x.magnitude.len() <= y.magnitude.len() }
    }
    pub fn less_equal(x: Rational, y: Rational) -> bool {
        let dx = Integer { negative: false, magnitude: vec![(); x.denominator_minus_one.len() + 1] };
        let dy = Integer { negative: false, magnitude: vec![(); y.denominator_minus_one.len() + 1] };
        integer_less_equal(multiply_integer(x.numerator, dy), multiply_integer(y.numerator, dx))
    }
    pub fn add_rational(x: Rational, y: Rational) -> Rational {
        let dx = Integer { negative: false, magnitude: vec![(); x.denominator_minus_one.len() + 1] };
        let dy = Integer { negative: false, magnitude: vec![(); y.denominator_minus_one.len() + 1] };
        Rational { numerator: add_integer(multiply_integer(x.numerator, dy), multiply_integer(y.numerator, dx)),
                   denominator_minus_one: vec![(); (x.denominator_minus_one.len() + 1) * (y.denominator_minus_one.len() + 1) - 1] }
    }
    pub fn multiply_rational(x: Rational, y: Rational) -> Rational {
        Rational { numerator: multiply_integer(x.numerator, y.numerator),
                   denominator_minus_one: vec![(); (x.denominator_minus_one.len() + 1) * (y.denominator_minus_one.len() + 1) - 1] }
    }
}
fn main() {
    assert!(compute_compare(model::Rational::make(-1, 3), model::Rational::make(-1, 4)));
    assert!(!compute_compare(model::Rational::make(-1, 4), model::Rational::make(-1, 3)));
    assert!(compute_compare(model::Rational::make(1, 2), model::Rational::make(2, 4)));
    assert_eq!(compute_add(model::Rational::make(-2, 3), model::Rational::make(5, 7)).parts(), (1, 21));
    assert_eq!(compute_add(model::Rational::make(12, 11), model::Rational::make(-13, 9)).parts(), (-35, 99));
    assert_eq!(compute_multiply(model::Rational::make(-2, 3), model::Rational::make(5, 7)).parts(), (-10, 21));
    assert_eq!(compute_multiply(model::Rational::make(12, 11), model::Rational::make(-13, 9)).parts(), (-156, 99));
}
|}
let ocaml_client = {|
let () =
  assert (compute_compare (Model.make (-1) 3) (Model.make (-1) 4));
  assert (not (compute_compare (Model.make (-1) 4) (Model.make (-1) 3)));
  assert (compute_compare (Model.make 1 2) (Model.make 2 4));
  assert (Model.parts (compute_add (Model.make (-2) 3) (Model.make 5 7)) = (1, 21));
  assert (Model.parts (compute_add (Model.make 12 11) (Model.make (-13) 9)) = (-35, 99));
  assert (Model.parts (compute_multiply (Model.make (-2) 3) (Model.make 5 7)) = (-10, 21));
  assert (Model.parts (compute_multiply (Model.make 12 11) (Model.make (-13) 9)) = (-156, 99))
|}
let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in
  find 0
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

(* The production bindings use optional external dependencies. This separate
   gate makes their compiler/package requirements explicit, while the ordinary
   native-codegen tests remain self-contained. *)
let production_runtime backend candidate =
  if backend = "rust" then
    Native_client.exact_rust ~preamble:{|
mod model {
    pub use graded_rational::Rational;
    pub use graded_rational::add as add_rational;
    pub use graded_rational::multiply as multiply_rational;
    pub use graded_rational::less_equal;
}
|} ~client:{|
fn main() {
    let value = |n: i32, d: u64| model::Rational::new(n.into(), d.into()).unwrap();
    assert!(compute_compare(value(-1, 3), value(-1, 4)));
    assert!(!compute_compare(value(-1, 4), value(-1, 3)));
    assert!(compute_compare(value(1, 2), value(2, 4)));
    assert_eq!(compute_add(value(-2, 3), value(5, 7)), value(1, 21));
    assert_eq!(compute_multiply(value(-2, 3), value(5, 7)), value(-10, 21));
    let big: graded_rational::Integer = "10000000000000000000000000000000000000000000000000000".parse().unwrap();
    let result = compute_add(model::Rational::from_integer(big.clone()), value(1, 3));
    assert_eq!(result, model::Rational::new(big * 3.into() + 1.into(), 3u64.into()).unwrap());
}
|} candidate
  else Native_client.exact_ocaml ~support:["model", {|
type rational = Graded_rational.rational
val add_rational : rational -> rational -> rational
val multiply_rational : rational -> rational -> rational
val less_equal : rational -> rational -> bool
|}, {|
type rational = Graded_rational.rational
let add_rational = Graded_rational.add
let multiply_rational = Graded_rational.multiply
let less_equal = Graded_rational.less_equal
|}] ~client:{|
let value n d =
  let open Graded_rational in
  Option.get (make (Z.of_int n) (Option.get (natural_of_integer (Z.of_int d))))
let () =
  assert (Graded.compute_compare (value (-1) 3) (value (-1) 4));
  assert (not (Graded.compute_compare (value (-1) 4) (value (-1) 3)));
  assert (Graded.compute_compare (value 1 2) (value 2 4));
  assert (Graded_rational.equal (Graded.compute_add (value (-2) 3) (value 5 7)) (value 1 21));
  assert (Graded_rational.equal (Graded.compute_multiply (value (-2) 3) (value 5 7)) (value (-10) 21));
  let big = Z.of_string "10000000000000000000000000000000000000000000000000000" in
  let actual = Graded.compute_add (Graded_rational.from_integer big) (value 1 3) in
  let expected = Option.get (Graded_rational.make (Z.add (Z.mul big (Z.of_int 3)) Z.one)
      (Option.get (Graded_rational.natural_of_integer (Z.of_int 3)))) in
  assert (Graded_rational.equal actual expected)
|} candidate
let () =
  run "library quotient arithmetic executes with explicit models" (fun () ->
      let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "RationalProbe" fixture in
      let theory = loaded.theory and contexts = List.map snd loaded.dependencies in
      let parse text = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) text in
      let integer = Option.get (Source_quotient.find theory (parse "Arithmetic.Integer.Basic.int")) in
      let embedding = make_constant (Theory.signature theory) ("Arithmetic.Integer.Order.of_nat", []) in
      let law = List.hd (Theory.fact theory (Ident.of_string "Arithmetic.Integer.Representative.natural_integer_representative")).theorems in
      check "an assumed embedding equation cannot replace source evidence"
        (Result.is_error (Source_quotient_operation.create theory ~quotient:integer ~operation:embedding ~law:(assume (conclusion law))));
      let embedding = chosen (Source_quotient_operation.create theory ~quotient:integer ~operation:embedding ~law) in
      check "natural-to-integer embedding has checked direct input and representative helper"
        (match Source_quotient_operation.arguments embedding, Source_quotient_operation.helper embedding with
         | [Direct variable], Some _ -> type_equal (type_of variable) (parse "nat") | _ -> false);
      List.iter (fun (ty, operation, law) ->
          let quotient = Option.get (Source_quotient.find theory (parse ty)) in
          let operation = make_constant (Theory.signature theory) (operation, []) in
          let law = List.hd (Theory.fact theory (Ident.of_string law)).theorems in
          let receipt = chosen (Source_quotient_operation.create theory ~quotient ~operation ~law) in
          check "library comparison retains a checked direct Boolean result"
            (not (Source_quotient_operation.projected_result receipt) &&
             type_equal (Source_quotient_operation.result_type receipt) (parse "bool") &&
             Option.is_some (Source_quotient_operation.helper receipt)))
        ["Arithmetic.Integer.Basic.int", "Arithmetic.Integer.Order.at_most", "Arithmetic.Integer.Representative.integer_at_most_representative";
         "Arithmetic.Rational.Basic.rat", "Arithmetic.Rational.Order.at_most_test", "Arithmetic.Rational.Representative.rational_at_most_representative"];
      let names = ["Arithmetic.Integer.Basic.int", "Arithmetic.Integer.Basic.multiplication", "Arithmetic.Integer.Representative.integer_multiplication_representative", "multiply_integer";
                   "Arithmetic.Integer.Basic.int", "Arithmetic.Integer.Basic.addition", "Arithmetic.Integer.Representative.integer_addition_representative", "add_integer";
                   "Arithmetic.Integer.Basic.int", "Arithmetic.Integer.Order.of_nat", "Arithmetic.Integer.Representative.natural_integer_representative", "embed_natural";
                   "Arithmetic.Rational.Basic.rat", "Arithmetic.Rational.Basic.multiplication", "Arithmetic.Rational.Representative.rational_multiplication_representative", "multiply_rational";
                   "Arithmetic.Rational.Basic.rat", "Arithmetic.Rational.Basic.addition", "Arithmetic.Rational.Representative.rational_addition_representative", "add_rational";
                   "Arithmetic.Integer.Basic.int", "Arithmetic.Integer.Order.at_most", "Arithmetic.Integer.Representative.integer_at_most_representative", "integer_less_equal";
                   "Arithmetic.Rational.Basic.rat", "Arithmetic.Rational.Order.at_most_test", "Arithmetic.Rational.Representative.rational_at_most_representative", "less_equal"] in
      let receipts = List.map (fun (ty, operation, law, _) ->
          let quotient = Option.get (Source_quotient.find theory (parse ty)) in
          let operation = make_constant (Theory.signature theory) (operation, []) in
          let law = List.hd (Theory.fact theory (Ident.of_string law)).theorems in
          chosen (Source_quotient_operation.create theory ~quotient ~operation ~law)) names in
      List.iter (fun (profile, backend) ->
          let rust = backend = "rust" in
          let carrier_contract name : Mapping.contract = {label = "external " ^ name ^ " carrier";
            statement = "The external carrier represents the corresponding source quotient"; source = None} in
          let representations = List.map (fun (ty, native) ->
              let target = if rust then ["crate"; "model"; String.capitalize_ascii native] else ["Model"; native] in
              chosen (Mapping.external_representation (Theory.signature theory) ~source_type:(parse ty)
                  ~target ~contract:(carrier_contract native)))
              ["Arithmetic.Integer.Basic.int", "integer"; "Arithmetic.Rational.Basic.rat", "rational"] in
          let operation_contract name : Mapping.contract = {label = "external " ^ name;
            statement = (if name = "embed_natural" then
                "The pure embedding maps a unary natural of length n to integer n under the selected integer model"
              else "The pure external operation implements its checked source operation under the selected value models"); source = None} in
          let mapped_operations = List.map (fun (_, source, _, name) ->
              let source = make_constant (Theory.signature theory) (source, []) in
              let target = if rust then ["crate"; "model"; name] else ["Model"; name] in
              chosen (Mapping.external_operation (Theory.signature theory) ~source ~target ~kind:Mapping.Function ~contract:(operation_contract name))) names in
          let mappings = chosen (Mapping.make ~operations:mapped_operations ~representations) |> fun mappings ->
            Presentations.mappings ~base:mappings ~backend theory [Presentations.boolean] in
          let missing_embed = chosen (Mapping.make ~representations ~operations:(List.filter (fun (operation : Mapping.operation) ->
              not (term_equal operation.source (Source_quotient_operation.operation embedding))) mapped_operations)) in
          check "the proof-only embedding still requires its operation contract"
            (match Functional_operation.with_quotients ~contexts theory ~mappings:missing_embed receipts (Functional_operation.empty ()) with
             | Error problems -> List.exists (fun (problem : Problem.t) -> problem.code = Problem.QuotientOperationMapping) problems
             | Ok _ -> false);
          let operations = chosen (Functional_operation.with_quotients ~contexts theory ~mappings receipts (Functional_operation.empty ())) in
          let plan = Plan.build ~mappings ~operations ~registry:Backend.defaults ~profile ~contexts theory ["RationalProbe.compute_multiply"; "RationalProbe.compute_add"; "RationalProbe.compute_compare"] in
          if not (Plan.successful plan) then failwith (Plan.text plan);
          let omitted = List.filter_map (fun (symbol : Plan.symbol) ->
              if Symbol_reference.name symbol.constant = "Arithmetic.Integer.Representative.natural_representative" then None else
                Some (Functional_program.symbol ?implementation:symbol.implementation ?normalisation:symbol.normalisation
                  ?specialisation:symbol.specialisation ?documentation:symbol.documentation ?context:symbol.context
                  ~admission:Functional_program.Admitted ~constructor:symbol.constructor ~equations:symbol.equations
                  ~problems:symbol.problems symbol.constant)) plan.symbols in
          let incomplete = Functional_program.request_with_contexts ~contexts ~roots:plan.roots ~symbols:omitted ~problems:[]
            |> Functional_program.with_mappings mappings |> Functional_program.with_operations operations
            |> Functional_program.build theory in
          check "the proof-only natural representative helper is still required"
            (not (Functional_program.successful incomplete) && List.exists (fun (item : Functional_program.item) ->
                List.exists (fun (problem : Problem.t) -> problem.code = Problem.IrDependency) item.problems) incomplete.items);
          let text = Printf.sprintf "version = 1\ntheories = [\"RationalProbe\"]\nroots = [\"RationalProbe.compute_multiply\", \"RationalProbe.compute_add\", \"RationalProbe.compute_compare\"]\n[targets.native]\nprofile = %S\n%s" profile layout in
          let config = chosen (Profile.parse (Source.make ~uri:"memory:///rational.toml" ~version:0 text)) in
          let embed_source = Source_quotient_operation.operation embedding in
          let embed_operation = List.find (fun (operation : Mapping.operation) -> term_equal operation.source embed_source) mapped_operations in
          let integer_representation = List.find (fun (representation : Mapping.representation) -> type_equal representation.source_type integer.ty) representations in
          let embed_mappings = chosen (Mapping.make ~operations:[embed_operation] ~representations:[integer_representation]) in
          let embed_selection = chosen (Functional_operation.with_quotients ~contexts theory ~mappings:embed_mappings [embedding] (Functional_operation.empty ())) in
          let embed_plan = Plan.build ~mappings:embed_mappings ~operations:embed_selection ~registry:Backend.defaults ~profile ~contexts theory ["RationalProbe.compute_embed_zero"] in
          if not (Plan.successful embed_plan) then failwith (Plan.text embed_plan);
          let embed_text = Printf.sprintf {|version = 1
 theories = ["RationalProbe"]
 roots = ["RationalProbe.compute_embed_zero"]
 [targets.native]
 profile = %S
 [targets.native.symbols."RationalProbe.compute_embed_zero"]
 modules = []
 [targets.native.symbols."Arithmetic.Integer.Representative.natural_representative"]
 visibility = "private"
 modules = []
 [targets.native.datatypes."nat"]
 visibility = "private"
 modules = []
 [targets.native.datatypes."nat × nat"]
 generic = true
 visibility = "private"
 modules = []
 |} profile in
          let embed_config = chosen (Profile.parse (Source.make ~uri:"memory:///embed.toml" ~version:0 embed_text)) in
          let embed_generation = Generation.build ~registry:Backend.defaults ~target:(List.hd embed_config.targets) theory embed_plan in
          check "a runtime natural embedding without a native natural ABI is refused"
            (not (Generation.successful embed_generation) && List.exists (fun (problem : Problem.t) ->
                 problem.code = Problem.FunctionalMappingRepresentation) embed_generation.problems);
          let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd config.targets) theory plan in
          if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
          let candidate = Option.get generated.candidate in
          let source = String.concat "\n" (List.filter_map (fun (artifact : Native.artifact) ->
              if artifact.role = Native.Source then Some artifact.contents else None) candidate.artifacts) in
          check "proof-only quotient representative helpers are not emitted"
            (not (contains source "rational_representative_multiply") &&
             not (contains source "integer_representative_multiply") &&
             not (contains source "rational_representative_add") &&
             not (contains source "integer_representative_add") &&
             not (contains source "natural_representative"));
          let admitted = Option.get generated.functional in
          check "proof-only helpers remain in the operational admission program"
            (List.exists (fun (definition : Functional_program.definition) ->
                Symbol_reference.name definition.code.source = "Arithmetic.Rational.Representative.rational_representative_multiply") admitted.order);
          check "proof-only helpers are not reported as serialized"
            (not (List.exists (fun (event : Functional_native.event) ->
                event.state = Functional_native.Serialized &&
                Symbol_reference.name event.constant = "Arithmetic.Rational.Representative.rational_representative_multiply") generated.native_states));
          check "all source operation and carrier obligations remain explicit"
            (List.for_all (fun name -> List.mem (Mapping.obligation (carrier_contract name)) candidate.assumptions) ["integer"; "rational"] &&
             List.for_all (fun (_, _, _, name) -> List.mem (Mapping.obligation (operation_contract name)) candidate.assumptions) names);
          production_runtime backend candidate;
          if rust then Native_client.rust ~client:rust_client candidate
          else Native_client.ocaml ~support:["model", ocaml_interface, ocaml_model] ~client:ocaml_client candidate)
        [Compatibility.rust.id, "rust"; Compatibility.ocaml.id, "ocaml"]);
  finish ()
