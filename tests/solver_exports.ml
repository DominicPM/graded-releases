(** The library's certifying solvers, exported as the solver codegen tests
    and the checked-in OCaml solvers export them. *)
open Graded
open Graded_codegen

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

(* Retain the exact checked source inventory for a monitored solver export.
   The generated header records its digest, so a checked-in native artifact
   names the source snapshots from which it was regenerated. *)
let load_export foundation name text =
  let loader, entry = Library_fixture.load_with foundation name text in
  entry.theory,
  List.map (fun (_, (entry : Theory_loader.entry)) -> entry.theory)
    (Theory_loader.entries loader),
  Source_inventory.of_loader loader

(* The SAT solver's client: the mappings and the recursion package its
   export needs. *)
let sat_client = lazy (load_export (Foundation.create (Bootstrap.create ())) "SatClient" {|theory SatClient where
import Language.Extraction.Mappings.Array
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List
import Language.Extraction.Mappings.Maybe
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion
import Logic.Propositional.SAT.CDCL.Solver
import Logic.Propositional.SAT.Certify
import Logic.Propositional.SAT.Problem
|})

(* The linear arithmetic solvers' client: their instances at the
   rationals. *)
let smt_client = lazy (load_export (Foundation.create (Bootstrap.create ())) "SmtClient" {|theory SmtClient where
import Language.Extraction.Mappings.Array
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List
import Language.Extraction.Mappings.Maybe
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion
open import Algebra.LinearInequalities.Sparse.Certificate
open import Arithmetic.Integer.Basic
import Arithmetic.Integer.Equality
import Arithmetic.Integer.Representative
open import Arithmetic.Natural.Decision
open import Arithmetic.Rational.Basic
import Arithmetic.Rational.Order
import Arithmetic.Rational.Representative
open import Data.Array.Basic
open import Data.Boolean.Basic
import Data.Boolean.Equality
open import Data.List.Basic
open import Data.List.Deduplicate
open import Data.Maybe.Basic
open import Logic.Propositional.CNF.Basic
open import Logic.Propositional.SAT.Certify
open import Logic.Propositional.SAT.Problem
open import Logic.SMT.Solver
import Logic.SMT.Syntax as Syntax
open import Logic.SMT.Theory
open import Order.Linear

/// The formula solver for linear arithmetic at the rationals.
def solve_rational_formula : ℕ → ℕ → ℕ → array (constraint ℕ ℚ) → Syntax.formula ℕ → answer (array ℚ) (list (ℚ × literal ℕ)) where
  solve_rational_formula pivots variables fuel atoms p = solve_arithmetic_formula pivots variables fuel atoms p

/// A small computation at the rationals using each operation the solver
/// reaches: the reciprocal of the difference plus one when the first is at
/// most the second, and otherwise the negated product plus zero.
def rational_probe : ℚ → ℚ → ℚ where
  rational_probe x y = (if x ≤? y then reciprocal (x - y) + 1 else -(x ⋅ y) + 0)
|})

(* Checked integer search and refutation-tree replay are specialized to
   natural variable identifiers. The Graded driver owns the ordering and
   selection policy; native callers supply only the exact variables, rows and
   named bounds, and never an unchecked model candidate. *)
let integer_search_client = lazy (load_export (Foundation.create (Bootstrap.create ())) "IntegerSearchClient" {|theory IntegerSearchClient where
open import Algebra.LinearInequalities.Integer.Certificate
open import Algebra.LinearInequalities.Integer.Search.Driver
open import Algebra.LinearInequalities.Integer.Search.RefutationTree
open import Algebra.LinearInequalities.Integer.Search.Repair
open import Algebra.LinearInequalities.Integer.Search.Result
open import Algebra.LinearInequalities.Sparse.Certificate
open import Arithmetic.Integer.Basic
import Arithmetic.Integer.Representative
open import Arithmetic.Natural.Basic
import Arithmetic.Natural.Decision
open import Data.Boolean.Basic
open import Data.List.Basic
import Data.Nat.Equality
import Language.Extraction.Mappings.Array
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List
import Language.Extraction.Mappings.Maybe
import Language.Extraction.Mappings.Natural
import Language.Extraction.Mappings.Product
import Language.Extraction.Recursion

/// Try projection and modular substitution before branching over
/// the supplied variables. Every refutation uses the original rows.
def search_natural :
    integer_search_limits → list ℕ → list (constraint ℕ ℤ) →
    search_result (refutation_tree ℕ) ℕ
where
  search_natural limits variables rows =
    numbered_search limits variables rows

/// Check every leaf of a proposed numbered integer refutation tree.
def check_tree_natural :
    list (constraint ℕ ℤ) → refutation_tree ℕ → bool
where
  check_tree_natural rows tree = check_tree rows tree

/// Search for an integer model with densely numbered variables.
def model_natural : ℕ → ℕ → list (constraint ℕ ℤ) → bool where
  model_natural fuel size rows = model_found fuel size rows
|})

(* The rationals as the runtime's exact rationals: the quotient carrier and
   each operation the solver reaches, every one with the representative law
   that justifies it and an explicit external contract. With [constants],
   as in OCaml, the runtime's zero and one are values, not functions. *)
let rational_tables ?(constants = false) ?(projection = false) runtime rational =
  Printf.sprintf {|
[targets.test.types."Arithmetic.Rational.Basic.rat"]
path = [%S, %S]
contract = "The runtime's normalised rationals represent the source quotient"
|} runtime rational ^
  (if not projection then "" else Printf.sprintf {|[targets.test.operations."Arithmetic.Rational.Basic.fraction"]
path = [%S, "of_representative"]
contract = "The runtime's rational of a representative (a, d) is the source class of a / (d + 1)"
[targets.test.quotients."Arithmetic.Rational.Basic.fraction"]
type = "Arithmetic.Rational.Basic.rat"
|} runtime) ^
  String.concat "" (List.map (fun (operation, target, law, contract) -> Printf.sprintf {|[targets.test.operations.%S]
path = [%S, %S]
contract = %S
%s[targets.test.quotients.%S]
type = "Arithmetic.Rational.Basic.rat"
law = %S
|} operation runtime target contract
      (if constants && List.mem target ["zero"; "one"] then "kind = \"constant\"\n" else "") operation law) [
    "Arithmetic.Rational.Basic.addition", "add", "Arithmetic.Rational.Representative.rational_addition_representative",
      "The runtime's addition implements the source addition of rationals";
    "Arithmetic.Rational.Basic.negation", "negate", "Arithmetic.Rational.Representative.rational_negation_representative",
      "The runtime's negation implements the source negation of rationals";
    "Arithmetic.Rational.Basic.zero_rat.zero_value", "zero", "Arithmetic.Rational.Representative.rational_zero_representative",
      "The runtime's zero is the source rational zero";
    "Arithmetic.Rational.Basic.one_rat.one_value", "one", "Arithmetic.Rational.Representative.rational_one_representative",
      "The runtime's one is the source rational one";
    "Arithmetic.Rational.Basic.reciprocal", "reciprocal", "Arithmetic.Rational.Basic.reciprocal.spec",
      "The runtime's reciprocal implements the source reciprocal, which takes zero to zero";
    "Arithmetic.Rational.Basic.multiplication", "multiply", "Arithmetic.Rational.Representative.rational_multiplication_representative",
      "The runtime's multiplication implements the source multiplication of rationals";
    "Arithmetic.Rational.Order.at_most_test", "less_equal", "Arithmetic.Rational.Representative.rational_at_most_representative",
      "The runtime's comparison decides the source order of rationals"])

(* The integer quotient carrier and every source operation covered by the
   representative interface. Each external implementation remains an explicit
   assumption of generated native code, while the listed law checks that its
   source operation is well-defined on representatives. *)
let integer_tables ?(constants = false) ?(euclidean = true)
    ?(natural_embedding = "integer_of_natural") runtime integer =
  Printf.sprintf {|
[targets.test.types."Arithmetic.Integer.Basic.int"]
path = [%S, %S]
contract = "The runtime's arbitrary-precision integers represent the source integer quotient"
|} runtime integer ^
  String.concat "" (List.map (fun (operation, target, law, contract) -> Printf.sprintf {|[targets.test.operations.%S]
path = [%S, %S]
contract = %S
%s[targets.test.quotients.%S]
type = "Arithmetic.Integer.Basic.int"
law = %S
|} operation runtime target contract
      (if constants && List.mem target ["zero_integer"; "one_integer"] then "kind = \"constant\"\n" else "") operation law)
    (List.filter (fun (operation, _, _, _) ->
       euclidean || not (List.mem operation
         ["Arithmetic.Integer.Division.euclidean_quotient";
          "Arithmetic.Integer.Division.modulo_int.remainder"])) [
    "Arithmetic.Integer.Basic.addition", "add_integer", "Arithmetic.Integer.Representative.integer_addition_representative",
      "The runtime's addition implements source integer addition";
    "Arithmetic.Integer.Basic.multiplication", "multiply_integer", "Arithmetic.Integer.Representative.integer_multiplication_representative",
      "The runtime's multiplication implements source integer multiplication";
    "Arithmetic.Integer.Basic.negation", "negate_integer", "Arithmetic.Integer.Representative.integer_negation_representative",
      "The runtime's negation implements source integer negation";
    "Arithmetic.Integer.Basic.zero_int.zero_value", "zero_integer", "Arithmetic.Integer.Representative.integer_zero_representative",
      "The runtime's zero is source integer zero";
    "Arithmetic.Integer.Basic.one_int.one_value", "one_integer", "Arithmetic.Integer.Representative.integer_one_representative",
      "The runtime's one is source integer one";
    "Arithmetic.Integer.Order.of_nat", natural_embedding, "Arithmetic.Integer.Representative.natural_integer_representative",
      "The runtime embeds an exact natural as the corresponding source integer";
    "Arithmetic.Integer.Order.at_most", "less_equal_integer", "Arithmetic.Integer.Representative.integer_at_most_representative",
      "The runtime's comparison decides the source integer order";
    "Arithmetic.Integer.Equality.equality_test", "equal_integer", "Arithmetic.Integer.Representative.integer_equality_representative",
      "The runtime's equality test decides source integer equality";
    "Arithmetic.Integer.Absolute.magnitude", "magnitude_integer", "Arithmetic.Integer.Representative.integer_magnitude_representative",
      "The runtime's magnitude returns the exact source natural magnitude";
    "Arithmetic.Integer.Division.euclidean_quotient", "euclidean_quotient_integer", "Arithmetic.Integer.Representative.integer_euclidean_quotient_representative",
      "The runtime implements total Euclidean quotient, returning zero at divisor zero";
    "Arithmetic.Integer.Division.modulo_int.remainder", "euclidean_remainder_integer", "Arithmetic.Integer.Representative.integer_euclidean_remainder_representative",
      "The runtime implements total Euclidean remainder, returning the dividend at divisor zero";
    "Arithmetic.Integer.Floored.floored_quotient", "floored_quotient_integer", "Arithmetic.Integer.Representative.integer_floored_quotient_representative",
      "The runtime implements total floored quotient, returning zero at divisor zero";
    "Arithmetic.Integer.Floored.floored_remainder", "floored_remainder_integer", "Arithmetic.Integer.Representative.integer_floored_remainder_representative",
      "The runtime implements total floored remainder, returning the dividend at divisor zero"]))

(* OCaml reads and updates arrays through the slot among the natural
   [operations], the quoted path of their module. *)
let slot backend operations = if backend = "ocaml" then Printf.sprintf "slot = [%s, \"natural_slot\"]\n" operations else ""

(* The export of the SAT solver's [roots] to Rust, with the naturals of the
   shared exact runtime. *)
let sat ?(forbid_clones = true) roots =
  let theory, contexts, inputs = Lazy.force sat_client in
  let profile = Compatibility.rust.id in
  let text = Printf.sprintf {|version = 1
max_steps = 100000000
theories = ["SatClient"]
roots = [%s]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Product.tuple", "Language.Extraction.Mappings.Maybe.option", "Language.Extraction.Mappings.Natural.natural", "Language.Extraction.Mappings.List.list", "Language.Extraction.Mappings.Array.array"]
[targets.test]
profile = %S
[targets.test.options]
forbid_clones = %B
[targets.test.natural]
type = ["graded_rational", "Natural"]
literal = ["graded_rational", "natural_literal"]
small_literal = ["graded_rational", "natural_of_small"]
successor = ["graded_rational", "successor_natural"]
predecessor = ["graded_rational", "predecessor_natural"]
add = ["graded_rational", "add_natural"]
subtract = ["graded_rational", "subtract_natural"]
multiply = ["graded_rational", "multiply_natural"]
equal = ["graded_rational", "equal_natural"]
compare = ["graded_rational", "less_equal_natural"]
divrem = ["graded_rational", "divide_remainder_natural"]
index = ["graded_rational", "natural_index"]
of_index = ["graded_rational", "natural_of_index"]
contract = "Exact unbounded naturals under the documented runtime contract"
|} (String.concat ", " (List.map (Printf.sprintf "%S") roots)) profile forbid_clones in
  let config = chosen (Profile.parse (Source.make ~uri:"memory:///sat-solver.toml" ~version:0 text)) in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend:"rust" theory (List.hd config.targets)) in
  let implementations = chosen (Profile.implementation_selection theory config (List.hd config.targets)) in
  (* Give each phase the same budget as the production CDCL export. *)
  let control () = Search_control.start {Search_control.default with max_steps = config.max_steps} in
  let plan = Plan.build ~control:(control ()) ~implementations ~inputs ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  Generation.build ~control:(control ()) ~registry:Backend.defaults ~target theory plan

(* The export of the SMT solvers' roots to [backend], with the naturals of
   the shared exact runtime and the rationals described by [tables]; the
   Rust target forbids copies when [forbid_clones] holds, and [step] is the
   OCaml export's work hook. *)
let smt_from client name ?inputs ?(backend = "rust") ?(forbid_clones = true) ?step ?(equation_table = false) ?(tables = "") roots =
  if backend <> "ocaml" && Option.is_some step then
    invalid_arg "SMT work hooks are supported only by the OCaml export";
  let theory, contexts = Lazy.force client in
  let profile, runtime, natural = if backend = "rust" then Compatibility.rust.id, "graded_rational", "Natural"
    else Compatibility.ocaml.id, "Graded_rational", "natural" in
  let operations = Printf.sprintf "%S" runtime in
  let options = if backend = "rust" then Printf.sprintf "[targets.test.options]\nforbid_clones = %B\n" forbid_clones else
      Option.fold ~none:"" ~some:(fun path -> "[targets.test.options]\nstep = ["
          ^ String.concat ", " (List.map (Printf.sprintf "%S") path) ^ "]\n"
          ^ (if equation_table then "equation_table = true\n" else "")) step in
  let text = Printf.sprintf {|version = 1
max_steps = 40000000
theories = [%S]
roots = [%s]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.Product.tuple", "Language.Extraction.Mappings.Maybe.option", "Language.Extraction.Mappings.Natural.natural", "Language.Extraction.Mappings.List.list", "Language.Extraction.Mappings.Array.array"]
[targets.test]
profile = %S
%s[targets.test.natural]
type = [%S, %S]
literal = [%s, "natural_literal"]
small_literal = [%s, "natural_of_small"]
successor = [%s, "successor_natural"]
predecessor = [%s, "predecessor_natural"]
add = [%s, "add_natural"]
subtract = [%s, "subtract_natural"]
multiply = [%s, "multiply_natural"]
equal = [%s, "equal_natural"]
compare = [%s, "less_equal_natural"]
divrem = [%s, "divide_remainder_natural"]
index = [%s, "natural_index"]
of_index = [%s, "natural_of_index"]
%scontract = "Exact unbounded naturals under the documented runtime contract"
%s|} name (String.concat ", " (List.map (Printf.sprintf "%S") roots)) profile options runtime
      natural operations operations operations operations operations operations operations operations operations
      operations operations operations (slot backend operations) tables in
  let config = chosen (Profile.parse (Source.make ~uri:"memory:///smt-solver.toml" ~version:0 text)) in
  (* Use the profile's budget when checking the native mappings and
     quotient laws as well as when planning and generating the code. *)
  let control () = Search_control.start {Search_control.default with max_steps = config.max_steps} in
  let mappings, target = chosen (Mapping_configuration.assemble ~control:(control ()) ~backend theory (List.hd config.targets)) in
  let implementations = chosen (Profile.implementation_selection theory config (List.hd config.targets)) in
  let operations, target = chosen (Quotient_configuration.assemble ~control:(control ()) ~implementations ~contexts theory ~mappings target) in
  let plan = Plan.build ?inputs ~implementations ~control:(control ()) ~mappings ~operations ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  Generation.build ~control:(control ()) ~registry:Backend.defaults ~target theory plan

let smt ?backend ?forbid_clones ?tables roots =
  let theory, contexts, inputs = Lazy.force smt_client in
  smt_from (lazy (theory, contexts)) "SmtClient" ~inputs
    ?backend ?forbid_clones ?tables roots

let integers () =
  let theory, contexts, inputs = Lazy.force integer_search_client in
  smt_from (lazy (theory, contexts)) "IntegerSearchClient" ~inputs ~backend:"ocaml"
    ~step:["Solver_control"; "step"] ~equation_table:true
    ~tables:(integer_tables ~constants:true ~euclidean:false
      "Graded_rational" "integer")
    ["IntegerSearchClient.search_natural";
     "IntegerSearchClient.check_tree_natural";
     "IntegerSearchClient.model_natural"]

(* The checked-in solvers that a test, not a profile, generates: the
   implementation and interface each begin with a line naming that test. *)
let compare_candidate ~test role (candidate : Native.candidate) =
  let header = Printf.sprintf "(* Generated; regenerate with GRADED_UPDATE_EXPECTED=1 \
    ../_build/default/tests/%s.exe, run from tests. *)\n" test in
  let artifact kind = (List.find (fun (artifact : Native.artifact) -> artifact.role = kind) candidate.artifacts).contents in
  Solver_profile.compare role
    [".ml", header ^ artifact Source; ".mli", header ^ artifact Interface;
     ".assumptions", Solver_profile.assumptions candidate.assumptions;
     ".equations", (List.find (fun (artifact : Native.artifact) ->
         Filename.check_suffix artifact.path ".equations") candidate.artifacts).contents]

let compare_checked_in ~test role candidate =
  compare_candidate ~test role candidate

let compare_checked_generation ~test role (generated : Generation.t) =
  let candidate = Option.get generated.candidate in
  let contains text part =
    let rec find index =
      index + String.length part <= String.length text &&
      (String.sub text index (String.length part) = part || find (index + 1)) in
    find 0 in
  let artifact kind = (List.find (fun (artifact : Native.artifact) -> artifact.role = kind) candidate.artifacts).contents in
  Check.check (Printf.sprintf "%s was generated from captured checked inputs" role)
    (Option.is_some generated.plan.inputs);
  List.iter (fun (kind, contents) ->
      Check.check (Printf.sprintf "%s %s records the digest of what it implements" role kind)
        (contains contents "BLAKE2b-256 digest of the checked definitions and laws it implements:"))
    ["implementation", artifact Source; "interface", artifact Interface];
  compare_candidate ~test role candidate
