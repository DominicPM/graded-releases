(** Actual quotation of a shared prefix network, without compilation or search. *)
open Graded
open Check
open Kernel

let imports = ["Arithmetic.Natural.Addition"; "Data.Word.Bitwise"; "Data.Word.Ring";
  "Data.Word.Shift"; "Data.Word.Type"; "Function.Basic";
  "Logic.SMT.BitVector.Compilation.Counterexamples"; "Sets.Finite.Dimension"]
module Fixture = Fixture.Make (struct let theories = imports end)
let source = {|theory WordSharingClient where
import Arithmetic.Natural.Addition
import Data.Word.Bitwise
import Data.Word.Ring
import Data.Word.Shift
open import Data.Word.Type
open import Function.Basic
import Logic.SMT.BitVector.Compilation.Counterexamples
open import Sets.Finite.Dimension

/// The propagation and generation buses after all eight prefix positions.
structure prefix_signals = PrefixSignals
  /// The independent XOR propagation signal at each input position.
  propagation : word 8,
  /// The generate bus produced by the three prefix levels.
  generation : word 8

/// A three-level parallel-prefix network. Adjacent groups of one, two and
/// four positions are combined by AND/OR cells and fixed wire shifts.
def prefix_scan : word 8 → word 8 → prefix_signals where
  prefix_scan x y =
    (let p0 = x XOR y in
     let g0 = x AND y in
     let g1 = g0 OR (p0 AND (g0 << 1)) in
     let p1 = p0 AND (p0 << 1) in
     let g2 = g1 OR (p1 AND (g1 << 2)) in
     let p2 = p1 AND (p1 << 2) in
     let g4 = g2 OR (p2 AND (g2 << 4)) in
     PrefixSignals p0 g4)

/// XOR the data-propagation wires with the preceding-position carry wires.
def prefix_sum : word 8 → word 8 → word 8 where
  prefix_sum x y =
    (let wires = prefix_scan x y in
     propagation wires XOR (generation wires << 1))

|}

module Structural = Term_table

let () =
  run "quote the actual shared eight-bit prefix network without compiling it" (fun () ->
    let theory = (success (check_document Fixture.theory source)).theory in
    let signature = Theory.signature theory in
    let parse text = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory) text in
    let original = parse "prefix_sum (x : word 8) y = x + y" in
    let ctx = free_variables original in
    let control = Search_control.start Search_control.default in
    let initial = Tactics.{ctx; asl = []; ambient = []; w = original; bound = World.intuitionistic} in
    let state = Proof_state.start signature initial in
    let state = Proof_method.execute ~finish:false ~control theory state
        (script "simp only: prefix_sum.def prefix_scan.def prefix_signals.simps let_in.def")
        |> success in
    let goal = match Proof_state.goals state with
      | [goal] -> goal | _ -> failwith "prefix unfolding changed the number of goals" in
    let entry = Option.get (Reflection_registry.find (Theory.reflections theory)
      (Ident.of_string "Logic.SMT.BitVector.Compilation.Counterexamples.words")) in
    let left, _ = Syntax.destruct_equation goal.w in
    let theta = Syntax.type_match entry.carrier (type_of left) [] in
    let descriptor = Reflective_bitvectors.create ~instantiation:theta ~control ~signature entry in
    let algebra = Theory.algebra theory ~control
        ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory))) in
    let environment = Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra in
    let quotation = match Reflective_bitvectors.quote environment descriptor goal with
      | Ok quotation -> quotation | Error message -> failwith message in
    let physical = Term_nodes.create 32 and structural = Structural.create 32 in
    let occurrences = Hashtbl.create 16 in
    let role name = Reflection_registry.term entry name in
    let constructors = ["variable", 0; "numeral", 0; "conjunction", 2; "disjunction", 2;
      "exclusive_disjunction", 2; "complement", 1; "addition", 2;
      "shift_left", 1; "shift_right", 1; "subtraction", 2; "binding", 2] in
    let rec visit node =
      Search_control.step control;
      Term_nodes.replace physical node ();
      Structural.replace structural node ();
      let operation, arguments = Syntax.strip_applications node in
      let name, children = List.find (fun (name, _) -> Kernel.alpha_equal operation (role name)) constructors in
      Hashtbl.replace occurrences name (1 + Option.value (Hashtbl.find_opt occurrences name) ~default:0);
      List.iter visit (List.filteri (fun index _ -> index < children) arguments) in
    let miter = Syntax.make_applications (role "exclusive_disjunction", [quotation.left; quotation.right]) in
    visit miter;
    let count name = Option.value (Hashtbl.find_opt occurrences name) ~default:0 in
    let expanded = Hashtbl.fold (fun _ amount total -> amount + total) occurrences 0 in
    let booleans = count "conjunction" + count "disjunction" + count "exclusive_disjunction" + count "complement" in
    let shifts = count "shift_left" + count "shift_right" in
    let fresh = quotation.width * booleans + shifts + (2 * quotation.width + 1) * count "addition"
        + (3 * quotation.width + 1) * count "subtraction" + quotation.width * count "numeral" in
    let frontier = quotation.width * List.length quotation.leaves + fresh in
    Printf.eprintf "actual prefix8 quotation: expanded=%d physical=%d structural=%d inputs=%d width=%d frontier=%d\n%!"
      expanded (Term_nodes.length physical) (Structural.length structural)
      (List.length quotation.leaves) quotation.width frontier;
    check "the actual quotation retains exactly two opaque inputs" (List.length quotation.leaves = 2);
    check "only multiply referenced computed words become bindings" (expanded = 43 && Structural.length structural = 31 && count "binding" = 5);
    check "the shared network allocates each computed gate exactly once" (frontier = 135);
    check "the actual simplifier only exposes the network before quotation"
      (List.length (Proof_state.goals state) = 1 && goal.asl = [] && World.equal goal.bound World.intuitionistic));
  finish ()
