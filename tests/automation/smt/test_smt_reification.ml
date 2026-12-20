(** The engine's certificate data reified as kernel terms of the library
    datatypes: the checked evaluator runs the library's own bit-blasting
    checker and word-equation validator on them, as a reflective replay
    will, and accepts what the engine's values describe. *)
open Graded
open Kernel
open Check

module Engine = Graded_solvers.Smt_engine
module Operator = Engine.Logic.SMT.Terms.Operator
module Sort = Engine.Logic.SMT.Terms.Sort
module Bits = Engine.Logic.SMT.BitVector.Theory.Operator
module Blast = Engine.Logic.SMT.BitVector.Theory.Blast.Certificate

(* The checkers, and the theories registering the laws by which the numeral
   evaluator certifies their arithmetic on naturals in binary. *)
module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Repetition"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
     "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Decision"; "Arithmetic.Natural.Division";
     "Arithmetic.Natural.Subtraction"; "Arithmetic.Rational.Basic"; "Data.Nat.Equality";
     "Foundations.DecidableEquality"; "Logic.SMT.BitVector.Theory.Blast.Check";
     "Logic.SMT.BitVector.Theory.Rewrite.Table"] end)
let theory = Fixture.theory
let signature = Theory.signature theory
let syntax = Theory.syntax theory

let evaluator () =
  let control = Search_control.start Search_control.default in
  let algebra = Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options syntax)) in
  let environment = Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra in
  Computation.evaluator ~simplifier_work:10_000_000 environment (Tactics.mk_goal ~bound:World.choice Syntax.truth_term) []

let reification evaluator = Smt_reification.create ~signature ~numerals:(Option.get (Computation.numerals evaluator))

let number = Graded_rational.natural_of_small
let node operator arguments sort = {Engine.Logic.SMT.Terms.Table.operator; arguments = List.map number arguments; sort}
let word w = Sort.BitVector (number w)
let value_of theorem = Syntax.right_side (conclusion theorem)
let constant name = make_constant signature (name, [])
let blast name = constant ("Logic.SMT.BitVector.Theory." ^ name)

(* The engine's table of the nodes after ⊤ and ⊥, interned in order. *)
let interned nodes =
  let module Table = Engine.Logic.SMT.Terms.Table in
  Solver_control.unbudgeted (fun () ->
      List.fold_left (fun table node -> fst (Table.intern table node)) (Table.empty ()) nodes)

(* x and y of width w, the application of [f] to them, z, and the equation
   of the application with z, after ⊤ and ⊥. *)
let table f w =
  interned [node (Operator.Constant (number 0)) [] (word w); node (Operator.Constant (number 1)) [] (word w);
            node (Operator.Bits f) [2; 3] (word w); node (Operator.Constant (number 2)) [] (word w);
            node Operator.Equal [4; 5] Sort.Boolean]

(* The frontier of a blasted telescope, its fourth field: the wire after its
   last allocated one. *)
let frontier e r entries =
  let bound = number 1_000_000 in
  let certificate = Smt_reification.blast_certificate r {Blast.entries; links = []; wire_bound = bound} in
  let limits = Syntax.make_applications (constant "Logic.SMT.BitVector.Compilation.Basic.Limits",
      [Smt_reification.natural r bound; Smt_reification.natural r (number 0)]) in
  let blasted = Computation.evaluate e (Syntax.make_applications (blast "Blast.Telescope.blast",
      [limits; make_application (blast "Blast.Certificate.entries", certificate)])) in
  let _, payload = Syntax.strip_applications (value_of blasted) in
  let _, fields = Syntax.strip_applications (List.hd payload) in
  Option.get (Evaluation.natural_machine_value (Option.get (Computation.numerals e)) (List.nth fields 3))

let () =
  run "a telescope of an addition is accepted by the blasting checker" (fun () ->
      let e = evaluator () in
      let r = reification e in
      let w = 8 in
      let prefix = [Blast.Input (number 2, number w, number 1); Blast.Input (number 3, number w, number (1 + w));
                    Blast.Apply (number 4, Bits.Add, [number 0; number 1], number (1 + 2 * w))] in
      let low = frontier e r prefix in
      let entries = prefix @ [Blast.Input (number 5, number w, number low);
                              Blast.Equal (number 6, number 2, number 3, number (low + w))] in
      let variables = frontier e r entries in
      let numbering = Smt_reification.numbering r (Some (number 6) :: List.init (variables - 1) (fun _ -> None)) in
      let certificate = Smt_reification.blast_certificate r
          {Blast.entries; links = [(number 4, number 0)]; wire_bound = number variables} in
      let checked = Computation.evaluate e (Syntax.make_applications (blast "Blast.Check.blast_check",
          [Smt_reification.table r (table Bits.Add w); numbering; certificate])) in
      let k = match Syntax.strip_applications (value_of checked) with
        | _, [k] -> k
        | _ -> failwith "the blasting checker refused the telescope" in
      (* The link joins the equation's one output wire, the last allocated,
         to its atom, the variable 0: [¬0; w] forwards. *)
      let link = Smt_reification.clause r [Engine.Negative (number 0); Engine.Positive (number (variables - 1))] in
      let accepted = Computation.evaluate e (Syntax.make_applications (blast "Blast.Check.blast_valid",
          [k; link; Smt_reification.blast_lemma r (Engine.Link (number 0, true))])) in
      check "the link leaf is valid" (alpha_equal (value_of accepted) (constant "Data.Boolean.Basic.True")));
  run "an equation decided by linear forms is validated at width sixteen" (fun () ->
      let e = evaluator () in
      let r = reification e in
      let commuted = interned [node (Operator.Constant (number 0)) [] (word 16); node (Operator.Constant (number 1)) [] (word 16);
                               node (Operator.Bits Bits.Add) [2; 3] (word 16); node (Operator.Bits Bits.Add) [3; 2] (word 16);
                               node Operator.Equal [4; 5] Sort.Boolean] in
      let decided = Computation.evaluate e (Syntax.make_applications (blast "Rewrite.Table.validate_equation",
          [Smt_reification.table r commuted; Smt_reification.clause r [Engine.Positive (number 6)]])) in
      check "x + y = y + x holds" (alpha_equal (value_of decided) (constant "Data.Boolean.Basic.True")));
  run "a rational numeral node is reified as the rational's value" (fun () ->
      let e = evaluator () in
      let r = reification e in
      let half = Option.get (Graded_rational.make (Z.of_int (-3)) (Graded_rational.natural_of_small 2)) in
      match Syntax.strip_applications (Smt_reification.operator r (Operator.Numeral half)) with
      | Constant (symbol, _), [value] ->
          check "the operator is a numeral" (symbol.name = "Logic.SMT.Terms.Operator.Numeral");
          check "its value is -3/2"
            (Evaluation.numeral_decimal (Option.get (Computation.numerals e)) value = Some "-3/2")
      | _ -> check "the operator is a numeral applied to its value" false);
  finish ()
