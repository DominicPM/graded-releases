(** Arithmetic refutation certificates over quoted problems replay to
    kernel proofs of falsity from exactly their assertions: a Farkas
    combination over the rationals, the fixed axiom of an integer quotient
    by a positive numeral, proved from the laws its carrier registers, with
    a Farkas combination, an integer branch tree whose split refutes a
    problem with only a rational solution, a degree-two product certificate
    over the integers and over the rationals, the split of an equation into
    its two comparisons, in each polarity, and two nodes that denote one
    kernel atom, as a comparison that the engine interns for a split may
    denote a quoted one. A Farkas combination against a bound written as a
    fraction replays with the field's inverse law registered or not. The
    leaf gate passes their arithmetic leaves only with the goal's laws,
    counts them in the certificate type's order, and passes a quotient by a
    divisor term. *)
open Graded
open Check

module Engine = Graded_solvers.Smt_engine
module SMT = Engine.Logic.SMT
module Table = SMT.Terms.Table
module Operator = SMT.Terms.Operator
module Sort = SMT.Terms.Sort
module Basic = SMT.Certificate.Basic
module LRAT = Engine.Logic.Propositional.CNF.Proof.LRAT
module Nonlinear = SMT.Nonlinear.Certificate
module Positivstellensatz = Engine.Algebra.LinearInequalities.Sparse.Positivstellensatz.Basic
module Split = Engine.Algebra.LinearInequalities.Integer.Split

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Field.Basic"; "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring";
     "Arithmetic.Integer.Basic"; "Arithmetic.Integer.Discrete"; "Arithmetic.Integer.Division";
     "Arithmetic.Integer.Order"; "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order";
     "Order.Linear"] end)

let opened = List.fold_left (fun theory namespace ->
    fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) Fixture.theory
    ["Arithmetic.Integer.Basic"; "Arithmetic.Integer.Division"; "Arithmetic.Integer.Order";
     "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"]

(* A fraction n / d is folded into its coefficient by d ⋅ d⁻¹ = 1, the
   field law registered here as the library registers it where it is
   needed; [opened] registers no such law, and replay evaluates the closed
   equation instead. *)
let theory =
  fst (Theory.apply opened (Command.Attributes
                              {name = Ident.of_string "Algebra.Field.Basic.mul_inverse_cancel";
                               attributes = [Attribute.Algebra]}))
let syntax = Theory.syntax theory
let signature = Theory.signature theory
let parse text = Parser.parse_term syntax ~scope:(Theory.scope theory) text
let control () = Search_control.start {Search_control.default with max_steps = 10_000_000}
let environment ?(theory = theory) () =
  Theory.algebra theory ~control:(control ()) ~show:(Printer.string_of_term (Printer.options syntax))
let number = Graded_rational.natural_of_small

(* The bit-blasting telescope of a refutation that blasts nothing. *)
let no_blast = {SMT.BitVector.Theory.Blast.Certificate.entries = []; links = []; wire_bound = number 0}
let one = Graded_rational.from_integer (Z.of_int 1)
let two = Graded_rational.from_integer (Z.of_int 2)
let limits = {Linear_weights.max_inputs = 64; max_variables = 64; max_terms = 1024; max_weights = 64;
              max_bits = 256; max_intermediate_bits = 1024}

let quotation ?theory context =
  let environment = environment ?theory () in
  let carrier ty = Result.to_option
      (Linear_arithmetic.ordered_carrier environment ~context ~bound:World.intuitionistic ty) in
  environment, Smt_terms.create ~control:(control ()) ~signature ~carrier ()

(* x < y and y < x over the rationals are refuted by the Farkas
   combination of both with weight one. Variables 0 and 1 are the
   assertions. *)
let rational_refutation () =
  let assertions = List.map parse ["(x : ℚ) < y"; "(y : ℚ) < x"] in
  let context =
    List.sort_uniq Kernel.alpha_compare (List.concat_map Kernel.free_variables assertions) in
  let environment, quotation = quotation context in
  let positions = List.map (Smt_terms.quote quotation) assertions in
  let weighted = List.map (fun position -> one, Engine.Positive (number position)) positions in
  let certificate = Basic.Refutation ([], [], no_blast,
    [LRAT.Lemma (number 2, [Engine.Negative (number 0); Engine.Negative (number 1)], Basic.Farkas weighted);
     LRAT.Add (number 3, [], [number 0; number 1; number 2])]) in
  environment, quotation, context,
  List.map2 (fun position assertion -> position, Conversion.assumption assertion) positions assertions,
  assertions, certificate

(* x < 2 ⋅ (x div 2) is refuted by the first axiom of the quotient t =
   x div 2, x - 2 ⋅ t ≥ 0, which the certificate's added comparison states,
   and a Farkas combination of the two. Variable 0 is the assertion and 1
   the axiom's comparison. *)
let quotient_refutation () =
  let assertion = parse "(x : ℤ) < 2 ⋅ (x div 2)" in
  let context = Kernel.free_variables assertion in
  let environment, quotation = quotation context in
  let asserted = Smt_terms.quote quotation assertion in
  let quotient = Smt_terms.quote quotation (parse "(x : ℤ) div 2") in
  let remainder = Smt_terms.quote quotation (parse "(x : ℤ) - 2 ⋅ (x div 2)") in
  let zero = Smt_terms.quote quotation (parse "(0 : ℤ)") in
  let axiom = Smt_terms.size quotation in
  let added = [{Table.operator = Operator.GreaterEqual; arguments = [number remainder; number zero]; sort = Sort.Boolean}] in
  let certificate = Basic.Refutation (added, [Some (number axiom)], no_blast,
    [LRAT.Lemma (number 1, [Engine.Positive (number 1)], Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number quotient, number 0)));
     LRAT.Lemma (number 2, [Engine.Negative (number 0); Engine.Negative (number 1)],
              Basic.Farkas [(one, Engine.Positive (number asserted)); (one, Engine.Positive (number axiom))]);
     LRAT.Add (number 3, [], [number 0; number 1; number 2])]) in
  environment, quotation, context, [asserted, Conversion.assumption assertion], assertion, certificate

(* 2 ⋅ x ≤ 1 and 1 ≤ 2 ⋅ x hold only at x = 1/2. The split x ≤ 0 or
   1 ≤ x refutes each branch by a Farkas leaf over the branch's
   hypotheses: the two negated literals at positions 0 and 1, then the
   split's constraint at 2. Variables 0 and 1 are the assertions. *)
let branch_refutation () =
  let assertions = List.map parse ["(2 : ℤ) ⋅ x ≤ 1"; "(1 : ℤ) ≤ 2 ⋅ x"] in
  let context =
    List.sort_uniq Kernel.alpha_compare (List.concat_map Kernel.free_variables assertions) in
  let environment, quotation = quotation context in
  let positions = List.map (Smt_terms.quote quotation) assertions in
  let x = Smt_terms.quote quotation (parse "(x : ℤ)") in
  let tree = Split.Split ([(number x, Z.one)], Z.zero,
      Split.Leaf [(one, number 1); (two, number 2)],
      Split.Leaf [(one, number 0); (two, number 2)]) in
  let certificate = Basic.Refutation ([], [], no_blast,
    [LRAT.Lemma (number 2, [Engine.Negative (number 0); Engine.Negative (number 1)], Basic.Integer tree);
     LRAT.Add (number 3, [], [number 0; number 1; number 2])]) in
  environment, quotation, context,
  List.map2 (fun position assertion -> position, Conversion.assumption assertion) positions assertions,
  assertions, certificate

(* 0 ≤ x, 0 ≤ y and x ⋅ y < 0 are refuted by the product of the first two
   hypotheses, 0 ≤ x ⋅ y, against the third, and over the rationals
   4 ⋅ (x ⋅ x) < 4 ⋅ x - 1 by four times the square of x - 1/2, whose
   fractional constant replay folds into a coefficient. The checker reads a
   product node as a leaf, so each certificate also weights its
   definition, which replay needs no fact for. Both products have two
   factors, so the leaves name no tail positions. *)
let product_refutation ~rational () =
  let sources = if rational then ["(4 : ℚ) ⋅ (x ⋅ x) < 4 ⋅ x - 1"]
    else ["(0 : ℤ) ≤ x"; "(0 : ℤ) ≤ y"; "(x : ℤ) ⋅ y < 0"] in
  let assertions = List.map parse sources in
  let context =
    List.sort_uniq Kernel.alpha_compare (List.concat_map Kernel.free_variables assertions) in
  let environment, quotation = quotation context in
  let positions = List.map (Smt_terms.quote quotation) assertions in
  let product = Smt_terms.quote quotation (parse (if rational then "(x : ℚ) ⋅ x" else "(x : ℤ) ⋅ y")) in
  let x = Smt_terms.quote quotation (parse (if rational then "(x : ℚ)" else "(x : ℤ)")) in
  let half = Graded_rational.divide one two and four = Graded_rational.from_integer (Z.of_int 4) in
  let leaf = if rational then
      {Positivstellensatz.linear_weights = [(one, number 0)]; product_weights = [];
       equation_multiples = []; square_weights = [(four, ([(number x, one)], Graded_rational.negate half))];
       definition_weights = [(Graded_rational.negate four, number product)]}
    else
      {Positivstellensatz.linear_weights = [(one, number 2)]; product_weights = [(one, (number 0, number 1))];
       equation_multiples = []; square_weights = [];
       definition_weights = [(Graded_rational.negate one, number product)]} in
  let count = List.length positions in
  let literals = List.init count (fun variable -> Engine.Negative (number variable)) in
  let certificate = Basic.Refutation ([], [], no_blast,
    [LRAT.Lemma (number count, literals, Basic.Product {Nonlinear.leaf_certificate = leaf; tail_positions = []});
     LRAT.Add (number (count + 1), [], List.init (count + 1) number)]) in
  environment, quotation, context,
  List.map2 (fun position assertion -> position, Conversion.assumption assertion) positions assertions,
  assertions, certificate

(* The definitional lemma [k] of the node at [at]. *)
let definition at k = Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number at, number k))

(* x = y and y < x ∨ x < y over the rationals are refuted through the
   positive clauses of the split of the equation e, ¬e ∨ x ≤ y and
   ¬e ∨ x ≥ y, whose comparisons the certificate adds as the engine
   interns them, the definitional clause of the disjunction, and a Farkas
   lemma against each disjunct. Variables 0 and 1 are the assertions, 2
   and 3 the comparisons and 4 and 5 the disjuncts. *)
let trichotomy_refutation () =
  let assertions = List.map parse ["(x : ℚ) = y"; "(y : ℚ) < x ∨ x < y"] in
  let context =
    List.sort_uniq Kernel.alpha_compare (List.concat_map Kernel.free_variables assertions) in
  let environment, quotation = quotation context in
  let positions = List.map (Smt_terms.quote quotation) assertions in
  let at text = Smt_terms.quote quotation (parse text) in
  let equation = at "(x : ℚ) = y" and disjunction = at "(y : ℚ) < x ∨ x < y" in
  let x = at "(x : ℚ)" and y = at "(y : ℚ)" in
  let greater = at "(y : ℚ) < x" and less = at "(x : ℚ) < y" in
  let below = Smt_terms.size quotation in
  let above = below + 1 in
  let comparison operator = {Table.operator; arguments = [number x; number y]; sort = Sort.Boolean} in
  let certificate = Basic.Refutation ([comparison Operator.LessEqual; comparison Operator.GreaterEqual],
    List.map (fun at -> Some (number at)) [below; above; greater; less], no_blast,
    [LRAT.Lemma (number 2, [Engine.Negative (number 0); Engine.Positive (number 2)], definition equation 0);
     LRAT.Lemma (number 3, [Engine.Negative (number 0); Engine.Positive (number 3)], definition equation 1);
     LRAT.Lemma (number 4, [Engine.Negative (number 1); Engine.Positive (number 4); Engine.Positive (number 5)],
              definition disjunction 0);
     LRAT.Lemma (number 5, [Engine.Negative (number 2); Engine.Negative (number 4)],
              Basic.Farkas [(one, Engine.Positive (number below)); (one, Engine.Positive (number greater))]);
     LRAT.Lemma (number 6, [Engine.Negative (number 3); Engine.Negative (number 5)],
              Basic.Farkas [(one, Engine.Positive (number above)); (one, Engine.Positive (number less))]);
     LRAT.Add (number 7, [], List.map number [0; 1; 2; 3; 5; 6; 4])]) in
  environment, quotation, context,
  List.map2 (fun position assertion -> position, Conversion.assumption assertion) positions assertions,
  assertions, certificate

(* ¬(x = y), x ≤ y and ¬(x < y) over the integers are refuted through the
   negative clause of the split of the equation e, e ∨ ¬(x ≤ y) ∨ ¬(x ≥ y),
   by which x ≠ y is x < y or y < x; a Farkas lemma derives x ≥ y, which
   the certificate adds, from ¬(x < y). Variables 0 to 2 are the
   assertions, 3 the equation, 4 the strict comparison and 5 the added
   one. *)
let antisymmetry_refutation () =
  let assertions = List.map parse ["¬ ((x : ℤ) = y)"; "(x : ℤ) ≤ y"; "¬ ((x : ℤ) < y)"] in
  let context =
    List.sort_uniq Kernel.alpha_compare (List.concat_map Kernel.free_variables assertions) in
  let environment, quotation = quotation context in
  let positions = List.map (Smt_terms.quote quotation) assertions in
  let at text = Smt_terms.quote quotation (parse text) in
  let distinct = at "¬ ((x : ℤ) = y)" and equation = at "(x : ℤ) = y" in
  let not_less = at "¬ ((x : ℤ) < y)" and less = at "(x : ℤ) < y" in
  let x = at "(x : ℤ)" and y = at "(y : ℤ)" in
  let above = Smt_terms.size quotation in
  let added = [{Table.operator = Operator.GreaterEqual; arguments = [number x; number y]; sort = Sort.Boolean}] in
  let certificate = Basic.Refutation (added, List.map (fun at -> Some (number at)) [equation; less; above],
    no_blast,
    [LRAT.Lemma (number 3, [Engine.Negative (number 0); Engine.Negative (number 3)], definition distinct 0);
     LRAT.Lemma (number 4, [Engine.Negative (number 2); Engine.Negative (number 4)], definition not_less 0);
     LRAT.Lemma (number 5, [Engine.Positive (number 4); Engine.Positive (number 5)],
              Basic.Farkas [(one, Engine.Negative (number less)); (one, Engine.Negative (number above))]);
     LRAT.Lemma (number 6, [Engine.Positive (number 3); Engine.Negative (number 1); Engine.Negative (number 5)],
              definition equation 2);
     LRAT.Add (number 7, [], List.map number [0; 3; 2; 4; 5; 1; 6])]) in
  environment, quotation, context,
  List.map2 (fun position assertion -> position, Conversion.assumption assertion) positions assertions,
  assertions, certificate

(* y ≤ x and x < y over the rationals, with the comparison x ≥ y that the
   engine interns for a split, which denotes y ≤ x too. Over the nodes, a
   Farkas lemma links y ≤ x to x ≥ y, and another refutes the three with
   weights 1, 1 and 2; over the kernel atoms the link is a tautology, whose
   hint is satisfied, and the other lemma reads its shared atom once.
   Variables 0 and 1 are the assertions and 2 the added comparison. *)
let shared_atom_refutation () =
  let assertions = List.map parse ["(y : ℚ) ≤ x"; "(x : ℚ) < y"] in
  let context =
    List.sort_uniq Kernel.alpha_compare (List.concat_map Kernel.free_variables assertions) in
  let environment, quotation = quotation context in
  let positions = List.map (Smt_terms.quote quotation) assertions in
  let at text = Smt_terms.quote quotation (parse text) in
  let reversed = at "(y : ℚ) ≤ x" and less = at "(x : ℚ) < y" in
  let x = at "(x : ℚ)" and y = at "(y : ℚ)" in
  let above = Smt_terms.size quotation in
  let added = [{Table.operator = Operator.GreaterEqual; arguments = [number x; number y]; sort = Sort.Boolean}] in
  let certificate = Basic.Refutation (added, [Some (number above)], no_blast,
    [LRAT.Lemma (number 2, [Engine.Negative (number 0); Engine.Positive (number 2)],
              Basic.Farkas [(one, Engine.Positive (number reversed)); (one, Engine.Negative (number above))]);
     LRAT.Lemma (number 3, [Engine.Negative (number 0); Engine.Negative (number 2); Engine.Negative (number 1)],
              Basic.Farkas [(one, Engine.Positive (number reversed)); (one, Engine.Positive (number above));
                            (two, Engine.Positive (number less))]);
     LRAT.Add (number 4, [], List.map number [0; 1; 2; 3])]) in
  environment, quotation, context,
  List.map2 (fun position assertion -> position, Conversion.assumption assertion) positions assertions,
  assertions, certificate

(* 14 / 5 < x + y against 2 ⋅ x + y ≤ 4 and x + 3 ⋅ y ≤ 6 over the
   rationals, the bound attained at x = 6/5, y = 8/5, is refuted by the
   Farkas combination with weights 2/5, 1/5 and 1, whose constant 14 / 5
   replay folds into a coefficient. Variables 0 to 2 are the assertions. *)
let fraction_refutation ~theory () =
  let assertions = List.map parse ["(2 : ℚ) ⋅ x + y ≤ 4"; "(x : ℚ) + 3 ⋅ y ≤ 6"; "(14 : ℚ) / 5 < x + y"] in
  let context =
    List.sort_uniq Kernel.alpha_compare (List.concat_map Kernel.free_variables assertions) in
  let environment, quotation = quotation ~theory context in
  let positions = List.map (Smt_terms.quote quotation) assertions in
  let fifths k =
    Graded_rational.divide (Graded_rational.from_integer (Z.of_int k)) (Graded_rational.from_integer (Z.of_int 5)) in
  let weighted = List.map2 (fun weight position -> weight, Engine.Positive (number position))
      [fifths 2; fifths 1; one] positions in
  let certificate = Basic.Refutation ([], [], no_blast,
    [LRAT.Lemma (number 3, List.init 3 (fun variable -> Engine.Negative (number variable)), Basic.Farkas weighted);
     LRAT.Add (number 4, [], List.init 4 number)]) in
  environment, quotation, context,
  List.map2 (fun position assertion -> position, Conversion.assumption assertion) positions assertions,
  assertions, certificate

let () =
  let replays_at_intuitionistic refutation () =
    let environment, quotation, context, assertions, sources, certificate = refutation () in
    let theorem = Certificate_replay.replay ~control:(control ()) ~signature ~context
        ~bound:World.intuitionistic ~arithmetic:(environment, limits) quotation ~assertions certificate in
    check "the conclusion is falsity" (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
    check "the hypotheses are the assertions"
      (List.for_all (fun h -> List.exists (Kernel.alpha_equal h) sources) (Kernel.hypotheses theorem));
    check "the grade is I" (World.leq (Kernel.grade theorem) World.intuitionistic) in
  List.iter (fun (name, theory) ->
      run (Printf.sprintf "a Farkas combination against a fraction replays to falsity at I %s" name)
        (replays_at_intuitionistic (fraction_refutation ~theory)))
    [("with the inverse law", theory); ("by evaluation without it", opened)];
  List.iter (fun rational ->
      run (Printf.sprintf "a degree-two product certificate over the %s replays to falsity at I"
             (if rational then "rationals" else "integers"))
        (replays_at_intuitionistic (product_refutation ~rational))) [false; true];
  run "the positive clauses of an equation's split replay to falsity at I"
    (replays_at_intuitionistic trichotomy_refutation);
  run "the negative clause of an equation's split replays to falsity at I"
    (replays_at_intuitionistic antisymmetry_refutation);
  run "two nodes that denote one kernel atom replay to falsity at I"
    (replays_at_intuitionistic shared_atom_refutation);
  run "the leaf gate passes an equation's split only with the goal's laws" (fun () ->
      let environment, quotation, _, _, _, certificate = trichotomy_refutation () in
      check "the split is refused without the laws"
        (Certificate_replay.unsupported quotation certificate
         = Some (Certificate_replay.Laws "the split of an arithmetic equation needs the goal's arithmetic laws"));
      check "every leaf passes with the laws"
        (Certificate_replay.unsupported ~arithmetic:(environment, limits) quotation certificate = None));
  run "a Farkas combination over the rationals replays to falsity at I" (fun () ->
      let environment, quotation, context, assertions, sources, certificate = rational_refutation () in
      let theorem = Certificate_replay.replay ~control:(control ()) ~signature ~context
          ~bound:World.intuitionistic ~arithmetic:(environment, limits) quotation ~assertions certificate in
      check "the conclusion is falsity" (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
      check "the hypotheses are the assertions"
        (List.for_all (fun h -> List.exists (Kernel.alpha_equal h) sources) (Kernel.hypotheses theorem));
      check "the grade is I" (World.leq (Kernel.grade theorem) World.intuitionistic));
  run "an integer branch tree replays to falsity at I" (fun () ->
      let environment, quotation, context, assertions, sources, certificate = branch_refutation () in
      let theorem = Certificate_replay.replay ~control:(control ()) ~signature ~context
          ~bound:World.intuitionistic ~arithmetic:(environment, limits) quotation ~assertions certificate in
      check "the conclusion is falsity" (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
      check "the hypotheses are the assertions"
        (List.for_all (fun h -> List.exists (Kernel.alpha_equal h) sources) (Kernel.hypotheses theorem));
      check "the grade is I" (World.leq (Kernel.grade theorem) World.intuitionistic));
  run "an integer quotient's axiom and a Farkas lemma replay to falsity at I" (fun () ->
      let environment, quotation, context, assertions, assertion, certificate = quotient_refutation () in
      let theorem = Certificate_replay.replay ~control:(control ()) ~signature ~context
          ~bound:World.intuitionistic ~arithmetic:(environment, limits) quotation ~assertions certificate in
      check "the conclusion is falsity" (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
      check "the hypothesis is the assertion"
        (List.for_all (Kernel.alpha_equal assertion) (Kernel.hypotheses theorem));
      check "the grade is I" (World.leq (Kernel.grade theorem) World.intuitionistic));
  run "the leaf gate passes arithmetic leaves only with the goal's laws" (fun () ->
      let environment, quotation, _, _, _, certificate = quotient_refutation () in
      check "the first arithmetic leaf is refused without the laws"
        (Certificate_replay.unsupported quotation certificate
         = Some (Certificate_replay.Laws "an arithmetic definition needs the goal's arithmetic laws"));
      check "every leaf passes with the laws"
        (Certificate_replay.unsupported ~arithmetic:(environment, limits) quotation certificate = None);
      check "the leaves are counted in declaration order"
        (Certificate_replay.leaf_counts certificate = [("Farkas", 1); ("Rewrite", 1)]));
  run "the leaf gate passes a quotient by a divisor term" (fun () ->
      let assertion = parse "(x : ℤ) div y ≤ x" in
      let environment, quotation = quotation (Kernel.free_variables assertion) in
      ignore (Smt_terms.quote quotation assertion);
      let quotient = Smt_terms.quote quotation (parse "(x : ℤ) div y") in
      let certificate = Basic.Refutation ([], [], no_blast,
        [LRAT.Lemma (number 1, [Engine.Positive (number 0)], Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number quotient, number 0)))]) in
      check "passed with the laws of division"
        (Certificate_replay.unsupported ~arithmetic:(environment, limits) quotation certificate = None));
  finish ()
