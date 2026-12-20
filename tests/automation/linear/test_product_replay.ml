(** The degree-two certificates of the nonlinear solver's lemma kinds replay
    to kernel proofs of falsity from exactly the hypotheses of their clauses,
    at grade I, over the integers and over the rationals; certificates that do
    not refute their hypotheses are refused. *)
open Graded
open Check

module P = Linear_arithmetic

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Field.Basic"; "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring";
     "Arithmetic.Integer.Basic"; "Arithmetic.Integer.Discrete"; "Arithmetic.Integer.Order";
     "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"; "Order.Linear"] end)

(* A fraction n ⋅ d⁻¹ is folded into its coefficient by d ⋅ d⁻¹ = 1, the
   field law registered here as the library registers it where it is
   needed. *)
let theory =
  let opened = List.fold_left (fun theory namespace ->
      fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) Fixture.theory
      ["Arithmetic.Integer.Basic"; "Arithmetic.Integer.Order";
       "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"] in
  fst (Theory.apply opened (Command.Attributes
                              {name = Ident.of_string "Algebra.Field.Basic.mul_inverse_cancel";
                               attributes = [Attribute.Algebra]}))
let syntax = Theory.syntax theory
let parse = Parser.parse_term syntax ~scope:(Theory.scope theory)
let environment () =
  let control = Search_control.start {Search_control.default with max_steps = 10_000_000} in
  Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options syntax))
let limits : Linear_weights.limits = {
  max_inputs = 64; max_variables = 64; max_terms = 1024; max_weights = 64;
  max_bits = 256; max_intermediate_bits = 1024}
let rational n d =
  Graded_rational.divide (Graded_rational.from_integer (Z.of_int n))
    (Graded_rational.from_integer (Z.of_int d))
let whole n = rational n 1

(* The clause whose hypotheses, the negations of its literals, are the atoms
   in order: each literal denies its atom. *)
let clause atoms = List.map (fun atom -> {Clause.sign = false; atom}) atoms

let replay sources facts =
  let atoms = List.map (fun source -> parse source) sources in
  let context = Kernel.free_variables_of_list atoms in
  let prepared = match P.prepare_atoms (environment ()) ~context ~bound:World.intuitionistic
                         (List.mapi (fun i atom -> (i, atom)) atoms) with
    | Ok prepared -> prepared
    | Error refusal -> failwith (P.refusal_reason refusal) in
  let clause = clause atoms in
  clause, P.reconstruct_products ~limits prepared ~clause facts

(* Replay refutes the hypotheses: falsity, from clause hypotheses only, at I. *)
let refutes name sources facts =
  run name (fun () ->
      let clause, theorem = replay sources facts in
      let hypotheses = List.map Clause.hypothesis clause in
      check (name ^ ": the conclusion is falsity")
        (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
      check (name ^ ": every hypothesis is a clause hypothesis")
        (List.for_all (fun h -> List.exists (Kernel.alpha_equal h) hypotheses)
           (Kernel.hypotheses theorem));
      check (name ^ ": the grade is I") (World.leq (Kernel.grade theorem) World.intuitionistic))

let refused name sources facts =
  run name (fun () ->
      check name (match replay sources facts with
          | _ -> false
          | exception Linear_weights.Invalid_certificate _ -> true))

let () =
  (* Zero scale: the product 0 ⋅ x ⋅ y below 0 is refuted by itself. *)
  refutes "zero scale over ℤ" ["(0 : ℤ) ⋅ x ⋅ y < 0"] [whole 1, P.Hypothesis 0];
  refutes "zero scale over ℚ" ["(0 : ℚ) ⋅ x ⋅ y < 0"] [whole 1, P.Hypothesis 0];
  (* Square: x ⋅ x below its tangent 2x - 1 at 1, against (x - 1)² ≥ 0. A
     fraction is written as the quoter writes it, n ⋅ d⁻¹. *)
  refutes "square over ℤ" ["(x : ℤ) ⋅ x < 2 ⋅ x - 1"]
    [whole 1, P.Hypothesis 0; whole 1, P.Square (parse "(x : ℤ) - 1")];
  refutes "square over ℚ at 1/2" ["(4 : ℚ) ⋅ (x ⋅ x) < 4 ⋅ x - 1"]
    [whole 1, P.Hypothesis 0; whole 4, P.Square (parse "(x : ℚ) - 1 ⋅ 2⁻¹")];
  (* Fixing: x = 2 fixes 3 ⋅ x ⋅ y at 6 ⋅ y, by the multiple -3y of the
     equation x = 2. *)
  refutes "fixing over ℤ" ["(3 : ℤ) ⋅ x ⋅ y < 6 ⋅ y"; "(x : ℤ) ≤ 2"; "(2 : ℤ) ≤ x"]
    [whole 1, P.Hypothesis 0; whole 1, P.Multiple (parse "(-3 : ℤ) ⋅ y", 1, 2)];
  refutes "fixing over ℚ" ["(3 ⋅ 2⁻¹ : ℚ) ⋅ x ⋅ y < 3 ⋅ 4⁻¹ ⋅ y"; "(2 : ℚ) ⋅ x ≤ 1"; "(1 : ℚ) ≤ 2 ⋅ x"]
    [whole 1, P.Hypothesis 0; whole 1, P.Multiple (parse "(-3 ⋅ 4⁻¹ : ℚ) ⋅ y", 1, 2)];
  (* Signs: strict signs of the factors fix the strict sign of the product. *)
  refutes "sign of positive factors over ℤ" ["(2 : ℤ) ⋅ x ⋅ y ≤ 0"; "(0 : ℤ) < x"; "(0 : ℤ) < y"]
    [whole 1, P.Hypothesis 0; whole 2, P.Product (1, 2)];
  refutes "sign of opposite factors over ℚ" ["(0 : ℚ) ≤ 2 ⋅ x ⋅ y"; "(x : ℚ) < 0"; "(0 : ℚ) < y"]
    [whole 1, P.Hypothesis 0; whole 2, P.Product (1, 2)];
  (* Tangent planes, and envelopes, which share their shape: x ⋅ y below the
     plane at (1, 2) in the quadrant x ≥ 1, y ≥ 2. *)
  refutes "tangent over ℤ" ["(x : ℤ) ⋅ y < 2 ⋅ x + y - 2"; "(1 : ℤ) ≤ x"; "(2 : ℤ) ≤ y"]
    [whole 1, P.Hypothesis 0; whole 1, P.Product (1, 2)];
  refutes "tangent over ℚ at (1/2, 3)"
    ["(2 : ℚ) ⋅ (x ⋅ y) < 6 ⋅ x + y - 3"; "(1 : ℚ) ≤ 2 ⋅ x"; "(3 : ℚ) ≤ y"]
    [whole 1, P.Hypothesis 0; whole 1, P.Product (1, 2)];
  refutes "envelope above over ℤ, at the corner (4, -1)"
    ["(4 : ℤ) ⋅ y - x + 4 < x ⋅ y"; "(x : ℤ) ≤ 4"; "(-1 : ℤ) ≤ y"]
    [whole 1, P.Hypothesis 0; whole 1, P.Product (1, 2)];
  (* Monotonicity: m₁ = 3 ⋅ z ⋅ x and m₂ = -2 ⋅ z ⋅ y, with the conclusion
     s'(3 m₂ + 2 m₁) ≥ 0 for each sign of z and order of x and y; the weight
     1/6 on the negated conclusion and 1 on the product of the premises. *)
  let m = "3 ⋅ (-2 ⋅ z ⋅ y) + 2 ⋅ (3 ⋅ z ⋅ x)" in
  let monotone = [rational 1 6, P.Hypothesis 0; whole 1, P.Product (1, 2)] in
  refutes "monotone, z ≥ 0 and x ≤ y, over ℤ"
    ["(0 : ℤ) < " ^ m; "(0 : ℤ) ≤ z"; "(x : ℤ) ≤ y"] monotone;
  refutes "monotone, z ≤ 0 and x ≤ y, over ℤ"
    ["(" ^ m ^ " : ℤ) < 0"; "(z : ℤ) ≤ 0"; "(x : ℤ) ≤ y"] monotone;
  refutes "monotone, z ≥ 0 and x ≥ y, over ℤ"
    ["(" ^ m ^ " : ℤ) < 0"; "(0 : ℤ) ≤ z"; "(y : ℤ) ≤ x"] monotone;
  refutes "monotone, z ≤ 0 and x ≥ y, over ℤ"
    ["(0 : ℤ) < " ^ m; "(z : ℤ) ≤ 0"; "(y : ℤ) ≤ x"] monotone;
  (* The shared factor second in 5 ⋅ y ⋅ (z + 1), and affine factors with
     constants: 5 ⋅ ((z + 1) ⋅ (2x - 3)) ≥ 5 ⋅ y ⋅ (z + 1) from z + 1 ≥ 0 and
     y ≤ 2x - 3. *)
  refutes "monotone, exchanged with affine factors, over ℤ"
    ["(5 : ℤ) ⋅ ((z + 1) ⋅ (2 ⋅ x - 3)) < 5 ⋅ y ⋅ (z + 1)"; "(0 : ℤ) ≤ z + 1"; "(y : ℤ) ≤ 2 ⋅ x - 3"]
    [rational 1 5, P.Hypothesis 0; whole 1, P.Product (1, 2)];
  refutes "monotone over ℚ, with scales 1/2 and 3"
    ["(1 ⋅ 2⁻¹ : ℚ) ⋅ (3 ⋅ z ⋅ y) < 3 ⋅ (1 ⋅ 2⁻¹ ⋅ z ⋅ x)"; "(0 : ℚ) ≤ z"; "(x : ℚ) ≤ y"]
    [rational 2 3, P.Hypothesis 0; whole 1, P.Product (1, 2)];
  (* Fractions as coefficients: of a variable, and of a nonlinear monomial. *)
  refutes "a fractional coefficient of a variable over ℚ" ["(x : ℚ) < 1 ⋅ 2⁻¹"; "(1 ⋅ 2⁻¹ : ℚ) ≤ x"]
    [whole 1, P.Hypothesis 0; whole 1, P.Hypothesis 1];
  refutes "a fractional coefficient of a monomial over ℚ" ["(1 ⋅ 2⁻¹ : ℚ) ⋅ (x ⋅ y) < 0"; "(0 : ℚ) ≤ x ⋅ y"]
    [whole 2, P.Hypothesis 0; whole 1, P.Hypothesis 1];
  (* Refusals. *)
  refused "an equation multiple of constraints that are not opposite is refused"
    ["(3 : ℤ) ⋅ x ⋅ y < 6 ⋅ y"; "(x : ℤ) ≤ 2"; "(3 : ℤ) ≤ x"]
    [whole 1, P.Hypothesis 0; whole 1, P.Multiple (parse "(-3 : ℤ) ⋅ y", 1, 2)];
  refused "a combination that is not a false comparison is refused"
    ["(0 : ℤ) < " ^ m; "(0 : ℤ) ≤ z"; "(x : ℤ) ≤ y"]
    [rational 1 3, P.Hypothesis 0; whole 1, P.Product (1, 2)];
  refused "a product of the wrong premises is refused"
    ["(0 : ℤ) < " ^ m; "(0 : ℤ) ≤ z"; "(y : ℤ) ≤ x"] monotone;
  finish ()
