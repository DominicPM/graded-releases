(* The statement of an SMT-LIB script, the one trusted step of a certified
   answer. Each construct of the translation that smtlib_statement.mli
   describes is checked against the exact statement it gives, with its
   grade, the laws it cites by role, its sorts and its renamed symbols,
   and each refusal against its exact reason. That the printed statement reads back in the
   library's vocabulary is the command's own check, which the CLI tests
   exercise. *)

let failures = ref 0

let fail name detail =
  incr failures;
  Printf.printf "FAIL %s: %s\n%!" name detail

let same name what expected actual =
  if expected <> actual then
    fail name (Printf.sprintf "%s\n  expected: %s\n  actual:   %s" what expected actual)

(* The front end charges the work hook, so it runs under a monitor, as the
   command runs it; no deadline stops these small scripts. *)
let of_script script =
  match Smt_solve.monitored ~deadline:Float.infinity (fun () -> Smtlib_statement.of_script script) with
  | Some outcome, _, _ -> outcome
  | None, _, _ -> Error "no statement before an infinite deadline"

let script logic commands =
  "(set-logic " ^ logic ^ ")\n" ^ String.concat "\n" commands ^ "\n(check-sat)\n"

let pairs = List.map (fun (a, b) -> a ^ " := " ^ b)

(* A fact by the role of its law, which the vocabulary names. *)
let cited : Smtlib_statement.fact -> string = function
  | Law law -> Smtlib_statement.role law
  | Instance (law, condition) -> Smtlib_statement.role law ^ "[of " ^ condition ^ "]"

(* A script's exact statement. The declaration is given by its lines. *)
let exact ?(classical = false) ?(facts = []) ?(sorts = []) ?(renamed = []) name text lines =
  match of_script text with
  | Error reason -> fail name ("refused: " ^ reason)
  | Ok (statement : Smtlib_statement.statement) ->
      same name "declaration" (String.concat "\n" lines) statement.declaration;
      same name "grade C" (string_of_bool classical) (string_of_bool statement.classical);
      same name "facts" (String.concat "; " facts)
        (match statement.facts with
         | Ok facts -> String.concat "; " (List.map cited facts)
         | Error reason -> "Error " ^ reason);
      same name "sorts" (String.concat ", " (pairs sorts)) (String.concat ", " (pairs statement.sorts));
      same name "renamed" (String.concat ", " (pairs renamed)) (String.concat ", " (pairs statement.renamed))

let refused name text expected =
  match of_script text with
  | Ok statement -> fail name ("translated as\n" ^ statement.declaration)
  | Error reason -> same name "reason" expected reason

let () =
  (* Formulas. *)
  exact "connectives"
    (script "QF_UF" ["(declare-const p Bool)"; "(declare-const q Bool)";
                     "(assert (and p (not q)))"; "(assert (or (=> p q) false true))"; "(assert (= p q))"])
    ["lemma script:";
     "    fixes s_p s_q : bool";
     "  assumes ((s_p = True) ∧ (¬(s_q = True)))";
     "      and (((s_p = True) ⇒ (s_q = True)) ∨ (⊥ ∨ ⊤))";
     "      and ((s_p = True) ⇔ (s_q = True))";
     "    shows ⊥"];
  exact "xor"
    (script "QF_UF" ["(declare-const p Bool)"; "(declare-const q Bool)"; "(assert (xor p q))"])
    ["lemma script:";
     "    fixes s_p s_q : bool";
     "  assumes (¬((s_p = True) ⇔ (s_q = True)))";
     "    shows ⊥"];
  exact "distinct at the Booleans is pairwise exclusive disjunction"
    (script "QF_UF" ["(declare-const p Bool)"; "(declare-const q Bool)"; "(declare-const r Bool)";
                     "(assert (distinct p q r))"])
    ["lemma script:";
     "    fixes s_p s_q s_r : bool";
     "  assumes ((¬((s_p = True) ⇔ (s_q = True))) ∧ ((¬((s_p = True) ⇔ (s_r = True))) ∧ \
      (¬((s_q = True) ⇔ (s_r = True)))))";
     "    shows ⊥"];
  exact "distinct terms are pairwise unequal"
    (script "QF_LIA" ["(declare-const x Int)"; "(declare-const y Int)"; "(declare-const z Int)";
                      "(assert (distinct x y z))"])
    ["lemma script:";
     "    fixes s_x s_y s_z : ℤ";
     "  assumes ((s_x ≠ s_y) ∧ ((s_x ≠ s_z) ∧ (s_y ≠ s_z)))";
     "    shows ⊥"];
  exact "a Boolean conditional is its weakest reading"
    (script "QF_UF" ["(declare-const p Bool)"; "(declare-const q Bool)"; "(declare-const r Bool)";
                     "(assert (ite p q r))"])
    ["lemma script:";
     "    fixes s_p s_q s_r : bool";
     "  assumes (((s_p = True) ⇒ (s_q = True)) ∧ ((¬(s_p = True)) ⇒ (s_r = True)))";
     "    shows ⊥"];
  exact "chained comparisons and equations are conjunctions"
    (script "QF_LIA" ["(declare-const x Int)"; "(declare-const y Int)"; "(declare-const z Int)";
                      "(assert (< x y z))"; "(assert (= x y z))"])
    ["lemma script:";
     "    fixes s_x s_y s_z : ℤ";
     "  assumes ((s_x < s_y) ∧ (s_y < s_z))";
     "      and ((s_x = s_y) ∧ (s_y = s_z))";
     "    shows ⊥"];
  exact "an equation of formulas is their equivalence"
    (script "QF_LIA" ["(declare-const x Int)"; "(declare-const p Bool)"; "(assert (= p (< x 0)))"])
    ["lemma script:";
     "    fixes s_p : bool";
     "      and s_x : ℤ";
     "  assumes ((s_p = True) ⇔ (s_x < (0 : ℤ)))";
     "    shows ⊥"];
  exact "a name annotation is dropped"
    (script "QF_LIA" ["(declare-const x Int)"; "(assert (! (< x 0) :named a1))"; "(assert (> x 0))"])
    ["lemma script:";
     "    fixes s_x : ℤ";
     "  assumes (s_x < (0 : ℤ))";
     "      and (s_x > (0 : ℤ))";
     "    shows ⊥"];
  (* An existential at the head of an assertion binds fresh constants, as
     the front end reads it: refuting the assertion for every value of the
     fixed variable refutes the existential. *)
  exact "a leading existential is a fixed variable"
    (script "LIA" ["(declare-const x Int)"; "(assert (> x 5))"; "(assert (exists ((x Int)) (< x 0)))"])
    ~renamed:["s_x_2", "x"]
    ["lemma script:";
     "    fixes s_x s_x_2 : ℤ";
     "  assumes (s_x > (5 : ℤ))";
     "      and (s_x_2 < (0 : ℤ))";
     "    shows ⊥"];
  (* Terms. *)
  exact "integer numerals, the ring operations and negation"
    (script "QF_LIA" ["(declare-const x Int)"; "(assert (= (+ x (- 3) (* 2 x)) (- x 0 7)))"])
    ["lemma script:";
     "    fixes s_x : ℤ";
     "  assumes (((s_x + (- (3 : ℤ))) + ((2 : ℤ) * s_x)) = ((s_x - (0 : ℤ)) - (7 : ℤ)))";
     "    shows ⊥"];
  exact "real numerals are exact fractions, and the reals are classical"
    (script "QF_LRA" ["(declare-const x Real)"; "(assert (= (+ x 1.5 (- 2.0)) (/ x 4)))";
                      "(assert (= x (- 2.5)))"; "(assert (= x (/ 1 3)))"])
    ~classical:true
    ["lemma (at grade C) script:";
     "    fixes s_x : ℝ";
     "  assumes (((s_x + (3 / 2 : ℝ)) + (- (2 : ℝ))) = (s_x / (4 : ℝ)))";
     "      and (s_x = (- (5 / 2 : ℝ)))";
     "      and (s_x = ((1 : ℝ) / (3 : ℝ)))";
     "    shows ⊥"];
  exact "division by a nonzero numeral or its negation"
    (script "QF_LIA" ["(declare-const x Int)"; "(assert (= (div x 3) (mod x (- 2))))"])
    ["lemma script:";
     "    fixes s_x : ℤ";
     "  assumes ((s_x div (3 : ℤ)) = (s_x mod (- (2 : ℤ))))";
     "    shows ⊥"];
  exact "real division by a negated numeral"
    (script "QF_LRA" ["(declare-const x Real)"; "(assert (= (/ x (- 2.0)) 1.0))"])
    ~classical:true
    ["lemma (at grade C) script:";
     "    fixes s_x : ℝ";
     "  assumes ((s_x / (- (2 : ℝ))) = (1 : ℝ))";
     "    shows ⊥"];
  exact "declared functions and Boolean symbols"
    (script "QF_UFLIA" ["(declare-fun f (Int Bool) Int)"; "(declare-fun g (Int) Bool)"; "(declare-const x Int)";
                        "(assert (= (f x (g x)) x))"; "(assert (g (f x true)))"])
    ["lemma script:";
     "    fixes s_f : ℤ → bool → ℤ";
     "      and s_x : ℤ";
     "      and s_g : ℤ → bool";
     "  assumes ((s_f s_x (s_g s_x)) = s_x)";
     "      and ((s_g (s_f s_x True)) = True)";
     "    shows ⊥"];
  exact "declared sorts are type variables"
    (script "QF_UF" ["(declare-sort U 0)"; "(declare-sort V 0)"; "(declare-fun f (U) V)";
                     "(declare-const a U)"; "(declare-const b V)"; "(assert (not (= (f a) b)))"])
    ~sorts:["α", "U"; "β", "V"]
    ["lemma script:";
     "    fixes s_f : α → β";
     "      and s_a : α";
     "      and s_b : β";
     "  assumes (¬((s_f s_a) = s_b))";
     "    shows ⊥"];
  exact "a defined function is expanded"
    (script "QF_LIA" ["(declare-const x Int)"; "(define-fun d ((a Int)) Int (+ a a))"; "(assert (= (d x) 1))"])
    ["lemma script:";
     "    fixes s_x : ℤ";
     "  assumes ((s_x + s_x) = (1 : ℤ))";
     "    shows ⊥"];
  (* Decisions. *)
  exact "a conditional term decides at the integers"
    (script "QF_LIA" ["(declare-const x Int)"; "(declare-const y Int)"; "(assert (= (ite (< x y) x y) 3))"])
    ~facts:["less"]
    ["lemma script:";
     "    fixes s_x s_y : ℤ";
     "  assumes ((if (s_x <? s_y) then s_x else s_y) = (3 : ℤ))";
     "    shows ⊥"];
  exact "every decision of truth values"
    (script "QF_LIA" ["(declare-const p Bool)"; "(declare-const x Int)"; "(declare-const y Int)";
                      "(assert (= (ite (and p (or (<= x y) (> x 2) (>= y 1)) (=> p (= x y)) (= p (< y x)) \
                       (xor p (distinct x y))) x y) 3))"])
    ~facts:["less"; "less_equal"; "equal"]
    ["lemma script:";
     "    fixes s_p : bool";
     "      and s_x s_y : ℤ";
     "  assumes ((if (s_p && (((s_x ≤? s_y) || (((2 : ℤ) <? s_x) || ((1 : ℤ) ≤? s_y))) && \
      (((notb s_p) || (s_x == s_y)) && ((if s_p then (s_y <? s_x) else (notb (s_y <? s_x))) && \
      (if s_p then (notb (notb (s_x == s_y))) else (notb (s_x == s_y))))))) then s_x else s_y) = (3 : ℤ))";
     "    shows ⊥"];
  exact "an equation under a function is decided"
    (script "QF_UFLIA" ["(declare-fun g (Bool) Int)"; "(declare-const x Int)"; "(assert (= (g (= x 1)) 0))"])
    ~facts:["equal"]
    ["lemma script:";
     "    fixes s_g : bool → ℤ";
     "      and s_x : ℤ";
     "  assumes ((s_g (s_x == (1 : ℤ))) = (0 : ℤ))";
     "    shows ⊥"];
  exact "a Boolean conditional under a function is decided"
    (script "QF_UF" ["(declare-fun g (Bool) Bool)"; "(declare-const p Bool)"; "(declare-const q Bool)";
                     "(assert (g (ite p q (not q))))"])
    ["lemma script:";
     "    fixes s_g : bool → bool";
     "      and s_p s_q : bool";
     "  assumes ((s_g (if s_p then s_q else (notb s_q))) = True)";
     "    shows ⊥"];
  exact "a comparison at the reals is decided by drop"
    (script "QF_LRA" ["(declare-const x Real)"; "(declare-const y Real)";
                      "(assert (> (ite (< x y) x y) (ite (< x y) y x)))"])
    ~classical:true ~facts:["lift_true"; "lift_false"; "drop[of (s_x < s_y)]"]
    ["lemma (at grade C) script:";
     "    fixes s_x s_y : ℝ";
     "  assumes ((if (drop (s_x < s_y)) then s_x else s_y) > (if (drop (s_x < s_y)) then s_y else s_x))";
     "    shows ⊥"];
  exact "an equation at a declared sort is decided by drop"
    (script "QF_UFLIA" ["(declare-sort U 0)"; "(declare-fun g (Bool) Bool)"; "(declare-const a U)";
                        "(declare-const b U)"; "(declare-const x Int)";
                        "(assert (= (ite (= a b) x 1) 2))"; "(assert (g (= a b)))"])
    ~classical:true ~facts:["lift_true"; "lift_false"; "drop[of (s_a = s_b)]"] ~sorts:["α", "U"]
    ["lemma (at grade C) script:";
     "    fixes s_a s_b : α";
     "      and s_x : ℤ";
     "      and s_g : bool → bool";
     "  assumes ((if (drop (s_a = s_b)) then s_x else (1 : ℤ)) = (2 : ℤ))";
     "      and ((s_g (drop (s_a = s_b))) = True)";
     "    shows ⊥"];
  (* Names. *)
  exact "colliding names are numbered and recorded"
    (script "QF_LIA" ["(declare-const |a b| Int)"; "(declare-const a_b Int)"; "(declare-const |a-b| Int)";
                      "(declare-const s_a_b Int)"; "(assert (< |a b| a_b |a-b| s_a_b))"])
    ~renamed:["s_a_b", "a b"; "s_a_b_2", "a_b"; "s_a_b_3", "a-b"]
    ["lemma script:";
     "    fixes s_a_b s_a_b_2 s_a_b_3 s_s_a_b : ℤ";
     "  assumes ((s_a_b < s_a_b_2) ∧ ((s_a_b_2 < s_a_b_3) ∧ (s_a_b_3 < s_s_a_b)))";
     "    shows ⊥"];
  exact "a repeated long subterm is shared by let"
    (script "QF_LIA" ["(declare-const |t_1| Int)"; "(declare-const y Int)";
                      "(assert (let ((s (+ t_1 y y t_1 t_1 y y t_1 1000000))) (and (< s 0) (> s 10))))"])
    ["lemma script:";
     "    fixes s_t_1 s_y : ℤ";
     "  assumes (let t_1 = ((((((((s_t_1 + s_y) + s_y) + s_t_1) + s_t_1) + s_y) + s_y) + s_t_1) + \
      (1000000 : ℤ)) in";
     "           ((t_1 < (0 : ℤ)) ∧ (t_1 > (10 : ℤ))))";
     "    shows ⊥"];
  exact "a short repeated subterm is written again"
    (script "QF_LIA" ["(declare-const x Int)"; "(assert (let ((s (+ x 1))) (and (< s 0) (> s 10))))"])
    ["lemma script:";
     "    fixes s_x : ℤ";
     "  assumes (((s_x + (1 : ℤ)) < (0 : ℤ)) ∧ ((s_x + (1 : ℤ)) > (10 : ℤ)))";
     "    shows ⊥"];
  (* The source: the vocabulary's imports, each opened, in order; the sorts
     and renamed symbols, as comments; and the declaration. *)
  (match of_script (script "QF_UF" ["(declare-sort U 0)"; "(declare-const |a b| U)"; "(declare-const c U)";
                                    "(assert (not (= |a b| c)))"]) with
   | Error reason -> fail "source" ("refused: " ^ reason)
   | Ok statement ->
       same "source" "text"
         (String.concat "\n"
            ["open import Z.Vocabulary"; "open import A.Vocabulary"; "";
             "// α is the declared sort U"; "// s_a_b is the declared symbol a b"; "";
             "lemma script:"; "    fixes s_a_b s_c : α"; "  assumes (¬(s_a_b = s_c))"; "    shows ⊥"; ""])
         (Smtlib_statement.source ~imports:["Z.Vocabulary"; "A.Vocabulary"] statement);
       same "source without imports" "text"
         (String.concat "\n"
            ["// α is the declared sort U"; "// s_a_b is the declared symbol a b"; "";
             "lemma script:"; "    fixes s_a_b s_c : α"; "  assumes (¬(s_a_b = s_c))"; "    shows ⊥"; ""])
         (Smtlib_statement.source ~imports:[] statement));
  (* Refusals. SMT-LIB leaves division by zero unspecified, while Graded's
     gives zero. *)
  refused "integer division by a variable"
    (script "QF_NIA" ["(declare-const x Int)"; "(declare-const y Int)"; "(assert (= (div x y) 1))"])
    "division by a non-numeral";
  refused "real division by a variable"
    (script "QF_NRA" ["(declare-const x Real)"; "(declare-const y Real)"; "(assert (= (/ x y) 1.0))"])
    "division by a non-numeral";
  refused "division by zero"
    (script "QF_LIA" ["(declare-const x Int)"; "(assert (= (div x 0) 1))"]) "division by zero";
  refused "remainder by a negated zero"
    (script "QF_LIA" ["(declare-const x Int)"; "(assert (= (mod x (- 0)) 1))"]) "division by zero";
  refused "push and pop"
    "(set-logic QF_LIA)\n(declare-const x Int)\n(push 1)\n(assert (< x 0))\n(check-sat)\n(pop 1)\n(check-sat)\n"
    "incremental script";
  refused "a quoted push is the push"
    "(set-logic QF_LIA)\n(declare-const x Int)\n(|push| 1)\n(assert (< x 0))\n(check-sat)\n(|pop| 1)\n"
    "incremental script";
  refused "a quoted check-sat-assuming is the command"
    "(set-logic QF_LIA)\n(declare-const p Bool)\n(|check-sat-assuming| (p))\n" "incremental script";
  refused "a quoted check-sat is a query"
    "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (< x 0))\n(check-sat)\n(|check-sat|)\n"
    "incremental script";
  refused "a comment after the parenthesis does not hide the name"
    "(set-logic QF_LIA)\n(declare-const x Int)\n(; a comment\n push 1)\n(assert (< x 0))\n(check-sat)\n(pop 1)\n"
    "incremental script";
  refused "two queries"
    "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (< x 0))\n(check-sat)\n(check-sat)\n"
    "incremental script";
  refused "reset"
    "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (< x 0))\n(reset)\n(check-sat)\n" "incremental script";
  refused "assumptions"
    "(set-logic QF_LIA)\n(declare-const p Bool)\n(check-sat-assuming (p))\n" "incremental script";
  refused "no query" "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (< x 0))\n" "incremental script";
  refused "universal formula"
    (script "LIA" ["(assert (forall ((x Int)) (< x 0)))"]) "a quantified formula is outside the translation";
  refused "negated universal formula"
    (script "LIA" ["(assert (not (forall ((x Int)) (< x 0))))"]) "a quantified formula is outside the translation";
  refused "existential under a disjunction"
    (script "LIA" ["(declare-const p Bool)"; "(assert (or p (exists ((x Int)) (< x 0))))"])
    "a quantified formula is outside the translation";
  refused "abs" (script "QF_LIA" ["(declare-const x Int)"; "(assert (< (abs x) 0))"])
    "the operator abs is outside the translation";
  refused "to_real" (script "QF_LIRA" ["(declare-const x Int)"; "(assert (< (to_real x) 0.0))"])
    "the operator to_real is outside the translation";
  refused "to_int" (script "QF_LIRA" ["(declare-const x Real)"; "(assert (< (to_int x) 0))"])
    "the operator to_int is outside the translation";
  refused "is_int" (script "QF_LIRA" ["(declare-const x Real)"; "(assert (is_int x))"])
    "the operator is_int is outside the translation";
  refused "divisible" (script "QF_LIA" ["(declare-const x Int)"; "(assert ((_ divisible 3) x))"])
    "the operator divisible is outside the translation";
  exact "bit-vector equation"
    (script "QF_BV" ["(declare-const x (_ BitVec 8))"; "(assert (= x x))"])
    ["lemma script:";
     "    fixes s_x : word 8";
     "  assumes (s_x = s_x)";
     "    shows ⊥"];
  exact "bit-vector quotients"
    (script "QF_BV" ["(declare-const x (_ BitVec 8))";
                     "(assert (= (bvudiv x x) (bvsmod (bvsdiv x x) x)))"])
    ["lemma script:";
     "    fixes s_x : word 8";
     "  assumes ((divide_or_ones s_x s_x) = (signed_modulo (signed_quotient s_x s_x) s_x))";
     "    shows ⊥"];
  refused "arrays"
    (script "QF_AX" ["(declare-sort U 0)"; "(declare-const a (Array U U))"; "(declare-const i U)";
                     "(assert (= (select a i) i))"])
    "the operator select is outside the translation";
  refused "strings" (script "QF_S" ["(declare-const s String)"; "(assert (= s \"a\"))"])
    "a string term is outside the translation";
  refused "datatypes"
    (script "QF_DT" ["(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))"; "(declare-const l L)";
                     "(assert ((_ is cons) l))"])
    "a datatype tester is outside the translation";
  refused "ill-sorted assertion"
    (script "QF_LIA" ["(declare-const x Int)"; "(assert x)"])
    "the front end refuses the script: (error \"line 3 column 9: the term is not a formula\")";
  if !failures > 0 then exit 1
