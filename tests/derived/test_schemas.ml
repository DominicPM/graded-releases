(* Instances of the foundational schemas: statements, grades, and the
   restricted-choice domains. *)

open Graded
open Kernel
open Syntax
open Parser
open Schemas
open Check

module Fixture = Fixture.Make (struct let theories = [] end)
open Fixture

let normalise tm = right_side (conclusion (Conversion.beta_normalise_conversion tm))

let () =
  run "propositional principles" (fun () ->
      let kp = kreisel_putnam pv qv rv in
      check "Kreisel-Putnam" (alpha_equal (conclusion kp) (parse_term (Environment.syntax environment) "(¬p ⇒ q ∨ r) ⇒ (¬p ⇒ q) ∨ (¬p ⇒ r)"));
      check "at Kp" (at World.kreisel_putnam kp);
      let sm = smetanich pv qv in
      check "Smetanich" (alpha_equal (conclusion sm) (parse_term (Environment.syntax environment) "p ∨ (p ⇒ q) ∨ ¬q") && at World.smetanich sm);
      check "weak excluded middle" (at World.weak_excluded_middle (wlem pv));
      check "prelinearity" (at World.prelinearity (prelinearity pv qv));
      check "excluded middle" (at World.classical (lem pv));
      refused_by_kernel "type checking" "substitute: the replacement for the variable x does not have the variable's type" (fun () -> smetanich zero_term truth_term));
  run "sequence choice" (fun () ->
      let r = parse_term (Environment.syntax environment) "(R:nat→prop→prop)" in
      let cc = countable_choice r in
      check "countable choice"
        (alpha_equal (conclusion cc) (parse_term (Environment.syntax environment) "(∀n. ∃x. (R:nat→prop→prop) n x) ⇒ ∃f. ∀n. R n (f n)") && at World.countable_choice cc);
      refused_by_kernel "countable choice needs the domain nat" "substitute: the replacement for the variable x does not have the variable's type" (fun () -> countable_choice (parse_term (Environment.syntax environment) "(S:prop→prop→prop)"));
      let s = parse_term (Environment.syntax environment) "(S:prop→prop→prop)" in
      let dc = dependent_choice s in
      check "dependent choice"
        (alpha_equal (conclusion dc) (parse_term (Environment.syntax environment) "(∀x. ∃y. (S:prop→prop→prop) x y) ⇒ ∀x. ∃f. f Zero = x ∧ ∀n. S (f n) (f (Suc n))")
         && at World.dependent_choice dc);
      refused_by_kernel "dependent choice needs a homogeneous relation" "substitute: the replacement for the variable x does not have the variable's type" (fun () -> dependent_choice (parse_term (Environment.syntax environment) "(R:nat→prop→prop)"));
      check "choice at the top" (at World.choice (choice (parse_term (Environment.syntax environment) "(R:nat→prop→prop)"))));
  run "natural numbers" (fun () ->
      let ne = Nat_representation.numeral_ne 1 3 in
      check "numeral distinctness" (alpha_equal (conclusion ne) (make_negation (make_equation (Nat_representation.mk_numeral 1, Nat_representation.mk_numeral 3))) && is_constructive ne);
      refused_with "equal numerals" "numeral distinctness: 2 and 2 are the same numeral" (fun () -> Nat_representation.numeral_ne 2 2);
      let step = parse_term (Environment.syntax environment) "λ(n:nat) x. Suc (Suc x)" in
      let unique = nat_recursion zero_term step in
      check "recursion is constructive" (is_constructive unique && List.is_empty (hypotheses unique));
      let double = Environment.declare environment (fun signature -> new_specification signature "double" unique) in
      check "the recursion equations"
        (alpha_equal (normalise (conclusion double))
           (parse_term (Environment.syntax environment) "double Zero = Zero ∧ ∀n. double (Suc n) = Suc (Suc (double n))"));
      check "double is constructive" (World.equal (constant_support (Environment.signature environment) "double") World.intuitionistic);
      let ind = nat_induction (parse_term (Environment.syntax environment) "(P:nat→prop)") in
      check "induction" (alpha_equal (conclusion ind) (parse_term (Environment.syntax environment) "P Zero ∧ (∀n. P n ⇒ P (Suc n)) ⇒ ∀n. P n") && is_constructive ind);
      refused_by_kernel "induction needs a predicate on nat" "substitute: the replacement for the variable x does not have the variable's type" (fun () -> nat_induction (parse_term (Environment.syntax environment) "λp:prop. ⊤")));
  run "Boolean prime ideal guard" (fun () ->
      let two = Oracle.point in
      let meet = parse_term (Environment.syntax environment) "λp q:prop. p ∧ q" and join = parse_term (Environment.syntax environment) "λp q:prop. p ∨ q" in
      let neg = parse_term (Environment.syntax environment) "λp. ¬p" and identity = parse_term (Environment.syntax environment) "λp:prop. p" in
      let th = boolean_prime_ideal falsity_term truth_term meet join neg identity in
      check "at C+BPI" (at World.boolean_prime_ideal th);
      let guard, conclusion = destruct_implication (conclusion th) in
      check "the two-element algebra satisfies the guard" (Oracle.validates two (normalise guard));
      let u, body = destruct_exists conclusion in
      check "the identity is a witness" (Oracle.validates two (normalise (substitute [ (identity, to_variable u) ] body)));
      List.iter
        (fun bad ->
          let th = boolean_prime_ideal falsity_term truth_term meet join neg bad in
          check "an improper filter fails the guard" (not (Oracle.validates two (normalise (fst (destruct_implication (Kernel.conclusion th)))))))
        [ parse_term (Environment.syntax environment) "λp:prop. ⊤"; parse_term (Environment.syntax environment) "λp:prop. ⊥" ];
      let bad = boolean_prime_ideal falsity_term truth_term meet join identity identity in
      check "a non-complement fails the guard" (not (Oracle.validates two (normalise (fst (destruct_implication (Kernel.conclusion bad))))));
      refused_by_kernel "the operations must share a type" "substitute: the replacement for the variable x does not have the variable's type" (fun () -> boolean_prime_ideal zero_term truth_term meet join neg identity));
  run "skolemisation" (fun () ->
      let syntax = Environment.syntax environment in
      let rel = parse_term syntax "∀n:α. ∃x:β. (R:α→β→prop) n x" in
      let n = make_variable ("n", alpha_type) in
      let th = skolem [ n ] (Conversion.assumption rel) in
      check "a Skolem function is introduced"
        (alpha_equal (conclusion th) (parse_term syntax "∃f:α→β. ∀n. (R:α→β→prop) n (f n)"));
      check "at Ch, which is the top of the lattice" (at World.choice th);
      check "over the premise alone" (List.equal term_equal (hypotheses th) [ rel ]);
      (* The two routes that keep a proof off [Ch]: an existential standing
         under no variable, and one whose witness is unique. *)
      let alone = Conversion.assumption (parse_term syntax "∃x:β. (P:β→prop) x") in
      check "an existential under no variable chooses nothing"
        (is_constructive (skolem [] alone) && skolem [] alone == alone);
      let unique = Conversion.assumption (parse_term syntax "∀n:α. ∃!x:β. (R:α→β→prop) n x") in
      check "and a unique one is skolemised at the premise's grade"
        (is_constructive (unique_skolem [ n ] unique));
      (* A premise with a redex in its body is normalised rather than
         rejected by the comparison with the reduced choice instance. *)
      let redex = Conversion.assumption (parse_term syntax "∀n:α. ∃x:β. (λy:β. (R:α→β→prop) n y) x") in
      check "a premise that is not beta-normal is normalised"
        (alpha_equal (conclusion (skolem [ n ] redex)) (parse_term syntax "∃f:α→β. ∀n. (R:α→β→prop) n (f n)"));
      let unique_redex = Conversion.assumption (parse_term syntax "∀n:α. ∃!x:β. (λy:β. (R:α→β→prop) n y) x") in
      check "and so is one for unique choice"
        (alpha_equal (conclusion (unique_skolem [ n ] unique_redex)) (parse_term syntax "∃!f:α→β. ∀n. (R:α→β→prop) n (f n)"));
      (* Several variables are taken by halves, through a predicate
         variable that the result no longer mentions. *)
      let several = Conversion.assumption
          (parse_term syntax "∀(a:α) (b:β) (c:γ). ∃!x:δ. (S:α→β→γ→δ→prop) a b c x") in
      let variables = [ make_variable ("a", alpha_type); make_variable ("b", beta_type); make_variable ("c", make_type_variable "γ") ] in
      let skolemised = unique_skolem variables several in
      check "a function of several variables is introduced"
        (alpha_equal (conclusion skolemised)
           (parse_term syntax "∃!f:α→β→γ→δ. ∀(a:α) (b:β) (c:γ). (S:α→β→γ→δ→prop) a b c (f a b c)"));
      check "at the premise's grade, over the premise alone"
        (is_constructive skolemised && List.equal term_equal (hypotheses skolemised) [ conclusion several ]));
  run "reductio" (fun () ->
      let open Logic in
      let th = reductio pv (modus_ponens (not_elim (Conversion.assumption (make_negation (make_negation pv)))) (Conversion.assumption (make_negation pv))) in
      check "double negation elimination at C" (alpha_equal (conclusion th) pv && at World.classical th && List.equal term_equal (hypotheses th) [ make_negation (make_negation pv) ]);
      let assume = Conversion.assumption in
      let clash q = modus_ponens (not_elim (assume (make_negation q))) (assume q) in
      (* [G, ¬p ⊢ ⊥] for each [p], from [G, ¬p ⊢ ¬¬p]. *)
      let denied p proof = modus_ponens (not_elim proof) (assume (make_negation p)) in
      let unused = reductio pv (clash qv) in
      check "a denial the premise does not rest on asks for nothing"
        (alpha_equal (conclusion unused) pv && is_constructive unused
         && List.equal term_equal (hypotheses unused) (hypotheses (clash qv)));
      let syntax = Environment.syntax environment in
      let stable_shapes = [ "¬q"; "⊥"; "¬q ∧ (r ⇒ ⊥)"; "q ⇒ ¬r"; "∀x:α. ¬(P:α→prop) x"; "(¬q) = (r ⇒ ⊥)" ] in
      List.iter (fun text ->
          let p = parse_term syntax text in
          let th = reductio p (denied p (assume (make_negation (make_negation p)))) in
          check (text ^ " is stable, so its double negation gives it at I")
            (alpha_equal (conclusion th) p && is_constructive th
             && List.equal term_equal (hypotheses th) [ make_negation (make_negation p) ])) stable_shapes;
      List.iter (fun text ->
          let p = parse_term syntax text in
          check (text ^ " is not stable, so only the excluded middle gives it")
            (at World.classical (reductio p (denied p (assume (make_negation (make_negation p))))))) [ "q ∨ r"; "¬q ∧ r"; "∃x:α. (P:α→prop) x" ];
      let decided = Logic.right_disjunction qv (assume (make_negation qv)) in
      check "a part that a decision decides is stable at the decision's grade"
        (match stable ~decided:(fun p -> if alpha_equal p qv then Some decided else None) (make_conjunction (qv, make_negation rv)) with
         | Some restored -> is_constructive restored && alpha_equal (conclusion restored) (make_conjunction (qv, make_negation rv))
         | None -> false);
      check "and nothing is stable that no shape or decision gives" (Option.is_none (stable qv));
      (* [p ∨ ¬p, ¬q ⊢ ¬q], by cases on [p] that both conclude the assumption. *)
      let excluded = make_disjunction (pv, make_negation pv) in
      let split = disj_cases (assume excluded) (add_assum pv (assume (make_negation qv))) (add_assum (make_negation pv) (assume (make_negation qv))) in
      (match stable (make_negation qv) with
       | Some restored ->
           let th = stable_cases pv restored split in
           check "cases on any proposition give a stable conclusion without the excluded middle"
             (is_constructive th && alpha_equal (conclusion th) (make_negation qv)
              && List.equal term_equal (hypotheses th) [ make_negation qv ])
       | None -> check "a negation is stable" false));
  finish ()
