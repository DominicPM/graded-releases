(* The classical tableau prover. *)

open Graded
open Kernel
open Tactics
open Check

let prop s = Parser.parse_prop Logical_syntax.initial s

let classical = World.classical

module Fixture = Fixture.Make (struct let theories = [] end)

let theory_initial = Theory.import ~name:(Theory_name.of_string "BlastDenial") Fixture.theory []

(* Search for a classical proof, under a bound that admits one. *)
let bl ?(ths = []) s = prove ~bound:classical (prop s) (Blast.blast ths)

(* [⊢ ∀x:α. (λy. y) x = x]: a closed polymorphic rule nothing else in a
   search can stand in for, since unification does not beta-reduce. *)
let identity_rule =
  let alpha = make_type_variable "α" in
  let x = make_variable ("x", alpha) and y = make_variable ("y", alpha) in
  Logic.generalise x (Conversion.beta_conversion (make_application (make_abstraction (y, y), x)))

(* A goal that needs the rule at two types. *)
let at_two_types = "(λy:α. y) (a:α) = a ∧ (λz:β. z) (b:β) = b"

(* What [obtain] asks of a configuration of [size] facts about nine points:
   that the facts, stated with their witnesses, give any thesis that follows
   from the conditions for every choice of the points. Each condition is a
   fact [line x y z] over three distinct points, the first three sharing no
   point, so that matched one at a time in order they could be matched
   at every fact before a later condition says which one the proof needs.
   With [extra], the conditions ask for one fact the configuration lacks,
   and there is no proof. *)
let configuration ?(extra = false) size =
  let points = ["a"; "b"; "c"; "ab"; "bc"; "ca"; "ab'"; "bc'"; "ca'"] in
  let seeds = [("a", "b", "c"); ("ab", "bc", "ca"); ("ab'", "bc'", "ca'")] in
  let triples = List.concat_map (fun x -> List.concat_map (fun y -> List.filter_map (fun z ->
      if x <> y && y <> z && x <> z && not (List.mem (x, y, z) seeds) then Some (x, y, z) else None) points) points) points in
  let facts = List.filteri (fun i _ -> i < size) (seeds @ triples)
              |> List.map (fun (x, y, z) -> Printf.sprintf "line %s %s %s" x y z) in
  let conditions = if extra then facts @ ["line a a a"] else facts in
  let binders = String.concat " " (List.map (fun point -> point ^ ":α") points) in
  Printf.sprintf "(∃%s. %s) ⇒ (∀%s. %s ⇒ thesis) ⇒ thesis" binders (String.concat " ∧ " facts)
    binders (String.concat " ⇒ " conditions)

let () =
  run "the grade records the reasoning" (fun () ->
      refused_with "a classical refutation is refused under a constructive bound" "blast: grade C exceeds the goal's grade I" (fun () ->
          prove ~bound:World.intuitionistic (prop "p ∨ ¬p") (Blast.blast []));
      check "a negated goal is denied by assuming what it denies, which asks for nothing"
        (is_constructive (prove ~bound:World.intuitionistic (prop "¬(p ∧ ¬p)") (Blast.blast [])));
      check "and the goal's universal and implicational structure is stripped first"
        (is_constructive (prove ~bound:World.intuitionistic (prop "(∀x:α. ¬P x) ⇒ ¬(∃x. P x)") (Blast.blast [])));
      (* Injectivity on a set restricted to a subset: the refutation denies
         the equation it concludes, which only reductio restores, while an
         intuitionistic proof from the same facts needs none. *)
      let injected = Conversion.assumption (prop "∀u v:α. (L:α → prop) u ⇒ L v ⇒ (f:α → β) u = f v ⇒ u = v") in
      let inside = Conversion.assumption (prop "∀u:α. (R:α → prop) u ⇒ (L:α → prop) u") in
      let restricted = prop "∀u v:α. (R:α → prop) u ⇒ R v ⇒ (f:α → β) u = f v ⇒ u = v" in
      let facts = [ injected; inside ] in
      let goal = { (mk_goal ~bound:classical ~ctx:(free_variables_of_list (restricted :: List.map conclusion facts)) restricted)
                   with asl = List.map (fun th -> ("", th)) facts } in
      check "a proof needing no classical rule stands at I under a bound admitting C"
        (match Blast.blast [] goal with
         | [], justify -> let theorem = justify [] in is_constructive theorem && alpha_equal (conclusion theorem) restricted
         | _ -> false);
      check "while one that needs the excluded middle stays at C"
        (at World.classical (bl "p ∨ ¬p") && at World.classical (bl "((p ⇒ q) ⇒ p) ⇒ p")));
  run "the parameter discipline" (fun () ->
      refused_with "a witness may not mention a parameter introduced after it" "blast: no proof found" (fun () ->
          bl "(∀y:β. ∃x:α. R x y) ⇒ (∃x. ∀y. R x y)");
      refused_with "and the drinker's paradox needs a type with an element" "blast: no proof found; an existential goal was left without a witness, which an empty type cannot supply" (fun () ->
          bl "∃x:α. P x ⇒ (∀y:α. P y)");
      check "where denying the existential instead needs none"
        (at World.classical (bl "(∃x:α. P x) ∨ (∀x:α. ¬P x)")));
  run "depth" (fun () ->
      (* Two instances of the same universal, so one round is not enough. *)
      let twice = prop "(∀x:nat. P x ⇒ P (Suc x)) ⇒ P Zero ⇒ P (Suc (Suc Zero))" in
      refused_with "a search too shallow gives up" "blast: no proof found" (fun () ->
          prove ~bound:classical twice (Blast.blast ~depth:1 []));
      check "and a deeper one succeeds"
        (is_constructive (prove ~bound:classical twice (Blast.blast ~depth:2 [])));
      check "where splitting a branch costs nothing, since it cannot go on for ever"
        (at World.classical
           (prove ~bound:classical
              (prop "(p ∨ q) ∧ (r ∨ s) ⇒ (q ∨ p) ∧ (s ∨ r)")
              (Blast.blast ~depth:0 []))));
  run "a biconditional gives its other side whole" (fun () ->
      let control = Search_control.start { Search_control.default with max_steps = 20_000 } in
      let b = "(∃q:α. L q) ∧ (∃r:α. U r) ∧ (∀q r:α. R q r ⇒ L r ⇒ L q) ∧ (∀q. L q ⇒ ∃r. R q r ∧ L r) \
               ∧ (∀q r:α. R q r ⇒ U q ⇒ U r) ∧ (∀r. U r ⇒ ∃q. R q r ∧ U q) ∧ (∀q. ¬(L q ∧ U q)) \
               ∧ (∀q r:α. R q r ⇒ L q ∨ U r)" in
      check "proved within a small budget"
        (World.leq (grade (prove ~bound:classical (prop ("(a ⇔ " ^ b ^ ") ⇒ a ⇒ " ^ b))
                             (Blast.blast ~control []))) classical));
  run "the proof may rest only on the goal's assumptions" (fun () ->
      let p = prop "(p:prop)" in
      refused_with "a supplied theorem with a hypothesis of its own is refused"
        "blast: no proof found"
        (fun () -> Blast.blast [ Conversion.assumption p ] (mk_goal ~bound:classical p));
      check "where the same hypothesis assumed by the goal is accepted"
        (match Blast.blast [] { (mk_goal ~bound:classical p) with asl = [ ("", Conversion.assumption p) ] } with
         | [], _ -> true
         | _ -> false));
  run "a polymorphic rule is used at two types in one proof" (fun () ->
      let theorem = prove ~bound:classical (prop at_two_types) (Blast.blast [ identity_rule ]) in
      check "each instance is discharged at its own types" (List.is_empty (hypotheses theorem)));
  run "an unrelated hypothesis does not freeze a polymorphic rule" (fun () ->
      let premise = prop "(p:prop)" in
      let conditional = Logic.undischarge (Logic.discharge premise identity_rule) in
      let control = Search_control.start { Search_control.default with max_steps = 5_000 } in
      let goal = prop at_two_types in
      let assumed = { (mk_goal ~bound:World.intuitionistic ~ctx:(free_variables_of_list [goal; premise]) goal)
                      with asl = ["premise", Conversion.assumption premise] } in
      let theorem = match Blast.blast ~control [conditional] assumed with
        | [], justify -> Logic.discharge premise (justify [])
        | _ -> failwith "the conditional polymorphic rule left goals" in
      check "the same conditional fact works at two types constructively"
        (is_constructive theorem && List.is_empty (hypotheses theorem));
      let required = prop "(u:prop) ∧ v" in
      let dependent = Logic.right_conjunct (Conversion.assumption required) in
      refused_reporting "specialization does not discard a fact's actual hypothesis"
        "blast: no proof found"
        (fun () -> prove ~bound:classical ~ctx:(free_variables required)
            (prop "(v:prop)") (Blast.blast [dependent])));
  run "supplied dependencies follow introductions inside the goal" (fun () ->
      let premise = prop "(p:prop)" in
      let conditional = Logic.undischarge (Logic.discharge premise identity_rule) in
      let control () = Search_control.start { Search_control.default with max_steps = 5_000 } in
      let theorem = prove ~bound:World.intuitionistic (prop ("p ⇒ " ^ at_two_types))
          (Blast.blast ~control:(control ()) [conditional]) in
      check "a premise introduced by the goal is discharged after evidence is used"
        (is_constructive theorem && List.is_empty (hypotheses theorem));
      let separated = prop "(p ⇒ (λy:α. y) (a:α) = a) ∧ (p ⇒ (λz:β. z) (b:β) = b)" in
      let theorem = prove ~bound:World.intuitionistic separated (Blast.blast ~control:(control ()) [conditional]) in
      check "separate introductions renew the conditional scheme at each type"
        (is_constructive theorem && List.is_empty (hypotheses theorem));
      let mono = instantiate_type_variables [(Syntax.nat_type, to_type_variable (make_type_variable "α"))] conditional in
      let cases = Logic.left_disjunction mono Syntax.falsity_term in
      let theorem = prove ~bound:World.intuitionistic (prop "p ⇒ (λy:nat. y) (a:nat) = a")
          (Blast.blast ~control:(control ()) [cases]) in
      check "case evidence does not add the discharged premise back"
        (is_constructive theorem && List.is_empty (hypotheses theorem)));
  run "the reasoner's introduction rules are used backwards and its destruction rules on a major premise" (fun () ->
      let theorem = prove ~bound:classical (prop at_two_types) (Blast.blast ~introductions:[ identity_rule ] [ identity_rule ]) in
      check "its conclusion meets each denied equation" (List.is_empty (hypotheses theorem));
      (* Thirty introduction rules whose premises mention the goal's atoms,
         as the classical rules in scope of a library goal do.  Taken
         forwards from every atom they connect to, each instance splits the
         branch, at every level of a search whose proof is four instances
         deep: the denied existential, the tail, the closeness and the
         membership. *)
      let distractors = List.concat (List.init 15 (fun i ->
          List.map (fun s -> prove ~bound:classical (prop s) (Blast.blast []))
            [ Printf.sprintf "∀x:α. inside x ⇒ inside x ∨ other%d x" i; Printf.sprintf "∀x:α. near x ⇒ near x ∨ far%d x" i ])) in
      let tail = "(∀y:α. inside y ⇒ near y ⇒ fine y) ⇒ (∀n:nat. inside (s n)) ⇒ (∀n:nat. le N n ⇒ near (s n)) \
                  ⇒ ∃M:nat. ∀n. le M n ⇒ fine (s n)" in
      let control = Search_control.start { Search_control.default with max_steps = 20_000 } in
      check "used only backwards they leave the proof within a small budget"
        (is_constructive (prove ~bound:classical (prop tail) (Blast.blast ~control ~introductions:distractors distractors)));
      (* Destruction rules concluding the goal's atoms from premises nothing
         on the branch states: taken wherever they connect, each puts its
         conclusion at variables on a branch of its own. *)
      let destructions = List.init 30 (fun i ->
          Conversion.assumption (prop (Printf.sprintf "∀x:α. guard%d x ⇒ near x" i))) in
      let control = Search_control.start { Search_control.default with max_steps = 20_000 } in
      check "and destruction rules used only on a major premise do too"
        (is_constructive (prove ~bound:classical (prop tail) (Blast.blast ~control ~eliminations:destructions destructions))));
  run "a rule is tried against a formula only where their head constants could meet" (fun () ->
      let meet a b = Blast.may_meet (prop a) (prop b) in
      check "different constants are passed over" (not (meet "(p:prop) ∧ q" "(r:prop) ∨ s"));
      check "the same constant is kept" (meet "(p:prop) ∧ q" "(r:prop) ∧ s");
      check "as is an equation beside another" (meet "(x:α) = y" "(u:α) = v");
      check "denials are compared past the denial" (not (meet "¬((p:prop) ∧ q)" "¬((r:prop) ∨ s)"));
      check "and a denial is kept beside a denial of the same constant" (meet "¬((p:prop) ∧ q)" "¬((r:prop) ∧ s)");
      check "a denial is passed over beside a formula that denies nothing" (not (meet "¬((p:prop) ∧ q)" "(r:prop) ∧ s"));
      check "a variable at the head of the rule's formula rules nothing out" (meet "(P:α → prop) x" "(r:prop) ∧ s");
      check "nor does one at the head of the branch's" (meet "(p:prop) ∧ q" "(Q:α → prop) y");
      let meta = make_variable ("?0", prop_type) in
      check "nor does a metavariable" (Blast.may_meet (prop "(p:prop) ∧ q") meta);
      check "unless it is bound to a formula headed by a different constant"
        (not (Blast.may_meet ~resolve:(fun tm -> if tm == meta then prop "(r:prop) ∨ s" else tm) (prop "(p:prop) ∧ q") meta)));
  run "an elimination rule concluding a thesis of its own is used with ⊥ for it" (fun () ->
      (* [mem y S ⇒ (mem y S ⇒ thesis) ⇒ thesis], the shape of an obtain-style
         elimination rule such as the one for membership of a span.  With
         its thesis left open, each instance's thesis closed against
         whatever the branch denied, binding it to formulae that held the
         next instance's thesis, and the search never came back. *)
      let alpha = make_type_variable "α" and sigma = make_type_variable "σ" in
      let mem = make_variable ("mem", Syntax.make_function_type (alpha, Syntax.make_function_type (sigma, prop_type))) in
      let y = make_variable ("y", alpha) and set = make_variable ("S", sigma) and thesis = make_variable ("thesis", prop_type) in
      let member = Syntax.make_applications (mem, [ y; set ]) in
      let minor = Syntax.make_implication (member, thesis) in
      let elimination =
        List.fold_right Logic.generalise [ y; set; thesis ]
          (Logic.discharge member (Logic.discharge minor (Logic.modus_ponens (Conversion.assumption minor) (Conversion.assumption member)))) in
      let control = Search_control.start { Search_control.default with max_steps = 1_000 } in
      refused_with "a goal it cannot prove is given up within a small budget" "blast: no proof found" (fun () ->
          prove ~bound:classical (prop "(mem:α → σ → prop) (a:α) (A:σ) ⇒ ¬(q:prop) ⇒ (r:prop)")
            (Blast.blast ~depth:3 ~control ~eliminations:[ elimination ] [ elimination ])));
  run "an induction step concluding a universal is used as an introduction rule" (fun () ->
      (* The step of an induction, [∀m. P m ⇒ ∀x. lo (S m) x ⇒ ∃s. C x s],
         given as an introduction rule for the case [P m ⇒ P (S m)].  Its
         conclusion past its antecedent is a universal, while the goal's is
         taken apart before it is denied, so as it stood the rule met no
         denial, and the search went through every other rule to its full
         depth: with the reasoner's rules in scope, the time of a library
         build.  Here thirty rules stand in for those, and the step must be
         taken within a small budget. *)
      let step = Conversion.assumption (prop "∀m:ν. (∀x:α. (lo:ν → α → prop) m x ⇒ ∃s:β. (C:α → β → prop) x s) \
                                              ⇒ ∀x. lo ((S:ν → ν) m) x ⇒ ∃s. C x s") in
      let distractors = List.init 30 (fun i ->
          Conversion.assumption (prop (Printf.sprintf "∀x:α. (∃s:β. (C:α → β → prop) x s) ∨ (far%d:α → prop) x ⇒ ∃s. C x s" i))) in
      let goal = prop "(∀x:α. (lo:ν → α → prop) (m:ν) x ⇒ ∃s:β. (C:α → β → prop) x s) ⇒ ∀x. lo ((S:ν → ν) m) x ⇒ ∃s. C x s" in
      let rules = step :: distractors in
      let control = Search_control.start { Search_control.default with max_steps = 2_000 } in
      let goal = { (mk_goal ~bound:classical goal) with ambient = List.map (fun th -> ("", th)) rules } in
      check "the step is taken at the case's denial"
        (match Blast.blast ~control ~introductions:rules rules goal with [], _ -> true | _ -> false));
  run "unique existence is taken apart and proved" (fun () ->
      (* As Isabelle's ex1E and ex1I: a unique existence on the branch gives
         a witness and its uniqueness, and one denied is refuted by a
         witness and its uniqueness.  Within a small budget. *)
      List.iter (fun goal ->
          let control = Search_control.start { Search_control.default with max_steps = 20_000 } in
          check goal (at World.classical (prove ~bound:classical (prop goal) (Blast.blast ~control []))))
        [ "(∃!x:α. p x) ⇒ ∃x. p x";
          "(∃!x:α. p x) ⇒ p a ⇒ p b ⇒ a = b";
          "p (a:α) ⇒ (∀y. p y ⇒ y = a) ⇒ ∃!x. p x";
          "(∃!x:α. p x) ⇒ (∀x. p x ⇒ q x) ⇒ ∃x. q x" ]);
  run "obtaining from a large configuration matches its conditions together" (fun () ->
      (* Under a constructive bound the refutation blast finds is classical,
         so the intuitionistic search proves the goal again: both match the
         seventy-two conditions together, in a few steps for each. *)
      let control = Search_control.start {Search_control.default with max_steps = 5_000} in
      check "blast and the intuitionistic search both prove it within a small budget"
        (is_constructive (prove ~bound:World.intuitionistic (prop (configuration 72)) (Blast.blast ~control [])));
      let control = Search_control.start {Search_control.default with max_steps = 5_000} in
      check "and the intuitionistic search does on its own"
        (is_constructive (prove ~bound:World.intuitionistic (prop (configuration 72)) (Iprover.iprover ~control []))));
  run "a search through a configuration's conditions can be cancelled" (fun () ->
      (* With a condition the configuration lacks, the instances carried as
         far as the conditions go are each a choice, and there are very many;
         the search goes through them polling for cancellation. *)
      let polls = ref 0 in
      let control = Search_control.start {Search_control.default with
                                          max_steps = max_int; cancelled = (fun () -> incr polls; !polls > 100_000)} in
      check "the search stops once cancelled"
        (match prove ~bound:classical (prop (configuration ~extra:true 72)) (Blast.blast ~control []) with
         | _ -> false
         | exception Search_control.Cancelled -> true));
  run "an instance that adds nothing new to its branch is not refuted again" (fun () ->
      (* [∀a. mm a ⇒ ff a = ll xs] beside [mm z] gives [ff z = ll xs], and
         gives it again at every level, once directly and once on the branch
         whose denial of [mm ?a] closed against [mm z].  The goal does not
         follow, so the search goes to its full depth: refuting each copy as
         a branch of its own, it spent over a hundred thousand steps at
         depth seven, four times what it needs. *)
      let goal = prop "(∀a:α. (mm:α → prop) a ⇒ (ff:α → ν) a = (ll:β → ν) (xs:β)) ⇒ mm (z:α) ⇒ (gg:α → ν) z = ll xs" in
      let control = Search_control.start { Search_control.default with max_steps = 50_000 } in
      refused_reporting "the search gives up within its budget" "blast: no proof found after blast used" (fun () ->
          prove ~bound:classical goal (Blast.blast ~depth:7 ~control [])));
  run "an introduction rule without a universal is used only backwards" (fun () ->
      (* [perm nil nil], one of the reasoner's introduction rules, with a
         destruction rule of the same theory that conses onto both sides.
         On the branch as a fact, it met the destruction rule, whose
         instances, from it and from one another, went on to the full depth
         on a goal about something else entirely. *)
      let rules = List.map (fun s -> Conversion.assumption (prop s))
          [ "(perm:σ → σ → prop) (nil:σ) nil"; "∀x y z:σ. (perm:σ → σ → prop) x y ⇒ perm y z ⇒ perm x z" ] in
      let destructions = [ Conversion.assumption (prop "∀x y:σ. (perm:σ → σ → prop) x y ⇒ perm ((cons:σ → σ) x) (cons y)") ] in
      let control = Search_control.start { Search_control.default with max_steps = 2_000 } in
      refused_with "a goal about something else is given up at once" "blast: no proof found" (fun () ->
          prove ~bound:classical (prop "(mm:α → prop) (a:α) ⇒ (q:prop)")
            (Blast.blast ~control ~introductions:rules ~eliminations:destructions (rules @ destructions)));
      (* [(λy. y) b = b], which unification cannot see, since it does not
         beta-reduce: only the rule closes the denial of it. *)
      let b = make_variable ("b", make_type_variable "α") in
      let y = make_variable ("y", make_type_variable "α") in
      let rule = Conversion.beta_conversion (make_application (make_abstraction (y, y), b)) in
      check "and closes the denial it meets"
        (is_constructive (prove ~bound:classical (prop "(λy:α. y) (b:α) = b") (Blast.blast ~introductions:[ rule ] [ rule ]))));
  run "direct tableau observes cancellation during reconstruction" (fun () ->
      let alpha = make_type_variable "alpha" in
      let x = make_variable ("x", alpha) and witness = make_variable ("a", alpha) in
      let goal = Syntax.make_exists (x, Syntax.truth_term) in
      let cancelled = ref false and completed = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let inhabitant _ =
        cancelled := true;
        for _ = 1 to 200 do Work_budget.step () done;
        completed := true;
        Some witness in
      let outcome = match prove ~bound:classical ~ctx:[witness] goal
          (Blast.blast ~control ~inhabitant []) with
        | exception Search_control.Cancelled -> true
        | _ -> false in
      check (Printf.sprintf "kernel work is interrupted before the callback completes (cancelled=%b completed=%b)" outcome !completed)
        (outcome && not !completed));
  run "branch scans poll cancellation during a tableau round" (fun () ->
      let p = make_variable ("target", prop_type) in
      let others = List.init 60 (fun i -> make_variable ("irrelevant" ^ string_of_int i, prop_type)) in
      let goal = {(Tactics.mk_goal ~bound:classical ~ctx:(p :: others) p) with
                  asl = List.mapi (fun i q -> string_of_int i, Conversion.assumption q) (others @ [p])} in
      let polls = ref 0 in
      let cancelled () =
        if List.exists (fun line -> contains line "depth ") (Proof_trace.snapshot ()) then incr polls;
        !polls >= 5 in
      let control = Search_control.start {Search_control.default with cancelled} in
      let result, _ = Proof_trace.record ~level:Proof_trace.Spans ~max_nodes:100 Proof_trace.Method "test"
          (fun () -> Blast.blast ~control [] goal) in
      check "cancellation is observed while the branch is scanned"
        (match result with Error (Search_control.Cancelled, _) -> true | _ -> false));
  run "obtain recognition respects differently typed shadowing" (fun () ->
      let alpha = make_type_variable "alpha" in
      let thesis = make_variable ("t", prop_type) and witness = make_variable ("t", alpha) in
      let pp = make_variable ("pp", Syntax.make_function_type (alpha, prop_type)) in
      let qq = make_variable ("qq", Syntax.make_function_type (alpha, prop_type)) in
      let p = make_application (pp, witness) and q = make_application (qq, witness) in
      let premise = Syntax.make_forall (witness, Syntax.make_implication (p, Syntax.make_implication (q, thesis))) in
      let obtained = Syntax.make_forall (thesis, Syntax.make_implication (premise, thesis)) in
      let goal = Syntax.make_implication (obtained, Syntax.make_exists (witness, q)) in
      let control = Search_control.start {Search_control.default with max_steps = 80} in
      let theorem = Work_budget.with_limit ~steps:200_000 ~poll:ignore (fun () ->
          prove ~bound:classical ~ctx:[pp; qq] goal (Blast.blast ~control [])) in
      check "the valid obtain implication reconstructs within the budget"
        (Kernel.alpha_equal (conclusion theorem) goal && is_constructive theorem));
  run "an obtain's statement is taken at ⊥ for its thesis" (fun () ->
      (* [∀t. (∀xs. p xs ⇒ s = l xs ⇒ t) ⇒ t], what [obtain] states, as
         [enumeration] does.  Instantiated afresh, its thesis closed against
         whatever the branch denied, binding it to the next instance, whose
         thesis held the one after: the terms each step walked doubled, and
         the search ran for minutes on a few hundred steps.  At ⊥ it is the
         existential it states, and the proof takes a handful of steps. *)
      let obtained = "(∀t:prop. (∀x:σ. (pp:σ → prop) x ⇒ (qq:σ → prop) x ⇒ t) ⇒ t)" in
      let control = Search_control.start { Search_control.default with max_steps = 50 } in
      check "within fifty steps"
        (is_constructive (prove ~bound:classical (prop (obtained ^ " ⇒ ∃x:σ. qq x")) (Blast.blast ~control []))));
  run "a witness the search leaves open is given an inhabitant of its type" (fun () ->
      (* A fresh name outside every finite set, every formula's free names
         and every list: the proof chooses the name and leaves the list
         open, a free variable of its own, which a type that may be empty
         cannot supply.  Each such proof was rejected, and both searches
         spent their whole budget on a goal they had proved in a few steps.
         A variable of the goal's context at the type serves. *)
      let goal =
        "(∀a:α. ∀e:β. ∀n:α. ∃x:ν. ¬(mem:ν → α → prop) x a ∧ ¬(fv:ν → β → prop) x e ∧ ¬(inl:ν → α → prop) x n) ⇒ \
         (∀w:ν. ¬mem w (aa:α) ⇒ ¬fv w (ee:β) ⇒ (t:prop)) ⇒ t" in
      let control () = Search_control.start { Search_control.default with max_steps = 200 } in
      check "by blast"
        (is_constructive (prove ~bound:classical (prop goal) (Blast.blast ~control:(control ()) [])));
      check "by iprover"
        (is_constructive (prove ~bound:World.intuitionistic (prop goal) (Iprover.iprover ~control:(control ()) []))));
  run "a universal that concludes a denied goal whole closes the branch" (fun () ->
      (* A cited fact stated with its quantifiers bracketed another way is
         the goal after its introductions.  The denied conjunction, with its
         biconditional and nested quantifiers, was split first, and the fact
         instantiated afresh on a branch for each part: some twenty thousand
         steps, where one instance serves. *)
      let body = "A i ∧ (∀p. In p C ⇒ R p i ⇒ ∃v. In v C ∧ S p v) ∧ \
          (∀c. In c C ⇒ (Tt c o ⇔ ∃p. In p C ∧ R p i ∧ S p c))" in
      let fact = Conversion.assumption (prop (Printf.sprintf "∀i o. In i C ⇒ In o C ⇒ E i o ⇒ %s" body)) in
      let goal = prop (Printf.sprintf "∀i. In i C ⇒ ∀o. In o C ⇒ E i o ⇒ %s" body) in
      let control () = Search_control.start { Search_control.default with max_steps = 2_000 } in
      check "as a cited fact"
        (match Blast.blast ~control:(control ()) [ fact ] { (mk_goal ~bound:classical goal) with ambient = [ ("", fact) ] } with
         | [], _ -> true
         | _ -> false);
      check "as an assumption"
        (is_constructive
           (prove ~bound:classical (Syntax.make_implication (conclusion fact, goal)) (Blast.blast ~control:(control ()) [])));
      (* A characterisation by an equivalence, as a decoding fact states it. *)
      let decoded = Conversion.assumption (prop "∀a:α. In a (C:γ) ⇒ (Mem a (K:α) ⇔ (Mem a (S:α) ∧ ∃f s. In f C ∧ In s C ∧ Edge (l:α) f a ∧ Edge (r:α) s a ∧ Mem f s))") in
      let goal = prop "In (a:α) (C:γ) ⇒ (Mem a (K:α) ⇔ (Mem a (S:α) ∧ ∃f s. In f C ∧ In s C ∧ Edge (l:α) f a ∧ Edge (r:α) s a ∧ Mem f s))" in
      check "an equivalence one instance of a cited fact states"
        (match Blast.blast ~control:(control ()) [ decoded ] { (mk_goal ~bound:classical goal) with ambient = [ ("", decoded) ] } with
         | [], _ -> true
         | _ -> false));
  run "an injectivity fact is used at the equation it concludes, whatever the members" (fun () ->
      (* [∀a b o. a ∈ C ⇒ b ∈ C ⇒ o ∈ C ⇒ (S a ∧ S b) ∧ E a o ∧ E b o ⇒ a =
         b], cited beside the memberships and edges of two members and a
         fact deriving [S] from membership of a subset, proves their
         equality.  Its conclusion meets the denied equation, which fixes [a]
         and [b]; its edges fix [o].  Matched by its membership antecedents
         first, it was tried at every triple of members before the edges, a
         conjunction it passed over, could say which one the proof needs: a
         cost that grows with the cube of the members, and in a theory with
         the facts of a configuration beside it, took minutes. *)
      let injective = "∀a b o:α. In a (C:γ) ⇒ In b (C:γ) ⇒ In o (C:γ) ⇒ ((Src a ∧ Src b) ∧ E a o ∧ E b o) ⇒ a = b" in
      let source = "∀e:α. In e (C:γ) ⇒ Rest e ⇒ Src e" in
      let attempt members =
        let others = List.init members (fun n -> Printf.sprintf "In (m%d:α) (C:γ)" n) in
        let facts = List.map (fun s -> Conversion.assumption (prop s))
            ([ injective; source; "In (i:α) (C:γ)"; "In (j:α) (C:γ)"; "In (k:α) (C:γ)"; "Rest (i:α)"; "Rest (j:α)";
               "E (i:α) (k:α)"; "E (j:α) (k:α)" ] @ others) in
        let ctx = List.concat_map (fun th -> free_variables (conclusion th)) facts in
        let control = Search_control.start { Search_control.default with max_steps = 3_000 } in
        let goal = { (mk_goal ~bound:classical ~ctx (prop "(i:α) = j")) with ambient = List.map (fun th -> ("", th)) facts } in
        match Blast.blast ~control facts goal with [], _ -> Search_control.used control | _ -> max_int in

      let small = attempt 0 and large = attempt 12 in
      check (Printf.sprintf "within a small budget (%d steps, and %d beside twelve more members)" small large)
        (small < 3_000 && large < 3_000);
      check "and the steps do not grow with the cube of the members" (large < 4 * small));
  run "an introduction rule that concludes the goal's equivalence is used on its denial" (fun () ->
      (* [intro:] cites a fact for use backwards, on a formula the goal
         denies.  The goal's denied equivalence was split into its two
         directions before the rule could meet it, so that the rule, whose
         conclusion is the equivalence, never applied and the search ran
         through every other fact to its full depth. *)
      let statement = "∀v:α. In v (C:γ) ⇒ P v ⇒ ∀e:α. In e (C:γ) ⇒ Q e ⇒ \
          (Rr v e ⇔ (S v e ∧ (∃w:α. In w (C:γ) ∧ Tr v e w)))" in
      let rule = Conversion.assumption (prop statement) in
      let goal = { (mk_goal ~bound:classical ~ctx:(free_variables (conclusion rule)) (prop statement)) with ambient = [ ("", rule) ] } in
      let control = Search_control.start { Search_control.default with max_steps = 500 } in
      check "within a small budget"
        (match Blast.blast ~control ~introductions:[ rule ] [ rule ] goal with [], _ -> true | _ -> false));
  run "a search that spends its budget says how far it went" (fun () ->
      let contains text part =
        let n = String.length part in
        let rec at i = i + n <= String.length text && (String.sub text i n = part || at (i + 1)) in
        at 0 in
      let control = Search_control.start { Search_control.default with max_steps = 150 } in
      match prove ~bound:classical
              (prop "(∀x:α. P x ⇒ Q x) ⇒ (∀x. Q x ⇒ P x) ⇒ (∀x. R x ⇒ P x) ⇒ ∀x. R x ⇒ (Tg:prop)")
              (Blast.blast ~control []) with
      | exception Search_control.Resource_limit {message; _} ->
          check "the failure names the search and the work it did"
            (contains message "blast used" && contains message "instances of universal facts")
      | _ -> check "the goal is not proved" false);
    run "an instance carried past an antecedent it cannot match keeps the form of its denial" (fun () ->
      (* [M] is equated with a term on the branch, so the universal
         [∀g. M = c g H ⇒ P g ⇒ ⊥] is rewritten and then instantiated at the
         goal's parameter, matching [P g] and passing over the reflexive
         antecedent: the instance is [¬(c g H = c g H)].  Its formula was
         written [¬x] while its proof concluded [x ⇒ ⊥], so cutting one from
         the other left the denial behind as a hypothesis mentioning the
         parameter, and generalising the parameter was refused by the kernel. *)
      check_ok "a fact of the goal" (check_theory theory_initial "BlastDenial" {|lemma (at grade C) denied_application:
    fixes P : α → prop
      and M H : β
      and c : α → β → β
  assumes h: ∀g. M = c g H ⇒ P g ⇒ ⊥
    shows ∀g. P g ⇒ M ≠ c g H
using h
by blast
|});
      check_ok "a fact chained from a local step" (check_theory theory_initial "BlastDenial" {|lemma (at grade C) denied_chained:
    fixes P : α → prop
      and M H : β
      and c : α → β → β
  assumes h: ∀g. M = c g H ⇒ P g ⇒ ⊥
    shows ∀g. P g ⇒ M ≠ c g H
proof -
  have ⊥ if equal: M = c g H and g_in: P g for g : α
    using h equal g_in
    by blast
  then show ?thesis
    by blast
qed
|}));
  run "the thesis of an obtain is denied as the existential of its conditions" (fun () ->
      (* The continuation concludes the thesis whatever its witness, which
         only the existential [complete] gives, at an instance nothing but
         the continuation's own antecedent determines.  With the thesis
         denied, the continuation was instantiated before anything said at
         which instance, [complete]'s antecedent was denied before its
         conclusion could meet anything, and the search ran its full depth,
         some two hundred thousand steps, without a proof. *)
      let control = Search_control.start { Search_control.default with max_steps = 5_000 } in
      check_ok "an obtain from a sampled sequence" (check_document ~control Fixture.theory {|theory BlastObtain where
lemma sampled_lift:
    fixes R : β → α → α → prop
      and a : β → α
      and s f : β → β
  assumes complete: ∀b : β → α. (∀n. R n (b (s n)) (b n)) ⇒ (∃x. ∀n. R n x (b n))
      and sampled: ∀n. R n (a (f (s n))) (a (f n))
    shows ∃x. ∀n. R n x (a (f n))
proof -
  obtain x where ∀n. R n x (a (f n))
    using complete sampled
    by blast
  then show ?thesis
    by blast
qed
|});
      check (Printf.sprintf "within a small budget: %d search steps" (Search_control.used control))
        (Search_control.used control <= 200);
      (* With no clause the thesis is [⊥], and with two it is the
         disjunction of their cases, each proved back through its clause. *)
      check "no clause"
        (is_constructive (prove ~bound:World.intuitionistic (prop "∀(P:α → prop) a thesis. (∀x. ¬P x) ⇒ P a ⇒ thesis")
                            (Blast.blast [])));
      check "one clause per case of a disjunction"
        (World.leq (grade (bl "∀(P:α → prop) (Q:α → prop) a b thesis. P a ∨ Q b ⇒ \
            (∀x. P x ⇒ thesis) ⇒ (∀y z. Q y ⇒ Q z ⇒ thesis) ⇒ thesis")) classical);
      (* Its conditions are met by a witness only an equation between
         propositions gives, which the intuitionistic search proves by
         reflexivity, so the proof asks for no more than grade I. *)
      check "a witness given by an equation between propositions, at grade I"
        (is_constructive (prove ~bound:World.intuitionistic
           (prop "∀thesis. (∀x:prop. x = ⊤ ⇒ x = ⊤ ⇒ thesis) ⇒ thesis") (Blast.blast [])));
      check_ok "an obtain of it in a document, at grade I" (check_document Fixture.theory {|theory BlastObtainedWitness where
lemma witness:
  obtains x where x = ⊤
      and x = ⊤
using that by blast
|}));
  run "an obtain passing on the witnesses of an assumed existential" (fun () ->
      (* One assumed existential, opened, and its six witnesses passed on
         to the continuation, whose conditions are the existential's own,
         renamed: one of them an existential, which the opened assumption
         has already taken apart, and one a universal. *)
      let control = Search_control.start { Search_control.default with max_steps = 200 } in
      let goal = prop "∀(layout : β → γ → ρ → prop) (es : σ → β) (ed : δ → γ) (mem : ν → γ → prop) (zero : τ) \
          (positive : κ → prop) (p : δ → ω → (ν → τ) → π) (placed : β → ρ → μ → ω) (position : ζ → μ) \
          (price : κ → κ → κ → π) (f : ζ → κ) thesis. \
          (∃S D R T k h. layout (es S) (ed D) R ∧ (∃x. mem x (ed D) ∧ ¬T x = zero) ∧ positive k ∧ \
             (∀z. p D (placed (es S) R (position z)) T = price k (f z) h)) ⇒ \
          (∀E D Q T k h. layout (es E) (ed D) Q ⇒ (∃x. mem x (ed D) ∧ ¬T x = zero) ⇒ positive k ⇒ \
             (∀z. p D (placed (es E) Q (position z)) T = price k (f z) h) ⇒ thesis) ⇒ thesis" in
      let proved =
        try World.leq (grade (prove ~bound:classical goal (Blast.blast ~control []))) classical
        with Search_control.Resource_limit _ -> false in
      check (Printf.sprintf "proved within a small budget: %d search steps" (Search_control.used control)) proved);
  run "an equivalence whose one side a fact states is met there first" (fun () ->
      (* A traversal of a non-empty list succeeds exactly when its parts
         do, for every function.  Instantiated and split, the equivalence
         was followed first where both sides hold: its existential, opened
         at a function and an entry still unknown, met the denied goal at
         any function whose application the goal mentions, and the search
         spent over a hundred thousand steps without a proof, before asking
         at which instance the assumption states the other side. *)
      let preamble = {|data optional α = Absent | Present α
data sequence α = Empty | Entry α (sequence α)
fun bind : optional α → (α → optional β) → optional β where
  bind Absent f = Absent |
  bind (Present x) f = f x
fun traverse : (α → optional β) → sequence α → optional (sequence β) where
  traverse f Empty = Present Empty |
  traverse f (Entry x xs) = bind (f x) (λy. bind (traverse f xs) (λys. Present (Entry y ys)))
lemma traverse_entry:
  shows traverse f (Entry x xs) = Present zs ⇔
    (∃y ys. f x = Present y ∧ traverse f xs = Present ys ∧ zs = Entry y ys)
by (cases (f x); cases (traverse f xs)) auto
|} in
      let entries fact = Printf.sprintf {|lemma entries:
    fixes g : β → optional γ
      and h : α → β
  assumes typed: traverse (λa. g (h a)) nodes = Present widths
      and split: nodes = Entry k later
    shows ∃w rest. g (h k) = Present w ∧ traverse (λa. g (h a)) later = Present rest ∧ widths = Entry w rest
using typed %s split
by blast
|} fact in
      let turned = {|lemma entry_traverse:
  shows (∃y ys. f x = Present y ∧ traverse f xs = Present ys ∧ zs = Entry y ys) ⇔
    Present zs = traverse f (Entry x xs)
by (auto simp: traverse_entry)
|} in
      let steps name text =
        let control = Search_control.start { Search_control.default with max_steps = 20_000 } in
        check_ok name (check_document ~control Fixture.theory ("theory Entries where\n" ^ preamble ^ text));
        Search_control.used control in
      let small name facts fact =
        let used = steps name (facts ^ entries fact) - steps (name ^ ", its facts") facts in
        check (Printf.sprintf "%s within a small budget: %d search steps" name used) (used <= 50) in
      small "a traversal at an abstraction" "" "traverse_entry";
      small "the equivalence and its equation turned round" turned "entry_traverse");
  finish ()
