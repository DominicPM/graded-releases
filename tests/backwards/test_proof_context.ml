(** Export must preserve dependencies that are invisible in a conclusion. *)
open Graded
open Check

let theory = Foundation.create (Bootstrap.create ())
let signature = Theory.signature theory
let control () = Search_control.start Search_control.default
let root () = Proof_context.create signature (Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term)
(* A rejection is pinned by its message, so a different check refusing the
   same input cannot pass for the one named. *)
let rejects name expected action =
  match action () with
  | _ -> check (name ^ " (accepted)") false
  | exception Refusal.Refused {reason = actual; _} -> check_eq name ~show:Fun.id expected actual
  | exception Proof_facts.Rejected diagnostic -> check_eq name ~show:Fun.id expected diagnostic.message
let one c name = List.hd (Option.get (Proof_context.find c name))
let export inner outer th = Proof_context.export ~control:(control ()) inner outer th
(* Theorems and sequents by their structure, as the kernel compares them. *)
let same_theorems = List.equal (fun left right -> Syntax.compare_thm left right = 0)
let same_sequent left right =
  let lc, lh, lt, lg = Kernel.destruct_theorem left and rc, rh, rt, rg = Kernel.destruct_theorem right in
  List.equal Kernel.term_equal lc rc && List.equal Kernel.term_equal lh rh && Kernel.term_equal lt rt && World.equal lg rg

let () =
  run "batched local labels preserve fact order, identity and dependent cuts" (fun () ->
      let assume = Kernel.assume ~context:(Kernel.Context.of_terms [pv; qv; rv]) in
      let first = Logic.modus_ponens (assume (Syntax.make_implication (pv, qv))) (assume pv) in
      let second = Logic.modus_ponens (assume (Syntax.make_implication (qv, rv))) (assume qv) in
      let labels = ["bundle", first; "", first; "bundle", second] in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic ~ctx:[pv; qv; rv] rv in
      let eager = List.fold_left (fun tactic (label, fact) ->
          Tactics.then_ tactic (Tactics.label_tac label fact)) Tactics.all_tac labels in
      let old_goals, old_finish = eager goal in
      let new_goals, new_finish = Tactics.labels_tac labels goal in
      let old_goal = List.hd old_goals and new_goal = List.hd new_goals in
      check "the label and physical theorem order is identical"
        (List.equal (fun (name, fact) (other, proof) -> name = other && fact == proof) old_goal.asl new_goal.asl);
      check "the contexts, obligations and grades are identical"
        (Tactics.compare_goal old_goal new_goal = 0);
      let original = old_finish [assume rv] in
      let batched = new_finish [assume rv] in
      check "both cuts reconstruct the same final judgement and proof dependencies"
        (Judgement.equal original batched
         && Kernel.axiom_dependencies original = Kernel.axiom_dependencies batched
         && not (List.exists (Kernel.alpha_equal qv) (Kernel.hypotheses batched))
         && List.exists (Kernel.alpha_equal pv) (Kernel.hypotheses batched)));
  run "fact value list queries observe the active work budget" (fun () ->
      let theorems = List.init 200 (fun _ -> Conversion.assumption Syntax.truth_term) in
      let values = List.map Fact_value.make theorems in
      let missing = Logic.truth in
      let limited action = match Work_budget.with_limit ~steps:50 ~poll:ignore action with
        | exception Work_budget.Exhausted -> true
        | _ -> false in
      check "collecting theorems is bounded" (limited (fun () -> Fact_value.theorems values));
      check "finding a general theorem is bounded" (limited (fun () -> Fact_value.general missing values));
      check "unbounded collection retains order and identity" (List.for_all2 (==) (Fact_value.theorems values) theorems);
      check "an absent theorem is not found" (Fact_value.general missing values = None));
  run "inheriting a context bounds the new assumption prefix" (fun () ->
      let base = Proof_context.note (root ()) "base" [Logic.truth] in
      let goal = Proof_context.goal base Syntax.truth_term in
      let assumptions = List.init 200 (fun _ -> "", Logic.truth) @ goal.asl in
      let polls = ref 0 in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> incr polls; false)} in
      polls := 0;
      let caught = match Work_budget.with_limit ~steps:50 ~poll:ignore (fun () ->
          Proof_context.create ~control ~base signature {goal with asl = assumptions}) with
        | exception Work_budget.Exhausted -> true
        | _ -> false in
      check (Printf.sprintf "the prefix is charged before grouping starts (control polls: %d)" !polls)
        (caught && !polls <= 50);
      let long_prefix = List.init 20_000 (fun _ -> "", Logic.truth) @ goal.asl in
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      let before = Gc.allocated_bytes () in
      let caught = match Proof_context.create ~control ~base signature {goal with asl = long_prefix} with
        | exception Search_control.Cancelled -> true
        | _ -> false in
      let allocated = Gc.allocated_bytes () -. before in
      check (Printf.sprintf "cancellation interrupts prefix scanning early (%.0f bytes)" allocated)
        (caught && allocated < 300_000.));
  run "a copied context tail is still inherited" (fun () ->
      (* A tactic that relabels assumptions copies the list. The facts
         inherited from the base are not bound anew, so they are not local
         labels; a tail whose labels differ is bound anew. *)
      let base = Proof_context.note (root ()) "base" [Logic.truth] in
      let goal = Proof_context.goal base Syntax.truth_term in
      let copied = List.map (fun (name, th) -> (String.concat "" [name], th)) goal.asl in
      let c = Proof_context.create ~base signature {goal with asl = ("new", Logic.truth) :: copied} in
      check "the inherited label is not local" (not (Proof_context.locally_bound c "base"));
      check "the new label is local" (Proof_context.locally_bound c "new");
      let relabelled = List.map (fun (_, th) -> ("other", th)) goal.asl in
      let c = Proof_context.create ~base signature {goal with asl = relabelled} in
      check "a relabelled tail is bound anew" (Proof_context.locally_bound c "other"));
  run "local label lookup observes the active work budget" (fun () ->
      let context = List.fold_left (fun c i -> Proof_context.note c ("label" ^ string_of_int i) [Logic.truth])
          (root ()) (List.init 200 Fun.id) in
      check "missing label lookup is bounded"
        (match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () -> Proof_context.locally_bound context "missing") with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      check "existing local labels are found" (Proof_context.locally_bound context "label42");
      check "a fresh label is absent" (not (Proof_context.locally_bound context "missing"));
      let larger = List.fold_left (fun c i -> Proof_context.note c ("label" ^ string_of_int i) [Logic.truth])
          context (List.init 600 (fun i -> i + 200)) in
      let cost c = snd (work (fun () -> Proof_context.locally_bound c "missing")) in
      let small = cost context and large = cost larger in
      check (Printf.sprintf "quadrupling local labels remains sublinear (%d / %d)" small large)
        (small > 0 && large <= 2 * small + 3);
      check "entering a nested scope clears local labels"
        (not (Proof_context.locally_bound (Proof_context.enter context) "label42")));
  run "checking fixed-variable freshness observes the active work budget" (fun () ->
      let variables = List.init 200 (fun i -> Kernel.make_variable ("v" ^ string_of_int i, Kernel.prop_type)) in
      let goal = {Tactics.(mk_goal ~bound:World.intuitionistic Syntax.truth_term) with ctx = variables} in
      let context = Proof_context.create signature goal in
      let duplicate = List.nth variables 199 in
      check "scanning earlier names is bounded before reaching a duplicate"
        (match Work_budget.with_limit ~steps:50 ~poll:ignore (fun () -> Proof_context.fix context duplicate) with
         | exception Work_budget.Exhausted -> true
         | _ | exception Failure _ -> false);
      rejects "the duplicate is still rejected" "fixed variable v199 already exists"
        (fun () -> Proof_context.fix context duplicate));
  run "case rule inspection observes cancellation" (fun () ->
      let proposition = List.fold_left (fun rest _ -> Syntax.make_disjunction (Syntax.truth_term, rest))
          Syntax.truth_term (List.init 100 Fun.id) in
      let theorem = Conversion.assumption proposition in
      let polls = ref 0 and enabled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          if !enabled then incr polls; !enabled && !polls = 20)} in
      enabled := true;
      check "cancellation during branch inspection propagates"
        (match Proof_cases.cases ~control theorem with
         | exception Search_control.Cancelled -> true
         | _ -> false);
      check "branch inspection observes the active work budget"
        (match Work_budget.with_limit ~steps:50 ~poll:ignore (fun () ->
             Proof_cases.cases ~control:(Search_control.start Search_control.default) theorem) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      let names, _ = Proof_cases.cases ~control:(Search_control.start Search_control.default) theorem in
      check "branch order remains unchanged"
        (List.length names = 101 && List.hd names = "case1" && List.nth names 100 = "case101"));
  run "continuation rule inspection observes cancellation" (fun () ->
      let result = Kernel.make_variable ("result", Kernel.prop_type) in
      let body = List.fold_left (fun rest _ -> Syntax.make_implication (result, rest))
          result (List.init 100 Fun.id) in
      let theorem = Conversion.assumption (Syntax.make_forall (result, body)) in
      let polls = ref 0 and enabled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          if !enabled then incr polls; !enabled && !polls = 20)} in
      enabled := true;
      check "cancellation during continuation inspection propagates"
        (match Proof_cases.continuation ~control theorem with
         | exception Search_control.Cancelled -> true
         | _ -> false);
      let count, _ = Proof_cases.continuation ~control:(Search_control.start Search_control.default) theorem in
      check "all alternatives are retained" (count = 100);
      let polls = ref 0 and enabled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          if !enabled then incr polls; !enabled && !polls = 20)} in
      let _, tactic = Proof_cases.continuation ~control theorem in
      enabled := true;
      check "cancellation during continuation goal construction propagates"
        (match tactic (Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term) with
         | exception Search_control.Cancelled -> true
         | _ -> false));
  run "case parameter validation observes cancellation" (fun () ->
      let parameters = List.init 200 (fun i -> "p" ^ string_of_int i) in
      let polls = ref 0 and enabled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          if !enabled then incr polls; !enabled && !polls = 20)} in
      enabled := true;
      let goal = Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term in
      check "cancellation during parameter checks propagates"
        (match Proof_cases.enter ~control ~case:(Proof_case.ordinary "branch") ~parameters goal with
         | exception Search_control.Cancelled -> true
         | _ | exception Failure _ -> false);
      rejects "duplicate names retain their diagnostic" "case branch names the parameter p twice"
        (fun () -> Proof_cases.enter ~control:(Search_control.start Search_control.default)
             ~case:(Proof_case.ordinary "branch") ~parameters:["p"; "p"] goal);
      let variable = Kernel.make_variable ("p", Kernel.prop_type) in
      let goal = {goal with ctx = [variable]} in
      rejects "an earlier fixed-variable clash retains precedence"
        "case parameter p is already a fixed variable; choose a fresh name"
        (fun () -> Proof_cases.enter ~control:(Search_control.start Search_control.default)
             ~case:(Proof_case.ordinary "branch") ~parameters:["p"; "p"] goal));
  run "induction rule setup observes cancellation" (fun () ->
      let predicate = Kernel.make_variable ("P", Kernel.prop_type) in
      let body = Syntax.make_implication (Syntax.truth_term, Syntax.truth_term) in
      let proposition = List.fold_left (fun body _ -> Syntax.make_forall (predicate, body))
          body (List.init 100 Fun.id) in
      let theorem = Conversion.assumption proposition in
      let polls = ref 0 and enabled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          if !enabled then incr polls; !enabled && !polls = 20)} in
      enabled := true;
      check "cancellation during predicate inspection propagates"
        (match let (_ : Tactics.tactic) = Proof_cases.split_induction ~control ~predicates:100 theorem in false with
         | exception Search_control.Cancelled -> true
         | value -> value);
      check "metadata extraction bounds predicate inspection without an explicit control"
        (match Work_budget.with_limit ~steps:50 ~poll:ignore (fun () ->
             Proof_cases.induction_cases_term ~predicates:100 proposition) with
         | exception Work_budget.Exhausted -> true
         | _ | exception Failure _ -> false));
  run "induction branch metadata extraction bounds conjunction traversal" (fun () ->
      let predicate = Kernel.make_variable ("P", Kernel.prop_type) in
      let branches = List.fold_left (fun left _ -> Syntax.make_conjunction (left, Syntax.truth_term))
          Syntax.truth_term (List.init 200 Fun.id) in
      let rule = Syntax.make_forall (predicate, Syntax.make_implication (branches, predicate)) in
      check "the branch list is charged before rejecting its first malformed branch"
        (match Work_budget.with_limit ~steps:50 ~poll:ignore (fun () ->
             Proof_cases.induction_cases_term ~predicates:1 rule) with
         | exception Work_budget.Exhausted -> true
         | _ | exception Failure _ -> false);
      rejects "the malformed branch is still rejected" "induction branch does not conclude its predicates"
        (fun () -> Proof_cases.induction_cases_term ~predicates:1 rule));
  run "branches named by one constructor are numbered" (fun () ->
      let predicate = Kernel.make_variable ("P", Syntax.make_function_type (Kernel.prop_type, Kernel.prop_type)) in
      let at argument = Kernel.make_application (predicate, argument) in
      let x = Kernel.make_variable ("x", Kernel.prop_type) in
      let branches = Syntax.make_conjunction (at (Syntax.make_negation Syntax.truth_term),
          Syntax.make_conjunction (at (Syntax.make_negation Syntax.falsity_term), at Syntax.truth_term)) in
      let rule = Syntax.make_forall (predicate, Syntax.make_implication (branches, Syntax.make_forall (x, at x))) in
      let truth = Ident.basename (Ident.of_string (fst (Syntax.destruct_constant Syntax.truth_term))) in
      check_eq "the names" ~show:(String.concat ", ") [ "case1"; "case2"; truth ]
        (List.map (fun (case : Proof_case.t) -> case.name) (Proof_cases.induction_cases_term ~predicates:1 rule));
      let alternatives = Syntax.make_disjunction (Syntax.make_equation (x, Syntax.make_negation Syntax.truth_term),
          Syntax.make_disjunction (Syntax.make_equation (x, Syntax.make_negation Syntax.falsity_term),
            Syntax.make_equation (x, Syntax.truth_term))) in
      let names, _ = Proof_cases.cases ~control:(control ()) (Conversion.assumption alternatives) in
      check_eq "and the alternatives" ~show:(String.concat ", ") [ "case1"; "case2"; truth ] names);
  run "fact lookup observes the active work budget" (fun () ->
      let context = List.fold_left (fun c i -> Proof_context.note c ("fact" ^ string_of_int i) [Logic.truth])
          (root ()) (List.init 200 Fun.id) in
      check "missing fact lookup is bounded"
        (match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () -> Proof_context.find_values context "missing") with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      check "an existing fact is found" (Option.is_some (Proof_context.find_values context "fact0"));
      check "a missing fact remains absent" (Option.is_none (Proof_context.find_values context "missing"));
      let larger = List.fold_left (fun c i -> Proof_context.note c ("fact" ^ string_of_int i) [Logic.truth])
          context (List.init 600 (fun i -> i + 200)) in
      let cost c = snd (work (fun () -> Proof_context.find_values c "missing")) in
      let small = cost context and large = cost larger in
      check (Printf.sprintf "quadrupling the facts keeps lookup sublinear (%d / %d)" small large)
        (small > 0 && large <= 2 * small + 3));
  run "refining many goals observes the active work budget" (fun () ->
      let goal = Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term in
      let initial = Proof_state.start signature goal in
      let many _ = List.init 200 (fun _ -> goal), (fun _ -> Logic.truth) in
      let limited action = match Work_budget.with_limit ~steps:50 ~poll:ignore action with
        | exception Work_budget.Exhausted -> true
        | _ -> false in
      check "validating many new subgoals exhausts the budget"
        (limited (fun () -> Proof_state.apply many initial));
      check "the original state remains unchanged" (List.length (Proof_state.goals initial) = 1);
      let state = Proof_state.apply many initial in
      check "applying a tactic to many obligations exhausts the budget"
        (limited (fun () -> Proof_state.apply_all Tactics.all_tac state));
      check "the original batch remains unchanged" (List.length (Proof_state.goals state) = 200);
      check "reading the goal view observes the budget" (limited (fun () -> Proof_state.goals state));
      check "reading the case view observes the budget" (limited (fun () -> Proof_state.cases state));
      check "reading the deferred view observes the budget" (limited (fun () -> Proof_state.deferred state));
      let many_facts = List.init 200 (fun i -> string_of_int i, Logic.truth) in
      check "validating a large ambient context observes the budget"
        (limited (fun () -> Proof_state.start signature {goal with ambient = many_facts})));

  run "selecting an obligation observes the active work budget" (fun () ->
      let goal = Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term in
      let many _ = List.init 200 (fun _ -> goal), (fun _ -> Logic.truth) in
      let state = Proof_state.apply many (Proof_state.start signature goal) in
      check "scanning many unmatched obligations exhausts the budget"
        (match Work_budget.with_limit ~steps:50 ~poll:ignore
                 (fun () -> Proof_state.refine_unique (fun _ -> []) state) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      check "the persistent state keeps all obligations" (List.length (Proof_state.goals state) = 200);
      let single = Proof_state.start signature goal in
      let alternatives _ = List.init 200 (fun _ -> [], (fun _ -> Logic.truth)) in
      check "comparing equivalent alternatives also observes the budget"
        (match Work_budget.with_limit ~steps:50 ~poll:ignore
                 (fun () -> Proof_state.refine_unique alternatives single) with
         | exception Work_budget.Exhausted -> true
         | _ -> false));

  run "shared signature validation remains fail-closed" (fun () ->
      let cache = Proof_state.validation signature in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term in
      let tail = ["safe", Logic.truth] in
      ignore (Proof_state.start ~validation:cache signature {goal with asl = tail});
      let foreign_signature, _ = Kernel.new_basic_definition signature
          (Syntax.make_equation (Kernel.make_variable ("Validation.foreign", Kernel.prop_type), Syntax.truth_term)) in
      let foreign = Kernel.make_constant foreign_signature ("Validation.foreign", []) in
      let bad = "bad", Conversion.assumption foreign in
      let reject goal =
        match Proof_state.start ~validation:cache signature goal with
        | exception Refusal.Refused {reason = message; _} -> String.equal message "proof: goal refers to declarations outside its signature"
        | _ -> false in
      check "an invalid prefix of a cached tail is checked" (reject {goal with asl = bad :: tail});
      check "invalid lists never become cached" (reject {goal with asl = bad :: tail});
      invalid_with "a cache cannot be used for another signature" "proof: validation belongs to another signature"
        (fun () -> Proof_state.start ~validation:cache foreign_signature goal);
      let long = List.init 200 (fun i -> string_of_int i, Logic.truth) @ [bad] in
      check "interrupted validation does not certify an unchecked suffix"
        (match Work_budget.with_limit ~steps:30 ~poll:ignore
                 (fun () -> Proof_state.start ~validation:cache signature {goal with ambient = long}) with
         | exception Work_budget.Exhausted -> true | _ -> false);
      check "the foreign suffix is still rejected after interruption" (reject {goal with ambient = long});
      let safe = List.init 200 (fun i -> string_of_int i, Logic.truth) in
      let interrupted = Proof_state.validation signature in
      check "interruption during cache population propagates"
        (match Work_budget.with_limit ~steps:210 ~poll:ignore
                 (fun () -> Proof_state.start ~validation:interrupted signature {goal with asl = safe}) with
         | exception Work_budget.Exhausted -> true | _ -> false);
      check "partially populated caches do not admit an invalid prefix"
        (match Proof_state.start ~validation:interrupted signature {goal with asl = bad :: safe} with
         | exception Refusal.Refused {reason = message; _} -> String.equal message "proof: goal refers to declarations outside its signature"
         | _ -> false);
      let workers = List.init 4 (fun _ -> Domain.spawn (fun () ->
          for _ = 1 to 20 do ignore (Proof_state.start ~validation:cache signature {goal with asl = safe}) done)) in
      List.iter Domain.join workers;
      check "concurrent validation leaves the cache fail-closed" (reject {goal with asl = bad :: safe}));

  run "proof state reconstruction charges each refinement" (fun () ->
      let goal = Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term in
      let state = List.fold_left (fun state _ -> Proof_state.apply Tactics.all_tac state)
          (Proof_state.start signature goal) (List.init 5_000 Fun.id) in
      let _, justify = Proof_state.refinement state in
      check "an active budget limits deferred reconstruction"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> justify [Logic.truth]) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      let theorem = Proof_state.theorem (Proof_state.apply (Tactics.accept_tac Logic.truth) state) in
      check "the full chain reconstructs the original theorem"
        (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.truth_term));


  run "exported results reconstruct unreduced beta obligations" (fun () ->
      let x = Kernel.make_variable ("x", Kernel.alpha_type) in
      let y = Kernel.make_variable ("y", Kernel.alpha_type) in
      let redex = Kernel.make_application (Kernel.make_abstraction (y, y), x) in
      let statement = Syntax.make_equation (redex, x) in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic ~ctx:[x] statement in
      let pending, justify = Proof_refine.close ~control:(control ()) (Conversion.reflexive x) goal in
      check "the matching result closes the beta obligation" (pending = []);
      let theorem = Tactics.finalise goal (justify []) in
      check "reconstruction preserves the exact unreduced statement"
        (Kernel.alpha_equal (Kernel.conclusion theorem) statement);
      check "beta reconstruction adds no assumptions or grade"
        (Kernel.hypotheses theorem = [] && Kernel.grade theorem = World.intuitionistic);
      let p = Kernel.make_variable ("p", Kernel.prop_type) in
      let true_redex = Kernel.make_application (Kernel.make_abstraction (p, p), Syntax.truth_term) in
      rejects "normalization does not bypass matching the exported result"
        "the exported result cannot discharge this claim or its premises"
        (fun () -> Proof_refine.close ~control:(control ()) (Conversion.reflexive x)
          (Tactics.mk_goal ~bound:World.intuitionistic ~ctx:[x] true_redex)));

  run "unused parameters still carry empty-type dependencies" (fun () ->
      let outer = root () in
      let x = Kernel.make_variable ("x", Kernel.alpha_type) in
      let inner = Proof_context.fix outer x in
      let th = Conversion.weaken [x] Logic.truth in
      let theorem = export inner outer th in
      check "dependency becomes a quantifier" (Kernel.alpha_equal (Kernel.conclusion theorem)
        (Syntax.make_forall (x, Syntax.truth_term)));
      rejects "quantifier cannot be erased by refinement" "the exported result cannot discharge this claim or its premises"
        (fun () -> Proof_refine.close ~control:(control ()) theorem
          (Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term)));


  run "obtained witnesses are eliminated rather than generalised" (fun () ->
      let outer = root () in
      let x = Kernel.make_variable ("x", Kernel.prop_type) in
      let p = Syntax.make_equation (x, Syntax.truth_term) in
      let existence = Logic.exists (Syntax.make_exists (x, p)) Syntax.truth_term (Conversion.reflexive Syntax.truth_term) in
      let inner = Proof_context.obtain outer x "witness" existence in
      rejects "witness cannot escape" "choose: the witness escapes" (fun () -> export inner outer (one inner "witness"));
      let th = Logic.exists (Syntax.make_exists (x, p)) x (one inner "witness") in
      let th = export inner outer th in
      check "repackaged witness is closed" (Kernel.hypotheses th = [] && Kernel.context th = []));

  run "a fact admitted once is refused wherever it does not belong" (fun () ->
      let p = Kernel.make_variable ("p", Kernel.prop_type) in
      let goal = Tactics.mk_goal ~bound:World.classical ~ctx:[p] Syntax.truth_term in
      let extended, _ = Kernel.new_basic_definition signature
          (Syntax.make_equation (Kernel.make_variable ("Admission.c", Kernel.prop_type), Syntax.truth_term)) in
      let foreign = Conversion.reflexive (Kernel.make_constant extended ("Admission.c", [])) in
      let classical = Schemas.lem p in
      let assumed = Kernel.assume ~context:(Kernel.Context.of_terms [p]) p in
      let holding bound facts = {goal with bound; asl = List.map (fun th -> "h", th) facts} in
      let create signature goal = Proof_context.create signature goal in
      (* Each fact is first accepted where it belongs, twice over, so that
         the refusals meet a fact the caches hold. *)
      for _ = 1 to 2 do
        ignore (Proof_state.start extended (holding World.classical [foreign; classical]));
        ignore (create extended (holding World.classical [foreign; classical]));
        ignore (create extended (holding World.classical [assumed]))
      done;
      rejects "a goal under a signature without the fact's constant"
        "proof: goal refers to declarations outside its signature"
        (fun () -> Proof_state.start signature (holding World.classical [foreign]));
      rejects "a context under a signature without the fact's constant"
        "proof: theorem refers to declarations outside this signature"
        (fun () -> create signature (holding World.classical [foreign]));
      rejects "a context of a lower grade" "proof: the theorem exceeds the enclosing grade allowance"
        (fun () -> create extended (holding World.intuitionistic [classical]));
      rejects "a context without the fact's hypothesis" "proof: the theorem depends on an assumption outside this context"
        (fun () -> Proof_context.note (create extended (holding World.classical [])) "h" [assumed]);
      rejects "a context without the fact's variable" "proof: the theorem uses a variable outside this context"
        (fun () -> create extended {(holding World.classical [classical]) with ctx = []}));

  run "exports compose and reject unrelated destinations" (fun () ->
      let outer = root () in
      let p = Kernel.make_variable ("p", Kernel.prop_type) in
      let middle = Proof_context.fix outer p in
      let inner = Proof_context.assume middle "h" p in
      let th = one inner "h" in
      let direct = export inner outer th in
      let composed = export middle outer (export inner middle th) in
      check "same sequent and grade" (same_sequent direct composed);
      rejects "unrelated context rejected" "proof: export target is not an ancestor" (fun () -> export inner (root ()) th));

  run "context facts cannot enlarge their allowance" (fun () ->
      let outer = root () in
      let p = Kernel.make_variable ("p", Kernel.prop_type) in
      let inner = Proof_context.fix outer p in
      rejects "classical fact rejected immediately" "proof: the theorem exceeds the enclosing grade allowance"
        (fun () -> Proof_context.note inner "excluded" [Schemas.lem p]));
  run "named fact instantiation preserves shared type constraints" (fun () ->
      let x = Kernel.make_variable ("x", Kernel.alpha_type) in
      let rule = Logic.generalise x (Conversion.reflexive x) in
      let read text =
        let range = Source.whole (Source.make ~uri:"file:///Facts.grd" ~version:0 text) in
        match Fact_expression.parse range with Ok values -> values | Error d -> failwith (Diagnostic.to_string d) in
      let evaluate text = Proof_facts.evaluate ~control:(control ()) ~resolve:(fun _ -> Some [rule])
          ~term:(fun ?expected:_ r -> Theory.parse_term theory (Source.slice r))
          ~simplifier:(Theory.environment theory).simplifier (read text) in
      let th = List.hd (evaluate "reflexive[where x = (⊤)]") in
      check "polymorphic parameter instantiated by name"
        (Kernel.alpha_equal (Kernel.conclusion th) (Syntax.make_equation (Syntax.truth_term, Syntax.truth_term)) && Kernel.context th = []);
      rejects "nonexistent parameter rejected" "where: no universal parameter named y" (fun () -> evaluate "reflexive[where y = (⊤)]");
      rejects "duplicate parameter rejected" "where: a universal parameter is instantiated twice" (fun () -> evaluate "reflexive[where x = (⊤) and x = (⊥)]");
      rejects "invalid bundle selection rejected" "fact reflexive has 1 member; member 2 does not exist" (fun () -> evaluate "reflexive(2)");
      (* A type variable is instantiated by name with a type. *)
      let typed text = Proof_facts.evaluate ~syntax:(Theory.syntax theory) ~scope:(Theory.scope theory) ~control:(control ())
          ~resolve:(fun _ -> Some [rule]) ~term:(fun ?expected:_ r -> Theory.parse_term theory (Source.slice r))
          ~simplifier:(Theory.environment theory).simplifier (read text) in
      let x_prop = Kernel.make_variable ("x", Kernel.prop_type) in
      check "a type variable instantiated by name"
        (Kernel.alpha_equal (Kernel.conclusion (List.hd (typed "reflexive[where \u{03B1} = prop]")))
           (Syntax.make_forall (x_prop, Syntax.make_equation (x_prop, x_prop))));
      check "beside a term parameter"
        (Kernel.alpha_equal (Kernel.conclusion (List.hd (typed "reflexive[where \u{03B1} = prop and x = (\u{22A4})]")))
           (Syntax.make_equation (Syntax.truth_term, Syntax.truth_term)));
      rejects "a type variable the fact does not have rejected" "where: no type variable named \u{03B2}"
        (fun () -> typed "reflexive[where \u{03B2} = prop]"));
  run "a parameter renamed apart is still addressed by its written name" (fun () ->
      (* [rule] is [∀p name. p ⟶ name = name]; the proof has a variable
         [name] of its own, which the parameter must be named apart from
         once the fact is applied to something mentioning it. *)
      let p = Kernel.make_variable ("p", Kernel.prop_type) and parameter = Kernel.make_variable ("name", Kernel.prop_type) in
      let rule = Logic.generalise_list [p; parameter]
          (Logic.discharge p (Conversion.reflexive parameter)) in
      let local = Kernel.make_variable ("name", Kernel.prop_type) in
      let local_fact = Conversion.reflexive local in
      let read text =
        let range = Source.whole (Source.make ~uri:"file:///Facts.grd" ~version:0 text) in
        match Fact_expression.parse range with Ok values -> values | Error d -> failwith (Diagnostic.to_string d) in
      let term ?expected:_ range = match Source.slice range with
        | "name" -> local
        | text -> Theory.parse_term theory text in
      let evaluate text = Proof_facts.evaluate ~control:(control ()) ~fixed:[local]
          ~resolve:(fun reference -> Some [if Ident.to_string reference.Fact_expression.name = "local" then local_fact else rule])
          ~term ~simplifier:(Theory.environment theory).simplifier (read text) in
      let truth_equation = Syntax.make_equation (Syntax.truth_term, Syntax.truth_term) in
      let expected = Syntax.make_implication (local, truth_equation) in
      let conclusion text = Kernel.conclusion (List.hd (evaluate text)) in
      check "after applying a fact that mentions the proof's variable"
        (Kernel.alpha_equal (conclusion "rule[OF local, where name = (\u{22A4})]") truth_equation);
      check "after instantiating by a term that mentions it"
        (Kernel.alpha_equal (conclusion "rule[where p = name, where name = (\u{22A4})]") expected);
      check "after instantiating by position"
        (Kernel.alpha_equal (conclusion "rule[of name, where name = (\u{22A4})]") expected);
      rejects "a parameter already instantiated is not found" "where: no universal parameter named name"
        (fun () -> evaluate "rule[where name = (\u{22A4}), where name = (\u{22A5})]"));
  run "a parameter keeps its written name through every transformation" (fun () ->
      (* The proof has a variable [name] which no supplied fact mentions, and
         the facts quantify a parameter of the same name: whatever route a
         fact takes through the transformations, the parameter stays
         addressable by the name it was written with. *)
      let prop = Kernel.prop_type in
      let variable name = Kernel.make_variable (name, prop) in
      let p = variable "p" and q = variable "q" and r = variable "r" and parameter = variable "name" and item = variable "item" in
      let local = parameter in
      let rule = Logic.generalise_list [p; parameter] (Logic.discharge p (Conversion.reflexive parameter)) in
      let two = Logic.generalise_list [p; q; parameter]
          (Logic.discharge p (Logic.discharge q (Conversion.reflexive parameter))) in
      let general = Logic.generalise parameter (Conversion.reflexive parameter) in
      (* [p ⊢ ∀q name. q ⟶ name ⟶ name ∧ p], which the simplifier does not
         collapse to a tautology. *)
      let pair = Logic.generalise_list [q; parameter]
          (Logic.discharge q (Logic.discharge parameter (Logic.conj (Conversion.assumption parameter) (Conversion.assumption p)))) in
      let universal = Logic.generalise item (Conversion.reflexive item) in
      (* [∀r name. r = name ⟶ r = name], met by a universal fact. *)
      let equation = Syntax.make_equation (r, parameter) in
      let through = Logic.generalise_list [r; parameter] (Logic.discharge equation (Conversion.assumption equation)) in
      (* [∀r name. ⊤ = r ⟶ name = name], whose premise a universal fact
         meets only by unification, the fact's own variable being settled by
         the rule's. *)
      let guarded = Logic.generalise_list [r; parameter]
          (Logic.discharge (Syntax.make_equation (Syntax.truth_term, r)) (Conversion.reflexive parameter)) in
      (* [∀p (name : prop) (name : α). p ⟶ name = name ∧ name = name], whose two
         parameters are written with one name. *)
      let other = Kernel.make_variable ("name", Kernel.alpha_type) in
      let shadowed = Logic.generalise_list [p; parameter; other]
          (Logic.discharge p (Logic.conj (Conversion.reflexive parameter) (Conversion.reflexive other))) in
      (* [∀q r. q ⟶ r = r]: a fact with a premise of its own, which meets
         [through]'s premise by its conclusion and leaves its premise first. *)
      let premised = Logic.generalise_list [q; r] (Logic.discharge q (Conversion.reflexive r)) in
      let facts = ["premised", premised; "shadowed", shadowed; "guarded", guarded; "rule", rule; "two", two; "general", general; "pair", pair; "universal", universal; "through", through;
                   "unrelated", Conversion.reflexive Syntax.truth_term; "truth", Logic.truth] in
      let read text =
        let range = Source.whole (Source.make ~uri:"file:///Facts.grd" ~version:0 text) in
        match Fact_expression.parse range with Ok values -> values | Error d -> failwith (Diagnostic.to_string d) in
      let term ?expected:_ range = match Source.slice range with
        | "name" -> local
        | text -> Theory.parse_term theory text in
      (* No name used while a fact is transformed is left in what comes out. *)
      let internal variable = String.contains (fst (Syntax.destruct_variable variable)) '\000' in
      let evaluate text =
        let results = Proof_facts.evaluate ~control:(control ()) ~fixed:[local]
            ~resolve:(fun reference -> List.assoc_opt (Ident.to_string reference.Fact_expression.name) facts |> Option.map (fun th -> [th]))
            ~term ~simplifier:(Theory.environment theory).simplifier (read text) in
        List.iter (fun th ->
            let bound = fst (Syntax.strip_forall (Kernel.conclusion th)) in
            check ("no internal name is left in " ^ text)
              (not (List.exists internal (bound @ Kernel.free_variables (Kernel.conclusion th) @ Kernel.context th
                                          @ Kernel.free_variables_of_list (Kernel.hypotheses th))))) results;
        results in
      let truth_equation = Syntax.make_equation (Syntax.truth_term, Syntax.truth_term) in
      let conclusion text = Kernel.conclusion (List.hd (evaluate text)) in
      let yields name text expected = match conclusion text with
        | actual -> check name (Kernel.alpha_equal actual expected)
        | exception Proof_facts.Rejected diagnostic -> check (name ^ ": " ^ diagnostic.message) false in
      yields "after applying a fact the proof's variable is not in" "rule[OF unrelated, where name = (\u{22A4})]" truth_equation;
      yields "after a fact that is opened against the proof's variables" "guarded[OF universal, where name = (\u{22A4})]" truth_equation;
      yields "after applying a fact twice" "two[OF unrelated, OF unrelated, where name = (\u{22A4})]" truth_equation;
      yields "after applying a fact in two brackets" "two[OF unrelated][OF unrelated, where name = (\u{22A4})]" truth_equation;
      yields "after instantiating by position, then applying" "two[of (\u{22A4}), OF truth, OF unrelated, where name = (\u{22A4})]" truth_equation;
      yields "after instantiating by name, then applying" "two[where p = (\u{22A4}), OF truth, OF unrelated, where name = (\u{22A4})]" truth_equation;
      yields "after applying, then instantiating by position" "rule[OF unrelated, of (\u{22A4})]" truth_equation;
      let works name text = match evaluate text with
        | _ -> check name true
        | exception Proof_facts.Rejected diagnostic -> check (name ^ ": " ^ diagnostic.message) false in
      works "after simplifying" "pair[OF unrelated, simplified, where name = (\u{22A4})]";
      works "after simplifying first" "pair[simplified, OF unrelated, where name = (\u{22A4})]";
      works "after simplifying twice" "pair[simplified, simplified, where q = (\u{22A4}), where name = (\u{22A4})]";
      yields "after symmetry" "general[symmetric, where name = (\u{22A4})]" truth_equation;
      yields "through a premise met by a universal fact" "through[OF universal, where item = (\u{22A4})]" truth_equation;
      yields "through a premise met by a fact with a premise of its own" "through[OF premised]" (Kernel.conclusion premised);
      yields "whose premise is then supplied in turn" "through[OF premised, OF truth, of (\u{22A4})]" truth_equation;
      rejects "shadowed parameters are ambiguous" "where: more than one universal parameter is named name"
        (fun () -> evaluate "shadowed[where name = (\u{22A4})]");
      rejects "and remain so after a fact is applied" "where: more than one universal parameter is named name"
        (fun () -> evaluate "shadowed[OF unrelated, where name = (\u{22A4})]");
      check "both parameters are kept" (List.length (fst (Syntax.strip_forall (Kernel.conclusion (List.hd (evaluate "shadowed[OF unrelated]"))))) = 2);
      rejects "a parameter the premise determined is not found" "where: no universal parameter named name"
        (fun () -> evaluate "through[OF universal, where name = (\u{22A4})]"));
  run "a parameter an OF leaves in the context is settled to the proof's variable or keeps its written name" (fun () ->
      (* [vacuous] is [∀witness. ⊤ = ⊤], whose parameter its conclusion never
         mentions. Supplying it for the premise of [needs] opens the
         parameter as a variable that nothing quantifies again, so that it
         stays in the result's context. *)
      let prop = Kernel.prop_type in
      let truth_equation = Syntax.make_equation (Syntax.truth_term, Syntax.truth_term) in
      let witness = Kernel.make_variable ("witness", prop) and spare = Kernel.make_variable ("spare", prop) in
      let vacuous = Logic.generalise witness (Kernel.reflexivity ~context:(Kernel.Context.of_terms [witness]) Syntax.truth_term) in
      let needs = Logic.generalise spare (Logic.discharge truth_equation (Conversion.assumption truth_equation)) in
      let read text =
        let range = Source.whole (Source.make ~uri:"file:///Facts.grd" ~version:0 text) in
        match Fact_expression.parse range with Ok values -> values | Error d -> failwith (Diagnostic.to_string d) in
      let evaluate fixed =
        Proof_facts.evaluate ~control:(control ()) ~fixed
          ~resolve:(fun reference -> List.assoc_opt (Ident.to_string reference.Fact_expression.name) ["vacuous", vacuous; "needs", needs]
                                     |> Option.map (fun th -> [th]))
          ~term:(fun ?expected:_ r -> Theory.parse_term theory (Source.slice r))
          ~simplifier:(Theory.environment theory).simplifier (read "needs[OF vacuous]") in
      let names th = List.map (fun v -> fst (Syntax.destruct_variable v)) (Kernel.context th) in
      let proof_variable = Kernel.make_variable ("proof_variable", prop) in
      (match evaluate [proof_variable] with
       | [th] -> check_eq "it becomes the proof's variable of its type" ~show:(String.concat ",") ["proof_variable"] (names th)
       | _ -> check "one result" false);
      (match evaluate [] with
       | [th] -> check_eq "with none to take, it keeps the name it was written with" ~show:(String.concat ",") ["witness"] (names th)
       | _ -> check "one result" false);
      (match evaluate [proof_variable; Kernel.make_variable ("witness", prop)] with
       | [th] -> check_eq "the one written with its name is preferred" ~show:(String.concat ",") ["witness"] (names th)
       | _ -> check "one result" false));
  run "fact elaboration retries only ordinary term refusals" (fun () ->
      let references =
        let range = Source.whole (Source.make ~uri:"file:///Facts.grd" ~version:0 "r[of x]") in
        match Fact_expression.parse range with Ok refs -> refs | Error d -> failwith (Diagnostic.to_string d) in
      let parameter = Kernel.make_variable ("x", Kernel.prop_type) in
      let rule = Logic.generalise parameter (Conversion.reflexive parameter) in
      let evaluate ?elaboration_failure term =
        Proof_facts.evaluate ?elaboration_failure ~control:(control ()) ~resolve:(fun _ -> Some [rule])
          ~term ~simplifier:(Theory.environment theory).simplifier references in
      let calls = ref 0 in
      let retry ?expected _ =
        incr calls;
        match expected with Some _ -> Refusal.refuse "expected type refused" | None -> Syntax.truth_term in
      let result = evaluate retry in
      check "an ordinary typed refusal is retried without an expected type"
        (!calls = 2 && List.length result = 1);
      let faults = [Work_budget.Exhausted; Control_exception.Cancelled;
                    Control_exception.limit "limit"; Stack_overflow; Out_of_memory; Sys.Break;
                    Internal_error.Violated "fault"] in
      List.iter (fun fault ->
          calls := 0;
          let raise_fault ?expected:_ _ = incr calls; raise fault in
          let propagated = match evaluate ~elaboration_failure:(fun _ -> true) raise_fault with
            | _ -> false | exception actual -> actual = fault in
          check ("control or invariant fault propagates: " ^ Printexc.to_string fault)
            (propagated && !calls = 1)) faults;
      calls := 0;
      let unexpected ?expected:_ _ = incr calls; invalid_arg "unexpected" in
      check "an unexpected exception is not a default elaboration refusal"
        (match evaluate unexpected with
         | _ -> false | exception Invalid_argument message -> message = "unexpected" && !calls = 1 | exception _ -> false);
      let x = Kernel.make_variable ("x", Kernel.alpha_type)
      and y = Kernel.make_variable ("y", Kernel.alpha_type) in
      let generic = Logic.generalise_list [x; y] (Conversion.reflexive x) in
      let range = Source.whole (Source.make ~uri:"file:///Facts.grd" ~version:0 "r[of x y]") in
      let references = match Fact_expression.parse range with Ok refs -> refs | Error d -> failwith (Diagnostic.to_string d) in
      calls := 0;
      let raise_fault ?expected:_ _ = incr calls; raise Work_budget.Exhausted in
      check "an unresolved parameter cannot swallow exhaustion while trying other terms"
        (match Proof_facts.evaluate ~elaboration_failure:(fun _ -> true) ~control:(control ())
                 ~resolve:(fun _ -> Some [generic]) ~term:raise_fault
                 ~simplifier:(Theory.environment theory).simplifier references with
         | _ -> false | exception Work_budget.Exhausted -> !calls = 1));
  run "goal imports preserve bundles and lexical scopes restore shadowed names" (fun () ->
      let first = Logic.truth and second = Conversion.reflexive Syntax.truth_term in
      let goal = { (Tactics.mk_goal ~bound:World.choice Syntax.truth_term) with asl = ["bundle", first; "bundle", second] } in
      let outer = Proof_context.create signature goal in
      check "both imported theorems remain available"
        (same_theorems (Option.get (Proof_context.find outer "bundle")) [first; second]);
      let inner = Proof_context.note (Proof_context.enter outer) "bundle" [second] in
      check "inner label shadows the outer bundle" (Option.equal same_theorems (Proof_context.find inner "bundle") (Some [second]));
      let contextual = Proof_context.goal inner Syntax.truth_term in
      check "methods see only the inner bundle under its name"
        (same_theorems (List.filter_map (fun (name, th) -> if name = "bundle" then Some th else None) contextual.asl) [second]);
      check "shadowed proofs remain available anonymously"
        (same_theorems (List.filter_map (fun (name, th) -> if name = "" then Some th else None) contextual.asl) [first; second]);
      rejects "same-scope duplicate rejected" "local fact bundle already exists" (fun () -> Proof_context.note inner "bundle" [first]);
      check "outer bundle remains intact" (Option.equal same_theorems (Proof_context.find outer "bundle") (Some [first; second]));
      let inner = Proof_context.set_current inner [second] in
      check "current facts preserve the export ancestry" (Kernel.hypotheses (export inner outer second) = []));
  run "fact instantiation never retypes an earlier supplied argument" (fun () ->
      let x = Kernel.make_variable ("x", Kernel.alpha_type) and y = Kernel.make_variable ("y", Kernel.alpha_type) in
      let rule = Logic.generalise_list [x; y] (Conversion.reflexive x) in
      let evaluate text =
        let range = Source.whole (Source.make ~uri:"file:///Facts.grd" ~version:0 text) in
        let references = match Fact_expression.parse range with Ok refs -> refs | Error d -> failwith (Diagnostic.to_string d) in
        Proof_facts.evaluate ~fixed:[x] ~control:(control ()) ~resolve:(fun _ -> Some [rule])
          ~term:(fun ?expected r -> Parser.parse_term (Theory.syntax theory) ~fixed:[x] ?expected (Source.slice r))
          ~simplifier:(Theory.environment theory).simplifier references in
      rejects "positional type sharing is enforced" "of: the 2nd term would instantiate the rigid type α of parameter y; this proof's variables or the fact's assumptions depend on α" (fun () -> evaluate "r[of (x) (⊤)]");
      rejects "named type sharing is enforced" "where: the term for y would instantiate the rigid type α of parameter y; this proof's variables or the fact's assumptions depend on α" (fun () -> evaluate "r[where x = (x) and y = (⊤)]");
      let theorem = List.hd (evaluate "r[where x = (⊤) and y = (⊤)]") in
      check "consistent simultaneous instantiation works" (Kernel.term_equal (Kernel.conclusion theorem) (Syntax.make_equation (Syntax.truth_term, Syntax.truth_term))));
  run "an instantiated fact's own type stays apart from the proof's" (fun () ->
      (* With the proof's [z : α] fixed, [r[of ⊤]] speaks of a type of its
         own, which no term instantiated: taking the name [α] back would
         make it the proof's rigid [α], and the fact could no longer be
         used at another type, as Analysis.Transcendence.Moment.Kernels
         uses a fact instantiated [where B = B] at [complex α]. [s[of z]]
         instantiates [s]'s [β] by [α], so its own [α] is another type. *)
      let beta = Kernel.make_type_variable "β" in
      let p = Kernel.make_variable ("p", Kernel.prop_type) and x = Kernel.make_variable ("x", Kernel.alpha_type)
      and y = Kernel.make_variable ("y", beta) and z = Kernel.make_variable ("z", Kernel.alpha_type) in
      let both left right = Logic.generalise_list [left; right] (Logic.conj (Conversion.reflexive left) (Conversion.reflexive right)) in
      let evaluate rule text =
        let range = Source.whole (Source.make ~uri:"file:///Facts.grd" ~version:0 text) in
        let references = match Fact_expression.parse range with Ok refs -> refs | Error d -> failwith (Diagnostic.to_string d) in
        List.hd (Proof_facts.evaluate ~fixed:[z] ~control:(control ()) ~resolve:(fun _ -> Some [rule])
                   ~term:(fun ?expected r -> Parser.parse_term (Theory.syntax theory) ~fixed:[z] ?expected (Source.slice r))
                   ~simplifier:(Theory.environment theory).simplifier references) in
      let types theorem = Kernel.term_type_variables (Kernel.conclusion theorem) in
      check "a type no term instantiates is not the proof's"
        (match types (evaluate (both p x) "r[of (⊤)]") with
         | [ty] -> not (Kernel.type_equal ty Kernel.alpha_type)
         | _ -> false);
      check "a type named like a term's is kept apart"
        (List.length (List.sort_uniq Kernel.type_compare (types (evaluate (both y x) "s[of z]"))) = 2));
  run "contexts reject theorems and terms they cannot account for" (fun () ->
      let outer = root () in
      let p = Kernel.make_variable ("p", Kernel.prop_type) and x = Kernel.make_variable ("x", Kernel.alpha_type) in
      rejects "an empty binding" "a fact binding must contain at least one theorem" (fun () -> Proof_context.note outer "none" []);
      rejects "an unaccounted assumption" "proof: the theorem depends on an assumption outside this context"
        (fun () -> Proof_context.note (Proof_context.fix outer p) "h" [Kernel.assume ~context:(Kernel.Context.of_terms [p]) p]);
      rejects "an unfixed variable in a theorem" "proof: the theorem uses a variable outside this context"
        (fun () -> Proof_context.note outer "r" [Conversion.reflexive x]);
      rejects "an unfixed variable in a term" "proof: term uses a variable outside this context"
        (fun () -> Proof_context.assume outer "h" (Syntax.make_equation (x, x)));
      let opaque, _ = Theory.run theory (fun environment ->
          Environment.declare environment (fun signature ->
              let signature, _ = Kernel.new_basic_definition signature
                  (Syntax.make_equation (Kernel.make_variable ("Opaque.c", Kernel.prop_type), Syntax.truth_term)) in
              signature, Logic.truth)) in
      let c = Kernel.make_constant (Theory.signature opaque) ("Opaque.c", []) in
      rejects "a theorem from another signature" "proof: theorem refers to declarations outside this signature"
        (fun () -> Proof_context.note outer "r" [Conversion.reflexive c]);
      rejects "a term from another signature" "proof: term refers to declarations outside this signature"
        (fun () -> Proof_context.assume outer "h" c);
      let existence = Logic.exists (Syntax.make_exists (p, p)) Syntax.truth_term Logic.truth in
      rejects "an obtain without witnesses" "obtain requires at least one witness"
        (fun () -> Proof_context.obtain_many outer [] "w" existence);
      rejects "a witness of the wrong type" "obtained witness has the wrong type"
        (fun () -> Proof_context.obtain outer x "w" existence));
  run "wide scoped presumptions are located iteratively" (fun () ->
      let goal = Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term in
      let initial = Proof_state.start signature goal |> Proof_state.name_goals [Proof_case.ordinary "case"] in
      let count = 20_000 in
      let many _ = List.init count (fun _ -> goal), (fun _ -> Logic.truth) in
      let state = Proof_state.apply many initial in
      let defer _ = [goal; goal], (fun _ -> Logic.truth) in
      check "locating the deferred goal observes the work budget"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> Proof_state.defer defer state) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      check "the original state is preserved after exhaustion"
        (List.length (Proof_state.goals state) = count);
      let delayed = Proof_state.defer defer state in
      check "the presumption follows the scoped obligations"
        (Proof_state.deferred delayed = [count]));

  run "wide case naming is stack-safe and budgeted" (fun () ->
      let goal = Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term in
      let count = 20_000 in
      let many _ = List.init count (fun _ -> goal), (fun _ -> Logic.truth) in
      let state = Proof_state.apply many (Proof_state.start signature goal) in
      let labels = List.init count (fun i -> Proof_case.ordinary ("branch" ^ string_of_int i)) in
      check "large assignments observe the active budget"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> Proof_state.name_goals labels state) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      check "the original state is unchanged after exhaustion"
        (List.for_all Option.is_none (Proof_state.cases state));
      let named = Proof_state.name_goals labels state in
      let original = Proof_state.cases named in
      check "all labels are retained in order"
        (original = List.map (fun case -> Some case.Proof_case.name) labels);
      let last = "branch" ^ string_of_int (count - 1) in
      check "focusing a late case observes the active budget"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> Proof_state.focus last named) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      check "looking up a late case observes the active budget"
        (match Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> Proof_state.case last named) with
         | exception Work_budget.Exhausted -> true
         | _ -> false);
      let focused = Proof_state.focus last named in
      check "the chosen case is first and the others retain their order"
        (Proof_state.cases focused = Some last :: List.filteri (fun i _ -> i <> count - 1) original));

  run "refinements rearrange the theorems of the obligations they rearrange" (fun () ->
      (* A ∧ (B ∧ C) with three different closed conclusions: a theorem
         handed back to the wrong obligation would rebuild another
         conjunction, which finishing refuses. *)
      let tA = Logic.truth in
      let tB = Logic.conj tA tA in
      let tC = Logic.conj tB tA in
      let goal_of th = Tactics.mk_goal ~bound:World.intuitionistic (Kernel.conclusion th) in
      let goal = goal_of (Logic.conj tA (Logic.conj tB tC)) in
      let split goal = match Tactics.conj_tac goal with
        | refinement -> refinement
        | exception Refusal.Refused _ -> Tactics.all_tac goal in
      let state = Proof_state.start signature goal |> Proof_state.apply Tactics.conj_tac |> Proof_state.apply_all split
                  |> Proof_state.name_goals (List.map Proof_case.ordinary ["a"; "b"; "c"]) in
      let conclusions state = List.map (fun goal -> goal.Tactics.w) (Proof_state.goals state) in
      let focused = Proof_state.focus "c" state in
      check "focusing the last case brings it first"
        (List.equal Kernel.alpha_equal (conclusions focused) (List.map Kernel.conclusion [tC; tA; tB]));
      let presume goal = [goal; goal_of tB],
                         (function [main; _] -> main | _ -> Internal_error.violated "a presumption's two theorems") in
      let deferred = focused |> Proof_state.apply (Tactics.accept_tac tC) |> Proof_state.defer presume in
      check "the presumption follows the obligation of its own case"
        (List.equal Kernel.alpha_equal (conclusions deferred) (List.map Kernel.conclusion [tA; tB; tB])
         && Proof_state.deferred deferred = [1]);
      let finished = List.fold_left (fun state th -> Proof_state.apply (Tactics.accept_tac th) state) deferred [tA; tB; tB] in
      check "the proof finishes with the original conjunction"
        (match Proof_state.finish finished with
         | Ok theorem -> Kernel.alpha_equal (Kernel.conclusion theorem) goal.Tactics.w
         | Error _ -> false));
  run "proof states reject malformed case metadata and exhausted refinements" (fun () ->
      let goal = Tactics.mk_goal ~bound:World.intuitionistic (Syntax.make_conjunction (Syntax.truth_term, Syntax.truth_term)) in
      let state = Proof_state.apply Tactics.conj_tac (Proof_state.start signature goal) in
      let named = List.map Proof_case.ordinary in
      rejects "more names than branches" "case metadata has more branches than the rule"
        (fun () -> Proof_state.name_goals (named ["a"; "b"; "c"]) state);
      let three = Proof_state.apply (fun goal -> [goal; goal; goal], (fun _ -> Logic.truth))
          (Proof_state.start signature (Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term)) in
      rejects "a name repeated apart from its group" "the rule's case names must name adjacent branches when they repeat"
        (fun () -> Proof_state.name_goals (named ["a"; "b"; "a"]) three);
      let grouped = Proof_state.name_goals (named ["a"; "a"; "b"]) three in
      check "a name repeated over adjacent branches names them as one group"
        (Proof_state.cases grouped = [Some "a"; Some "a"; Some "b"]);
      let rest = Proof_state.apply (Tactics.accept_tac Logic.truth) (Proof_state.focus "a" grouped) in
      check "selecting the group's name again finds its next unfinished member"
        (Proof_state.cases (Proof_state.focus "a" rest) = [Some "a"; Some "b"]);
      rejects "an absent case" "no pending case named c" (fun () -> Proof_state.focus "c" state);
      rejects "metadata for an absent case" "no pending case named c" (fun () -> Proof_state.case "c" state);
      let finished = Proof_state.apply (Tactics.accept_tac Logic.truth) (Proof_state.apply (Tactics.accept_tac Logic.truth) state) in
      rejects "a tactic with nothing to refine" "proof: no remaining goals"
        (fun () -> Proof_state.apply Tactics.all_tac finished);
      rejects "a presumption with nothing to refine" "proof: no remaining goal for a presumption"
        (fun () -> Proof_state.defer Tactics.all_tac finished);
      check "a presumption that is not one is its caller's defect"
        (match Proof_state.defer Tactics.all_tac state with
         | _ -> false
         | exception Internal_error.Violated fault ->
             fault = "a presumption's tactic produced other than a main and a deferred obligation"));
  run "proof states validate and distinguish ambient facts and theorem dependencies" (fun () ->
      let foreign_theory, _ = Theory.run theory (fun environment ->
          Environment.declare environment (fun signature ->
              let signature, _ = Kernel.new_basic_definition signature
                  (Syntax.make_equation (Kernel.make_variable ("Foreign.c", Kernel.prop_type), Syntax.truth_term)) in
              signature, Logic.truth)) in
      let foreign = Kernel.make_constant (Theory.signature foreign_theory) ("Foreign.c", []) in
      let foreign_fact = Conversion.reflexive foreign in
      let x = Kernel.make_variable ("x", Kernel.alpha_type) in
      let goal = Tactics.mk_goal ~bound:World.choice ~ctx:[x] Syntax.truth_term in
      let bad = {goal with ambient = ["foreign", foreign_fact]} in
      rejects "an initial ambient fact must lie in the signature"
        "proof: goal refers to declarations outside its signature"
        (fun () -> Proof_state.start signature bad);
      let state = Proof_state.start signature goal in
      rejects "a tactic cannot introduce a foreign ambient fact"
        "proof: goal refers to declarations outside its signature"
        (fun () -> Proof_state.apply (fun _ -> [bad], Tactics.one_just) state);
      rejects "an all-goal tactic cannot introduce a foreign ambient fact"
        "proof: goal refers to declarations outside its signature"
        (fun () -> Proof_state.apply_all (fun _ -> [bad], Tactics.one_just) state);
      rejects "a deferred obligation cannot introduce a foreign ambient fact"
        "proof: goal refers to declarations outside its signature"
        (fun () -> Proof_state.defer (fun _ -> [goal; bad], Tactics.one_just) state);
      let ambiguous first second =
        Proof_state.refine_unique (fun _ -> [[first], Tactics.one_just; [second], Tactics.one_just]) state in
      let differs name first second =
        rejects name "show matches more than one obligation; prove the combined claim or select a case explicitly"
          (fun () -> ambiguous first second) in
      differs "an ambient fact distinguishes otherwise identical obligations" goal
        {goal with ambient = ["held", Logic.truth]};
      let constructive = {goal with asl = ["fact", Logic.truth]} in
      differs "a fact's grade distinguishes obligations" constructive
        {goal with asl = ["fact", Kernel.lift (World.classical) Logic.truth]};
      differs "a fact's variable context distinguishes obligations" constructive
        {goal with asl = ["fact", Conversion.weaken [x] Logic.truth]};
      let renamed = {goal with asl = ["renamed", Logic.truth]} in
      differs "a fact's label distinguishes obligations" constructive renamed;
      differs "an ambient fact's label distinguishes obligations"
        {goal with ambient = ["first", Logic.truth]} {goal with ambient = ["second", Logic.truth]});
  run "fact expressions and local statements reject malformed syntax" (fun () ->
      let range text = Source.whole (Source.make ~uri:"file:///Syntax.grd" ~version:0 text) in
      let fact_syntax text expected =
        match Fact_expression.parse (range text) with
        | Error diagnostic -> check_eq text ~show:Fun.id ("proof.fact_syntax: " ^ expected) ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
        | Ok _ -> check (text ^ " (accepted)") false in
      List.iter (fun (text, expected) -> fact_syntax text expected)
        ["(t)", "expected a fact name, found “(”"; "t[of (⊤]", "unclosed “(”: expected “)”, found the end of the input";
         "t[where x = ]", "expected an instantiation term, found “]”"; "t[OF]", "OF requires a premise";
         "t[case_names]", "case_names requires at least one name"; "t[of]", "of requires an instantiation term";
         "t[unknown]", "unknown fact transformation unknown"; "", "expected at least one fact";
         String.concat "" (List.init 130 (fun _ -> "t[OF ")), "fact expressions exceed 128 nested transformations"];
      (* An [of] term spelt without whitespace is one term, however many
         tokens notation makes of it: [⌜φ⌝] was three terms, and [⌜] alone
         no term at all. *)
      List.iter (fun (text, expected) ->
          match Fact_expression.parse (range text) with
          | Ok [ { transformations = [ Of terms ]; _ } ] ->
              check_eq text ~show:(String.concat " | ") expected (List.map Source.slice terms)
          | Ok _ -> check (text ^ " (parsed otherwise)") false
          | Error diagnostic -> check_eq text ~show:Fun.id "accepted" ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message))
        ["t[of (f h) ⌜φ⌝]", ["(f h)"; "⌜φ⌝"]; "t[of _ ⌜φ⌝ ]", ["_"; "⌜φ⌝"]; "t[of x -1 y]", ["x"; "-1"; "y"];
         "t[of ⌜φ⌝]", ["⌜φ⌝"]];
      let statement text expected =
        match Proof_statement.parse (range text) with
        | Error diagnostic -> check_eq text ~show:Fun.id ("proof.statement: " ^ expected) ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
        | Ok _ -> check (text ^ " (accepted)") false in
      List.iter (fun (text, expected) -> statement text expected)
        ["(⊤", "unclosed “(”: expected “)”, found the end of the input"; "⊤ for", "expected a simple local name, found the end of the input";
         "⊤ and", "expected a proposition or parameter type, found the end of the input"; "⊤ for case", "“case” is a reserved word and cannot be a local name"]);
  run "continuation names must fit the rule's alternatives" (fun () ->
      rejects "a theorem that is no continuation" "case names do not match the continuation rule's alternatives"
        (fun () -> Fact_value.name_continuation ["a"] (Fact_value.make Logic.truth)));
  finish ()
