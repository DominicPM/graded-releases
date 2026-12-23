(* Intuitionistic proof search. *)

open Graded
open Kernel
open Tactics
open Check

let prop s = Parser.parse_prop Logical_syntax.initial s

(* Search for a constructive proof, under a bound that refuses anything else. *)
let ip ?(ths = []) s = prove ~bound:World.intuitionistic (prop s) (Iprover.iprover ths)

(* [⊢ ∀x:α. (λy. y) x = x]: a closed polymorphic rule nothing else in a
   search can stand in for, since unification does not beta-reduce. *)
let identity_rule =
  let alpha = make_type_variable "α" in
  let x = make_variable ("x", alpha) and y = make_variable ("y", alpha) in
  Logic.generalise x (Conversion.beta_conversion (make_application (make_abstraction (y, y), x)))

(* A goal that needs the rule at two types. *)
let at_two_types = "(λy:α. y) (a:α) = a ∧ (λz:β. z) (b:β) = b"

module Fixture = Fixture.Make (struct let theories = [] end)

(* The theory [body] declares, checked within a budget of 5,000 search
   steps. *)
let within_budget name body =
  let control = Search_control.start { Search_control.default with max_steps = 5_000 } in
  check_ok name (check_document ~control Fixture.theory ("theory Example where\n" ^ body))

let () =
  run "direct search observes cancellation during reconstruction" (fun () ->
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
      let outcome = match prove ~bound:World.intuitionistic ~ctx:[witness] goal
          (Iprover.iprover ~control ~inhabitant []) with
        | exception Search_control.Cancelled -> true
        | _ -> false in
      check (Printf.sprintf "kernel work is interrupted before the callback completes (cancelled=%b completed=%b)" outcome !completed)
        (outcome && not !completed));
  run "assumption split scans poll without constructing unused remainders" (fun () ->
      let polls = ref 0 in
      let exception Stop in
      let step () = incr polls; if !polls = 7 then raise Stop in
      check "cancellation stops a scan of inapplicable assumptions"
        (match Search.first_split ~step (fun _ _ -> None) (List.init 100 Fun.id) with
         | exception Stop -> !polls = 7
         | _ -> false);
      let result = Search.first_split ~step:(fun () -> incr polls)
          (fun value rest -> if value = 3 then Some (rest ()) else None) [0; 1; 2; 3; 4] in
      check "the chosen remainder retains its order" (result = Some [0; 1; 2; 4]);
      let copying = ref false and copied = ref 0 in
      let step () = if !copying then (incr copied; if !copied = 10 then raise Stop) in
      check "cancellation interrupts the chosen remainder's copy"
        (match Search.first_split ~step (fun value rest ->
                   if value = 199 then (copying := true; Some (rest ())) else None)
                 (List.init 200 Fun.id) with
         | exception Stop -> true
         | _ -> false));
  run "atomic assumption scans avoid quadratic split allocation" (fun () ->
      let alpha = make_type_variable "alpha" in
      let p = make_variable ("P", Syntax.make_function_type (alpha, prop_type)) in
      let a = make_variable ("a", alpha) and x = make_variable ("x", alpha) in
      let fact = Conversion.assumption (make_application (p, a)) in
      let target = Syntax.make_exists (x, make_application (p, x)) in
      let measure n =
        let goal = {(Tactics.mk_goal ~bound:World.intuitionistic ~ctx:[p; a] target) with
                    asl = List.init n (fun _ -> "p", fact)} in
        Gc.full_major ();
        let before = Gc.allocated_bytes () in
        let goals, justify = Iprover.iprover ~depth:1 [] goal in
        let allocated = Gc.allocated_bytes () -. before in
        check "the atomic assumption closes the existential goal" (goals = []);
        check "the reconstructed theorem has the goal conclusion"
          (Kernel.alpha_equal (conclusion (justify [])) target);
        allocated in
      let small = measure 500 and large = measure 1_000 in
      check (Printf.sprintf "doubling assumptions allocates near-linearly (%.0f versus %.0f bytes)" large small)
        (large < 3.2 *. small));
  run "search only treats its own variables as flexible or parameters" (fun () ->
      let rigid_type = make_type_variable "?T" and other_type = make_type_variable "other" in
      let x = make_variable ("?0", rigid_type) and y = make_variable ("y", rigid_type) in
      let ordinary_parameter = make_variable ("@0", rigid_type) in
      let env = Search.new_env [x; y; ordinary_parameter] in
      check "an input variable with a meta prefix is rigid" (Option.is_none (Search.unify env x y));
      check "an input variable with a parameter prefix is not an eigenparameter"
        (not (Search.is_param env ordinary_parameter));
      let a = make_variable ("a", rigid_type) and b = make_variable ("a", other_type) in
      check "an input type variable with a meta prefix is rigid" (Option.is_none (Search.unify env a b));
      let env, meta = Search.new_meta env [] rigid_type in
      check "the newly generated metavariable is flexible" (Search.is_meta env meta);
      check "the original prefixed parameter is allowed as a rigid witness"
        (Option.is_some (Search.unify env meta ordinary_parameter));
      let env, parameter = Search.new_param env rigid_type in
      check "a new eigenparameter is recognised" (Search.is_param env parameter);
      check "a meta cannot mention a later eigenparameter" (Option.is_none (Search.unify env meta parameter));
      let bound = make_variable ("?0", rigid_type) in
      let env = Search.new_env [make_abstraction (bound, bound)] in
      let _, fresh = Search.new_meta env [] rigid_type in
      check "generated names avoid bound variables too" (fst (Syntax.destruct_variable fresh) <> "?0"));
  run "a non-parameter after a parameter is refused by pattern recognition" (fun () ->
      let rigid = make_variable ("p", prop_type) in
      let env, f = Search.new_meta (Search.new_env [rigid]) []
          (Syntax.make_function_type (prop_type, Syntax.make_function_type (prop_type, prop_type))) in
      let env, a = Search.new_param env prop_type in
      let candidate = Syntax.make_applications (f, [a; Syntax.truth_term]) in
      check "an argument that is a constant makes the application a non-pattern"
        (Option.is_none (Search.unify env candidate rigid)));
  run "equality substitution instantiates the abstraction binder" (fun () ->
      let x = make_variable ("x", prop_type) and y = make_variable ("y", prop_type) in
      let alpha = make_type_variable "alpha" in
      let env, types = Search.flexible_types (Search.new_env [x; y]) [alpha] in
      let flexible = type_of (instantiate types (make_variable ("v", alpha))) in
      let env, z = Search.new_param env flexible in
      let env, meta = Search.new_meta env [] flexible in
      let resolved = Option.get (Search.unify env meta x) in
      let equality = Syntax.make_equation (x, y) in
      let result = Search.rewriting resolved z (Syntax.make_equation (z, z)) (Conversion.assumption equality) in
      let expected = Syntax.make_equation (Syntax.make_equation (x, x), Syntax.make_equation (y, y)) in
      check "the reconstructed equality rewrites both bound occurrences"
        (alpha_equal (conclusion result) expected);
      check "the reconstructed equality retains the original assumption"
        (List.exists (alpha_equal equality) (hypotheses result)));
  run "search occurs checks respect bound metavariables" (fun () ->
      let p = make_variable ("p", prop_type) in
      let env, meta = Search.new_meta (Search.new_env [p]) [] prop_type in
      let bound_only = make_application (make_abstraction (meta, meta), p) in
      let bound = Search.unify env meta bound_only in
      check "a metavariable bound inside its candidate is not free" (Option.is_some bound);
      (match bound with
       | Some env -> check "its instantiated value keeps the bound variable"
           (Kernel.alpha_equal (Search.instantiate env meta) bound_only)
       | None -> ());
      let y = make_variable ("y", prop_type) in
      let free = make_application (make_abstraction (y, meta), p) in
      check "a free occurrence under another binder remains cyclic" (Option.is_none (Search.unify env meta free));
      let env, other = Search.new_meta env [] prop_type in
      let env = Option.get (Search.unify env other meta) in
      let hidden = make_application (make_abstraction (meta, other), p) in
      check "a prior binding cannot be captured to hide a cycle"
        (Option.is_none (Search.unify env meta hidden)));
  run "polymorphic fact discharge respects differently typed shadowing" (fun () ->
      let alpha = make_type_variable "alpha" and beta = make_type_variable "beta" in
      let outer = make_variable ("x", beta) and inner = make_variable ("x", alpha) in
      let lambda = make_abstraction (inner, outer) in
      let theorem = Logic.generalise outer (Conversion.reflexive lambda) in
      let outer' = make_variable ("y", prop_type) and inner' = make_variable ("z", Syntax.nat_type) in
      let lambda' = make_abstraction (inner', outer') in
      let target = Syntax.make_forall (outer', Syntax.make_equation (lambda', lambda')) in
      let _, fact = Search.fact (Search.new_env [target]) theorem in
      let discharged = Search.discharge_by_facts [fact] (Conversion.assumption target) in
      check "an alpha-renamed polymorphic fact discharges its instance"
        (List.is_empty (hypotheses discharged) && Kernel.alpha_equal (conclusion discharged) target);
      let same_typed_inner = make_variable ("z", prop_type) in
      let same_typed_lambda = make_abstraction (same_typed_inner, outer') in
      let same_typed_target = Syntax.make_forall (outer', Syntax.make_equation (same_typed_lambda, same_typed_lambda)) in
      let discharged = Search.discharge_by_facts [fact] (Conversion.assumption same_typed_target) in
      check "type instantiation still avoids capture when the types coincide"
        (List.is_empty (hypotheses discharged) && Kernel.alpha_equal (conclusion discharged) same_typed_target);
      let inner_identity = make_abstraction (same_typed_inner, same_typed_inner) in
      let different = Syntax.make_forall (outer', Syntax.make_equation (inner_identity, inner_identity)) in
      let retained = Search.discharge_by_facts [fact] (Conversion.assumption different) in
      check "the inner bound variable cannot replace the outer one"
        (List.exists (Kernel.alpha_equal different) (hypotheses retained)));
  run "conditional facts specialize only types independent of their dependencies" (fun () ->
      let premise = prop "(p:prop)" in
      let conditional = Logic.undischarge (Logic.discharge premise identity_rule) in
      let control = Search_control.start { Search_control.default with max_steps = 5_000 } in
      let goal = prop at_two_types in
      let assumed = { (mk_goal ~bound:World.intuitionistic ~ctx:(free_variables_of_list [goal; premise]) goal)
                      with asl = ["premise", Conversion.assumption premise] } in
      let theorem = match Iprover.iprover ~control [conditional] assumed with
        | [], justify -> Logic.discharge premise (justify [])
        | _ -> failwith "the conditional polymorphic rule left goals" in
      check "an unrelated premise permits two type instances without changing the grade"
        (is_constructive theorem && List.is_empty (hypotheses theorem));
      let typed_hypothesis = prop "∀x:α. x = x" in
      let dependent = Logic.undischarge (Logic.discharge typed_hypothesis identity_rule) in
      let target = prop "∀x:β. (λy:β. y) x = x" in
      let _, fixed_hypothesis = Search.fact (Search.new_env [target]) dependent in
      let retained = Search.discharge_by_facts [fixed_hypothesis] (Conversion.assumption target) in
      check "a type in a hypothesis cannot be changed when discharging a fact"
        (List.exists (Kernel.alpha_equal target) (hypotheses retained));
      let contextual = Conversion.reflexive (make_variable ("x", make_type_variable "α")) in
      let target = prop "(x:β) = x" in
      let _, fixed_context = Search.fact (Search.new_env [target]) contextual in
      let retained = Search.discharge_by_facts [fixed_context] (Conversion.assumption target) in
      check "a type in the explicit variable context cannot be changed either"
        (List.exists (Kernel.alpha_equal target) (hypotheses retained));
      let alpha = make_type_variable "α" and beta = make_type_variable "β" in
      let beta_rule = instantiate_type_variables [(beta, to_type_variable alpha)] identity_rule in
      let mixed = Logic.conj contextual beta_rule in
      let allowed = prop "(x:α) = x ∧ (∀z:nat. (λy:nat. y) z = z)" in
      let _, mixed_fact = Search.fact (Search.new_env [allowed]) mixed in
      let discharged = Search.discharge_by_facts [mixed_fact] (Conversion.assumption allowed) in
      check "a mixed fact specializes its independent type and retains its context"
        (List.is_empty (hypotheses discharged) &&
         List.equal Kernel.alpha_equal (context discharged) (context mixed));
      let changed = prop "(x:prop) = x ∧ (∀z:nat. (λy:nat. y) z = z)" in
      let retained = Search.discharge_by_facts [mixed_fact] (Conversion.assumption changed) in
      check "an independent type does not make the mixed fact's context type flexible"
        (List.exists (Kernel.alpha_equal changed) (hypotheses retained)));
  run "OF leaves independent types available to an existential obtain" (fun () ->
      within_budget "a conditional polymorphic witness specializes before obtain" {|
/// An opaque property whose actual hypothesis is independent of its witness type.
def marked_when : prop → (α → α) → prop where
  marked_when p f = p

/// The hypothesis gives a witness at every element type, including empty ones.
lemma conditional_witness:
  assumes given: p
    shows ∃f : α → α. marked_when p f
using given
by (witness (λx. x); simp add: marked_when.def)

/// Applying the premise must leave the independent element type instantiable.
lemma concrete_witness:
  assumes given: p
    shows ∃f : prop → prop. marked_when p f
proof -
  obtain f : prop → prop where holds: marked_when p f
    using conditional_witness[OF given]
    by blast
  show ?thesis
    by (witness f; exact holds)
qed
|});
  run "supplied dependencies follow introductions inside the goal" (fun () ->
      let premise = prop "(p:prop)" in
      let conditional = Logic.undischarge (Logic.discharge premise identity_rule) in
      let control () = Search_control.start { Search_control.default with max_steps = 5_000 } in
      let theorem = prove ~bound:World.intuitionistic (prop ("p ⇒ " ^ at_two_types))
          (Iprover.iprover ~control:(control ()) [conditional]) in
      check "a premise introduced by the goal is discharged after evidence is used"
        (is_constructive theorem && List.is_empty (hypotheses theorem));
      let separated = prop "(p ⇒ (λy:α. y) (a:α) = a) ∧ (p ⇒ (λz:β. z) (b:β) = b)" in
      let theorem = prove ~bound:World.intuitionistic separated (Iprover.iprover ~control:(control ()) [conditional]) in
      check "separate introductions renew the conditional scheme at each type"
        (is_constructive theorem && List.is_empty (hypotheses theorem));
      let mono = instantiate_type_variables [(Syntax.nat_type, to_type_variable (make_type_variable "α"))] conditional in
      let cases = Logic.left_disjunction mono Syntax.falsity_term in
      let theorem = prove ~bound:World.intuitionistic (prop "p ⇒ (λy:nat. y) (a:nat) = a")
          (Iprover.iprover ~control:(control ()) [cases]) in
      check "case evidence does not add the discharged premise back"
        (is_constructive theorem && List.is_empty (hypotheses theorem)));
  run "search tracks parameters through capture-avoiding bindings" (fun () ->
      let p = make_variable ("p", prop_type) in
      let env, parameter = Search.new_param (Search.new_env [p]) prop_type in
      let env, allowed = Search.new_meta env [parameter] prop_type in
      let env = Option.get (Search.unify env allowed parameter) in
      let env, restricted = Search.new_meta env [] prop_type in
      let candidate = make_application (make_abstraction (parameter, allowed), p) in
      check "the parameter remains in scope after capture-avoiding substitution"
        (List.exists (Kernel.alpha_equal parameter) (Search.params env [candidate]));
      check "a restricted metavariable cannot take that parameter"
        (Option.is_none (Search.unify env restricted candidate));
      let instance = Search.instantiate env candidate in
      refused_by_kernel "the kernel refuses to generalise an escaping parameter"
        "abstraction_congruence: the variable is free in a hypothesis"
        (fun () -> Logic.generalise parameter (Conversion.assumption instance)));
  run "unification checks the types of identically named metavariables" (fun () ->
      let alpha = make_type_variable "alpha" and beta = make_type_variable "beta" in
      let env, meta = Search.new_meta (Search.new_env []) [] alpha in
      let name = fst (Syntax.destruct_variable meta) in
      let differently_typed = make_variable (name, beta) in
      check "a shared name does not equate different rigid types"
        (Option.is_none (Search.unify env meta differently_typed));
      let env, flexible = Search.flexible_types env [alpha] in
      let flexible = fst (List.hd flexible) in
      let left = make_variable (name, flexible) and right = make_variable (name, beta) in
      let env = Option.get (Search.unify env left right) in
      check "a flexible type is unified even when the term names agree"
        (type_equal (Search.resolve_type env flexible) beta));
  run "search equality respects typed binders and capture avoidance" (fun () ->
      let alpha = make_type_variable "alpha" and beta = make_type_variable "beta" in
      let x = make_variable ("x", alpha) and y = make_variable ("y", alpha) in
      let free_x = make_variable ("x", beta) and free_y = make_variable ("y", beta) in
      let left = make_abstraction (x, free_x) and right = make_abstraction (y, free_y) in
      let env = Search.new_env [left; right] in
      check "same spelling at another type remains free" (not (Search.equal env left right));
      check "renaming a binder still preserves equality"
        (Search.equal env left (make_abstraction (y, free_x)));
      let antecedent = Syntax.make_equation (left, right) in
      let p = make_variable ("p", prop_type) in
      let premise = Syntax.make_implication (antecedent, p) in
      let goal = Syntax.make_implication (premise, Syntax.make_disjunction (p, premise)) in
      let theorem = prove ~bound:World.intuitionistic goal (Iprover.iprover ~depth:1 []) in
      check "a misleading equation cannot abort a valid alternative"
        (is_constructive theorem && List.is_empty (hypotheses theorem) && Kernel.alpha_equal (conclusion theorem) goal);
      refused_with "a nonreflexive antecedent supplies no proof" "iprover: no proof found"
        (fun () -> prove ~bound:World.intuitionistic (Syntax.make_implication (premise, p)) (Iprover.iprover ~depth:1 []));
      let env, meta = Search.new_meta env [] alpha in
      let env = Option.get (Search.unify env meta x) in
      check "a replacement equal in spelling to a binder stays free"
        (not (Search.equal env (make_abstraction (x, meta)) (make_abstraction (x, x))));
      check "capture-avoiding instances still compare equal"
        (Search.equal env (make_abstraction (x, meta)) (make_abstraction (y, x)));
      let env = Search.new_env [left; right] in
      let env, types = Search.flexible_types env [alpha] in
      let flexible = fst (List.hd types) in
      let typed = make_variable ("typed", flexible) and settled = make_variable ("typed", beta) in
      let env = Option.get (Search.unify env typed settled) in
      check "a type substitution cannot capture a previously free variable"
        (not (Search.equal env (make_abstraction (make_variable ("x", flexible), free_x))
                (make_abstraction (free_y, free_y)))));
  run "reflexive antecedents determine quantified arguments" (fun () ->
      let theorem = ip "∀(a:α) p. (∀x:α. x = a ⇒ p) ⇒ p" in
      check "the implication reconstructs constructively"
        (is_constructive theorem && List.is_empty (hypotheses theorem) && List.is_empty (context theorem));
      refused_with "reflexivity alone cannot populate an empty type" "iprover: no proof found; an existential goal was left without a witness, which an empty type cannot supply" (fun () ->
          ip "∀p. (∀x:α. x = x ⇒ p) ⇒ p"));
  run "a metavariable once fixed costs its later antecedents nothing" (fun () ->
      (* Instantiating the universal and matching its first antecedent fix
         x; the other antecedents are then plainly assumed, or reflexive,
         and take no choice of their own. *)
      let depth2 s = prove ~bound:World.intuitionistic (prop s) (Iprover.iprover ~depth:2 []) in
      check "three premises of a continuation"
        (is_constructive (depth2 "∀(a:α) t. (∀x. P x ⇒ Q x ⇒ R x ⇒ t) ⇒ P a ⇒ Q a ⇒ R a ⇒ t"));
      check "whichever premise fixes the argument"
        (is_constructive (depth2 "∀(a:α) t. (∀x. Q x ⇒ P x ⇒ R x ⇒ t) ⇒ P a ⇒ Q a ⇒ R a ⇒ t"));
      check "and an equation it makes reflexive"
        (is_constructive (depth2 "∀(a:α) t. (∀x. P x ⇒ (f:α → β) a = f x ⇒ t) ⇒ P a ⇒ t")));
  run "the classical laws are out of reach" (fun () ->
      refused_with "excluded middle" "iprover: no proof found" (fun () -> ip "p ∨ ¬p");
      refused_with "Peirce's law" "iprover: no proof found" (fun () -> ip "((p ⇒ q) ⇒ p) ⇒ p");
      refused_with "double negation elimination" "iprover: no proof found" (fun () -> ip "¬¬p ⇒ p");
      refused_with "nor the half of de Morgan that is weak excluded middle" "iprover: no proof found" (fun () -> ip "¬(p ∧ q) ⇒ ¬p ∨ ¬q"));
  run "the parameter discipline" (fun () ->
      refused_with "a witness may not mention a parameter introduced after it" "iprover: no proof found" (fun () ->
          ip "(∀y:β. ∃x:α. R x y) ⇒ (∃x. ∀y. R x y)");
      refused_with "and a type that may be empty supplies no witness at all" "iprover: no proof found; an existential goal was left without a witness, which an empty type cannot supply" (fun () ->
          ip "(∀x:α. P x) ⇒ (∃x:α. P x)");
      check "though a denial needs none" (is_constructive (ip "(∀x:α. ¬P x) ⇒ ¬(∃x. P x)")));
  run "a biconditional gives its other side whole" (fun () ->
      (* The goal is the right side of an assumed biconditional whose left
         side is assumed too: taking it apart first made one goal of each
         quantified conjunct, each to be found again among the parts. *)
      let control = Search_control.start { Search_control.default with max_steps = 20_000 } in
      let b = "(∃q:α. L q) ∧ (∃r:α. U r) ∧ (∀q r:α. R q r ⇒ L r ⇒ L q) ∧ (∀q. L q ⇒ ∃r. R q r ∧ L r) \
               ∧ (∀q r:α. R q r ⇒ U q ⇒ U r) ∧ (∀r. U r ⇒ ∃q. R q r ∧ U q) ∧ (∀q. ¬(L q ∧ U q)) \
               ∧ (∀q r:α. R q r ⇒ L q ∨ U r)" in
      check "proved within a small budget"
        (is_constructive
           (prove ~bound:World.intuitionistic (prop ("(a ⇔ " ^ b ^ ") ⇒ a ⇒ " ^ b))
              (Iprover.iprover ~control []))));
  run "an implication from an existential is closed by its assumed copy, without a choice" (fun () ->
      (* Assumed, the implication is read as a universal; proved, it is read
         the same way, so the two meet before either is taken apart. *)
      let none s = prove ~bound:World.intuitionistic (prop s) (Iprover.iprover ~depth:0 []) in
      let ex = "(∃n:α. ∀m. R n m ⇒ ∀k. R n k ⇒ P m k)" in
      check "an implication"
        (is_constructive (none (Printf.sprintf "∀q. (%s ⇒ q) ⇒ (%s ⇒ q)" ex ex)));
      check "an implication of falsity"
        (is_constructive (none (Printf.sprintf "(%s ⇒ ⊥) ⇒ (%s ⇒ ⊥)" ex ex)));
      check "a negation"
        (is_constructive (none (Printf.sprintf "¬%s ⇒ ¬%s" ex ex)));
      check "a biconditional"
        (is_constructive (none (Printf.sprintf "∀q. (q ⇒ %s) ⇒ (%s ⇒ q) ⇒ (q ⇔ %s)" ex ex ex))));
  run "a thesis concluded only by clauses is the disjunction of their cases" (fun () ->
      (* With the clauses' existentials for the thesis, the proof goes
         back through the clauses: by cases on the disjunction, and with
         no clause at all, from falsity. *)
      check "one clause per case of a disjunction"
        (is_constructive (ip "∀(P:α → prop) (Q:α → prop) a b thesis. P a ∨ Q b ⇒ \
            (∀x. P x ⇒ thesis) ⇒ (∀y z. Q y ⇒ Q z ⇒ thesis) ⇒ thesis"));
      check "no clause"
        (is_constructive (ip "∀(P:α → prop) a thesis. (∀x. ¬P x) ⇒ P a ⇒ thesis"));
      check "a conjunct closed by a universal assumption"
        (is_constructive (prove ~bound:World.intuitionistic
           (prop "∀(r:α → prop) (f:β → α → α) (D:β → prop) s thesis. \
              (∀s. (∀i. ¬r i ⇒ f s i = i) ∧ D s ⇒ thesis) ⇒ (∀i. ¬r i ⇒ f s i = i) ⇒ D s ⇒ thesis")
           (Iprover.iprover ~depth:1 []))));
  run "an equation between propositions is proved by reflexivity at its witness" (fun () ->
      (* Taken apart into its two implications, [?x = ⊤] left the witness
         with nothing to settle it, since [⊤ ⇒ ?x] has no proof of its own:
         the existential, and the thesis of an obtain whose condition says
         it, had none. *)
      check "an existential"
        (is_constructive (ip "∃x:prop. x = ⊤"));
      check "the thesis of an obtain, one condition"
        (is_constructive (ip "∀thesis. (∀x:prop. x = ⊤ ⇒ thesis) ⇒ thesis"));
      check "and two conditions on one witness"
        (is_constructive (ip "∀thesis. (∀x:prop. x = ⊤ ⇒ x = ⊤ ⇒ thesis) ⇒ thesis"));
      check "or an equivalence"
        (is_constructive (ip "∀thesis. (∀x:prop. (x ⇔ ⊤) ⇒ thesis) ⇒ thesis"));
      within_budget "a thesis stated in a document" {|
lemma witnessed_thesis:
  fixes thesis : prop
  assumes that: ∀x : prop. x = ⊤ ⇒ x = ⊤ ⇒ thesis
  shows thesis
  using that
  by iprover
|});
  run "an obtain passing on the witnesses of an assumed existential" (fun () ->
      (* The plainest obtain: one assumed existential, opened, and its six
         witnesses passed on to the continuation, whose conditions are the
         existential's own, renamed.  One of them is itself an existential,
         which the opened assumption has already taken apart, and one a
         universal.  Matched whole, that existential condition met no
         assumption, and the six witnesses were left to the witness rule,
         a choice each, with the assumed universal instantiated at every
         one: some 650 steps here, and with a theory's rules in scope more
         than a hundred thousand. *)
      let control = Search_control.start { Search_control.default with max_steps = 200 } in
      let goal = prop "∀(layout : β → γ → ρ → prop) (es : σ → β) (ed : δ → γ) (mem : ν → γ → prop) (zero : τ) \
          (positive : κ → prop) (p : δ → ω → (ν → τ) → π) (placed : β → ρ → μ → ω) (position : ζ → μ) \
          (price : κ → κ → κ → π) (f : ζ → κ) thesis. \
          (∃S D R T k h. layout (es S) (ed D) R ∧ (∃x. mem x (ed D) ∧ ¬T x = zero) ∧ positive k ∧ \
             (∀z. p D (placed (es S) R (position z)) T = price k (f z) h)) ⇒ \
          (∀E D Q T k h. layout (es E) (ed D) Q ⇒ (∃x. mem x (ed D) ∧ ¬T x = zero) ⇒ positive k ⇒ \
             (∀z. p D (placed (es E) Q (position z)) T = price k (f z) h) ⇒ thesis) ⇒ thesis" in
      let proved =
        try is_constructive (prove ~bound:World.intuitionistic goal (Iprover.iprover ~control []))
        with Search_control.Resource_limit _ -> false in
      check (Printf.sprintf "proved within a small budget: %d search steps" (Search_control.used control)) proved);
  run "an antecedent of any shape that one assumption matches is discharged with the instance" (fun () ->
      (* The premise [obtain] proves its thesis from, beside the obtained
         facts, and a fact whose antecedent is a negation: each is used in
         the one step that instantiates it.  Proved afresh instead — the
         universal antecedent by a parameter, an instance of the assumed
         universal and a match, the negation by Dyckhoff's rule, which fixes
         nothing — they took several choices each, and with an unrelated
         universal in scope, as an induction hypothesis is, exhausted a
         step budget. *)
      let depth1 s = prove ~bound:World.intuitionistic (prop s) (Iprover.iprover ~depth:1 []) in
      check "a universal antecedent"
        (is_constructive (depth1 "∀(r:α → prop) (f:β → α → α) (D:β → prop) s thesis. \
            (∀s. (∀i. ¬r i ⇒ f s i = i) ⇒ D s ⇒ thesis) ⇒ (∀i. ¬r i ⇒ f s i = i) ⇒ D s ⇒ thesis"));
      check "a negated antecedent"
        (is_constructive (depth1 "∀(r:α → prop) (f:β → α → α) s x. (∀i. ¬r i ⇒ f s i = i) ⇒ ¬r x ⇒ f s x = x"));
      let control = Search_control.start { Search_control.default with max_steps = 250 } in
      check "beside an unrelated universal, within a small budget"
        (is_constructive (prove ~bound:World.intuitionistic
           (prop "∀(r:α → prop) (f:β → α → α) (D:(α → α) → prop) (n:α → α) (d:prop) thesis. \
               (∀m. d ⇒ (∃s. (∀i. ¬r i ⇒ f s i = i) ∧ D (λi. m (f s i)))) ⇒ d \
               ⇒ (∀s. (∀i. ¬r i ⇒ f s i = i) ⇒ D (λi. n (f s i)) ⇒ thesis) \
               ⇒ (∃s. (∀i. ¬r i ⇒ f s i = i) ∧ D (λi. n (f s i))) ⇒ thesis")
           (Iprover.iprover ~control [])));
      (* An equivalence is no atom: [L ?a ⇔ L ?b] is not closed by making
         its sides the same, which would prove only [a = a]. *)
      check "an equivalence antecedent is not met by reflexivity"
        (is_constructive (ip "∀(L:α → prop) x y q. (∀a b. (L a ⇔ L b) ⇒ a = b) ⇒ (L x ⇔ q) ⇒ (L y ⇔ q) ⇒ x = y")));
  run "a universal concluding a conjunction is directed at each conjunct of the goal" (fun () ->
      (* The induction step of a claim [R u v ∧ (R a u ⇒ R v b ⇒ S k u v)],
         from a helper stating it with its parameters in another order. The
         goal's conclusion is taken apart into [R u v] and [S k u v]; each is
         a conjunct of the helper's conclusion, at the instance the goal
         makes of it, whose antecedents the assumptions then settle one by
         one. Compared with the helper's whole conclusion, neither conjunct
         directed it, and the search exhausted its budget. *)
      let control = Search_control.start { Search_control.default with max_steps = 5_000 } in
      let step = "∀(R:α → α → prop) (S:(α → α) → α → α → prop) a b. \
          (∀u c v k. (R u c ∧ (R a u ⇒ R c b ⇒ S k u c)) ∧ (R c v ∧ (R a c ⇒ R v b ⇒ S k c v)) \
             ⇒ R u v ∧ (R a u ⇒ R v b ⇒ S k u v)) \
          ⇒ (∀k u c v. (R u c ∧ (R a u ⇒ R c b ⇒ S k u c)) ∧ (R c v ∧ (R a c ⇒ R v b ⇒ S k c v)) \
             ⇒ R u v ∧ (R a u ⇒ R v b ⇒ S k u v))" in
      check "within a small budget"
        (is_constructive (prove ~bound:World.intuitionistic (prop step) (Iprover.iprover ~control []))));
  run "the conjunct whose antecedents the assumptions settle is tried first" (fun () ->
      (* Generated faces: both helpers of the induction conclude [_ ∈
         conv(S) ∧ (∀F. …)], so the step's goal [comb t x y ∈ conv(S)] is a
         conjunct of the base case's helper too, which leaves [comb t x y ∈
         S] to prove. The step's helper, whose antecedents the assumptions
         settle, is tried first; and the goal [G (meet S F) (comb t x y)],
         under the universal [∀F] of the second conjunct, meets it there
         too. Directed at each conjunct in turn, the search exhausted the
         library's budget; at neither, it took over 150,000 steps. *)
      within_budget "generated faces" {|
lemma faces:
    fixes Mem : α → σ → prop
      and conv : σ → σ
      and G : σ → α → prop
      and Fc : σ → σ → prop
      and meet : σ → σ → σ
      and comb : β → α → α → α
      and Lo Hi : β → prop
  assumes leaf: ∀S x. Mem x S ⇒ Mem x (conv S) ∧ (∀F. Fc (conv S) F ⇒ Mem x F ⇒ G (meet S F) x)
      and closure: ∀S x y t. Lo t ⇒ Hi t ⇒ Mem x (conv S) ∧ (∀F. Fc (conv S) F ⇒ Mem x F ⇒ G (meet S F) x) ⇒
        Mem y (conv S) ∧ (∀F. Fc (conv S) F ⇒ Mem y F ⇒ G (meet S F) y) ⇒
        Mem (comb t x y) (conv S) ∧ (∀F. Fc (conv S) F ⇒ Mem (comb t x y) F ⇒ G (meet S F) (comb t x y))
    shows (∀x S. Mem x S ⇒ Mem x (conv S) ∧ (∀F. Fc (conv S) F ⇒ Mem x F ⇒ G (meet S F) x)) ∧
      (∀t S x y. Lo t ∧ Hi t ∧ (Mem x (conv S) ∧ (∀F. Fc (conv S) F ⇒ Mem x F ⇒ G (meet S F) x)) ∧
          (Mem y (conv S) ∧ (∀F. Fc (conv S) F ⇒ Mem y F ⇒ G (meet S F) y)) ⇒
        Mem (comb t x y) (conv S) ∧ (∀F. Fc (conv S) F ⇒ Mem (comb t x y) F ⇒ G (meet S F) (comb t x y)))
  by (iprover only: leaf closure)
|};
      (* Piecewise approximation: the helpers for one piece and for two
         conclude [u ≤ v ∧ (∀d. 0 < d ⇒ ∃g I. …)]. The goal [a ≤ b] of the
         step is a conjunct of both; only the two pieces' helper has
         antecedents the assumptions settle. *)
      within_budget "piecewise approximation" {|
lemma approximation:
    fixes Le Lt : α → α → prop
      and Pc : (α → α) → α → α → prop
      and Cont : α → α → (α → α) → prop
      and Has : (α → α) → (α → α) → α → α → α → prop
      and z : α
  assumes one_piece: ∀u v c k. Le u v ∧ Cont u v c ∧ (∀x. Lt u x ⇒ Lt x v ⇒ k x = c x) ⇒
          Le u v ∧ (∀d. Lt z d ⇒ (∃g I. Cont u v g ∧ g u = z ∧ g v = z ∧ Has k g I u v ∧ Lt I d))
      and two_pieces: ∀k u c v.
          (Le u c ∧ (∀d. Lt z d ⇒ (∃g I. Cont u c g ∧ g u = z ∧ g c = z ∧ Has k g I u c ∧ Lt I d))) ∧
          (Le c v ∧ (∀d. Lt z d ⇒ (∃g I. Cont c v g ∧ g c = z ∧ g v = z ∧ Has k g I c v ∧ Lt I d))) ⇒
          Le u v ∧ (∀d. Lt z d ⇒ (∃g I. Cont u v g ∧ g u = z ∧ g v = z ∧ Has k g I u v ∧ Lt I d))
    shows (∀f a b g. Le a b ∧ Cont a b g ∧ (∀x. Lt a x ⇒ Lt x b ⇒ f x = g x) ⇒
          Le a b ∧ (∀d. Lt z d ⇒ (∃g I. Cont a b g ∧ g a = z ∧ g b = z ∧ Has f g I a b ∧ Lt I d))) ∧
      (∀f a c b.
          (Pc f a c ∧ (Le a c ∧ (∀d. Lt z d ⇒ (∃g I. Cont a c g ∧ g a = z ∧ g c = z ∧ Has f g I a c ∧ Lt I d)))) ∧
          (Pc f c b ∧ (Le c b ∧ (∀d. Lt z d ⇒ (∃g I. Cont c b g ∧ g c = z ∧ g b = z ∧ Has f g I c b ∧ Lt I d)))) ⇒
        Le a b ∧ (∀d. Lt z d ⇒ (∃g I. Cont a b g ∧ g a = z ∧ g b = z ∧ Has f g I a b ∧ Lt I d)))
  by (iprover only: one_piece two_pieces)
|});
  run "a universal is not instantiated again at the facts it was" (fun () ->
      (* A fact whose antecedents the assumptions settle puts its conclusion,
         a case split on a witness included, among them; instantiated again
         at every level of the search it put a copy of it beside the last,
         under new parameters, and a goal it could not help with took time
         exponential in the depth to refuse: the missing import of a lemma
         in the library, whose conclusion then mentioned a variable where it
         meant the theory's constant, took over 120,000 steps. *)
      let fact = "∀(u:α) c r o k f t b w s p. Rep u c r o k f t b w s ⇒ In p c ⇒ Bel u p w ⇒ \
          (∃x y. In x c ∧ In y c ∧ ((∃i j. In i c ∧ In j c ∧ Bel u i r ∧ Bel u j o ∧ Pair u c i j x) ∧ (y = f ∨ y = t) ∧ Pair u c x y p))" in
      let given = "Rep u c r o k f t b w s ⇒ In p c ⇒ Bel u p w" in
      let attempt shown =
        let control = Search_control.start { Search_control.default with max_steps = 20_000 } in
        prove ~bound:World.intuitionistic (prop (Printf.sprintf "(%s) ⇒ %s ⇒ (∃x y. In x c ∧ In y c ∧ %s)" fact given shown))
          (Iprover.iprover ~control []) in
      check "the instance proves a goal it concludes" (is_constructive (attempt "Pair u c x y p"));
      refused_with "and a goal it does not conclude fails within a small budget" "iprover: no proof found" (fun () ->
          attempt "Q u c x y p"));
  run "a universal that concludes a goal whole closes it without a choice" (fun () ->
      (* A hypothesis stated with its quantifiers bracketed another way is
         the goal after its introductions.  The conjunction, with its
         biconditional and nested quantifiers, was taken apart first, and
         each part then asked the universal to be instantiated afresh, with
         a choice among the assumptions for every antecedent. *)
      let body = "A i ∧ (∀p. In p C ⇒ R p i ⇒ ∃v. In v C ∧ S p v) ∧ \
          (∀c. In c C ⇒ (Tt c o ⇔ ∃p. In p C ∧ R p i ∧ S p c))" in
      let restated =
        Printf.sprintf "(∀i o. In i C ⇒ In o C ⇒ E i o ⇒ %s) ⇒ ∀i. In i C ⇒ ∀o. In o C ⇒ E i o ⇒ %s" body body in
      check "a conjunction, at depth zero"
        (is_constructive (prove ~bound:World.intuitionistic (prop restated) (Iprover.iprover ~depth:0 [])));
      check "an equivalence, at depth zero"
        (is_constructive
           (prove ~bound:World.intuitionistic (prop "(∀x:α. P x ⇒ (A x ⇔ B x)) ⇒ ∀x. P x ⇒ (A x ⇔ B x)")
              (Iprover.iprover ~depth:0 [])));
      let fact = Conversion.assumption (prop (Printf.sprintf "∀i o. In i C ⇒ In o C ⇒ E i o ⇒ %s" body)) in
      let goal = prop (Printf.sprintf "∀i. In i C ⇒ ∀o. In o C ⇒ E i o ⇒ %s" body) in
      check "a supplied fact, at depth zero"
        (match Iprover.iprover ~depth:0 [ fact ] { (mk_goal ~bound:World.intuitionistic goal) with ambient = [ ("", fact) ] } with
         | [], _ -> true
         | _ -> false);
      (* A witness the instance leaves open cannot be supplied by a type that
         may be empty, and the proof would be refused once the step was
         taken as one that cannot fail: the goal is proved from its other
         assumptions all the same. *)
      check "nor where the instance leaves a witness open"
        (is_constructive
           (prove ~bound:World.intuitionistic
              (prop "(∀(x:α) (y:β). P x ⇒ (A x ∧ B x)) ⇒ P (c:α) ⇒ A c ⇒ B c ⇒ A c ∧ B c")
              (Iprover.iprover ~depth:0 [])));
      (* The universal needs an antecedent no assumption gives. *)
      refused_with "but not where an antecedent is not settled" "iprover: no proof found" (fun () ->
          prove ~bound:World.intuitionistic (prop "(∀x:α. P x ⇒ (A x ∧ B x)) ⇒ ∀x. Q x ⇒ (A x ∧ B x)")
            (Iprover.iprover ~depth:0 [])));
  run "a search that spends its budget says how far it went" (fun () ->
      let contains text part =
        let n = String.length part in
        let rec at i = i + n <= String.length text && (String.sub text i n = part || at (i + 1)) in
        at 0 in
      (* The fact of the memo test, with a goal nothing proves. *)
      let unprovable = "(∀(u:α) c r o k f t b w s p. Rep u c r o k f t b w s ⇒ In p c ⇒ Bel u p w ⇒ \
          (∃x y. In x c ∧ In y c ∧ ((∃i j. In i c ∧ In j c ∧ Bel u i r ∧ Bel u j o ∧ Pair u c i j x) ∧ (y = f ∨ y = t) ∧ Pair u c x y p))) \
          ⇒ Rep u c r o k f t b w s ⇒ In p c ⇒ Bel u p w ⇒ (∃x y. In x c ∧ In y c ∧ Q u c x y p)" in
      let control = Search_control.start { Search_control.default with max_steps = 300 } in
      (match prove ~bound:World.intuitionistic (prop unprovable) (Iprover.iprover ~control []) with
       | exception Search_control.Resource_limit {message; _} ->
           check "the failure names the search and the work it did"
             (contains message "iprover used" && contains message "instances of universal facts"
              && contains message "search step budget exhausted")
           ;
           check "and what to try" (contains message "name the facts the proof needs, or give a smaller depth")
       | _ -> check "the goal is not proved" false);
      (* A search that gives up after as many steps says so in its refusal, which a
         user sees where no trace is taken. *)
      (let facts = String.concat " ⇒ " (List.map (fun x -> "P " ^ x) [ "a"; "b"; "c" ]) in
       let goal =
         "∀(P:α → prop) (R:α → α → α → prop) (G:α → prop) a b c. (∀x y z. P x ⇒ P y ⇒ P z ⇒ R x y z ⇒ G x) ⇒ " ^ facts ^ " ⇒ G a" in
       match prove ~bound:World.intuitionistic (prop goal) (Iprover.iprover ~depth:3 []) with
       | exception Refusal.Refused message ->
           check "a long search without a proof says how far it went and what to try"
             (contains message "iprover: no proof found after iprover used" && contains message "smaller depth")
       | _ -> check "the goal is not proved" false);
      (* After many steps without a proof the trace carries a warning, once. *)
      let warnings = ref 0 in
      let control = Search_control.start { Search_control.default with max_steps = 100_000;
        trace = Some (fun event -> if contains event.Search_control.message "warning" then incr warnings) } in
      let watch = Search.progress control ~engine:"test" in
      for _ = 1 to 25_000 do Search_control.step control; Search.tick control watch done;
      check "one warning after twenty thousand steps" (!warnings = 1));
  run "an antecedent written p ⇒ ⊥ is used as it is written" (fun () ->
      (* Instantiating a metavariable with [⊥] leaves [p ⇒ ⊥], not [¬p], as
         the antecedent of an assumption, and the kernel compares the two as
         different terms. *)
      check "an implication whose antecedent is p ⇒ ⊥ is used beside two denials"
        (is_constructive (ip "((p ⇒ ⊥) ⇒ (q ⇒ ⊥) ⇒ ⊥) ⇒ ¬p ⇒ ¬q ⇒ ⊥")));
  run "a consequent that comes to be ⊥ keeps the form it was written in" (fun () ->
      (* A universal concluding every proposition, as a fact stating a free
         proposition variable [False] for [⊥] does once generalised: its
         consequent is a metavariable while its antecedent is taken apart,
         so what is left is written [q y ⇒ ?r], whose instance is
         [q y ⇒ ⊥] once [?r] closes the goal [⊥].  Discharged into [¬q y]
         instead, it was used as an implication the kernel refused, a
         fault of the search. *)
      check "a conjunctive antecedent, as a fact chained into the goal"
        (match Iprover.iprover [] { (mk_goal ~bound:World.intuitionistic (prop "∀x:α. p x ⇒ q x ⇒ ⊥")) with
                                    asl = [ ("", Conversion.assumption (prop "∀(y:α) (r:prop). p y ∧ q y ⇒ r")) ] } with
         | [], _ -> true
         | _ -> false));
  run "depth" (fun () ->
      refused_with "a search too shallow gives up" "iprover: no proof found" (fun () ->
          prove ~bound:World.intuitionistic (prop "p ⇒ (p ∨ q) ∨ r") (Iprover.iprover ~depth:1 []));
      check "and a deeper one succeeds"
        (is_constructive
           (prove ~bound:World.intuitionistic (prop "p ⇒ (p ∨ q) ∨ r") (Iprover.iprover ~depth:2 []))));
  run "the proof may rest only on the goal's assumptions" (fun () ->
      let p = prop "(p:prop)" in
      refused_with "a supplied theorem with a hypothesis of its own is refused"
        "iprover: no proof found"
        (fun () -> Iprover.iprover [ Conversion.assumption p ] (mk_goal ~bound:World.intuitionistic p));
      check "where the same hypothesis assumed by the goal is accepted"
        (match Iprover.iprover [] { (mk_goal ~bound:World.intuitionistic p) with asl = [ ("", Conversion.assumption p) ] } with
         | [], _ -> true
         | _ -> false));
  run "a polymorphic rule is used at two types in one proof" (fun () ->
      let theorem = prove ~bound:World.intuitionistic (prop at_two_types) (Iprover.iprover [ identity_rule ]) in
      check "each instance is discharged at its own types" (List.is_empty (hypotheses theorem)));
  run "an obtain restating the conditions of an assumed existential, beside rules of a theory" (fun () ->
      (* The conditions of the obtained facts are the existential's own, and
         the left rules have taken the assumed existential apart before the
         goal [thesis] is met: an equivalence into its two implications, an
         implication from a conjunction into a curried one, [⊤] away.  The
         conditions still match the assumptions all at once, as the formulas
         they restate, within a small budget.  Matched only as the left rules
         left them they matched nothing, and the witnesses were left to the
         witness rule, each a choice with every rule in scope tried at each:
         thousands of steps here, with a few dozen rules in scope. *)
      let facts = [ "R t s m"; "A t m"; "B t m"; "E t m"; "F t m" ] in
      let binders =
        "∀(R:τ → σ → μ → prop) (A:τ → μ → prop) (B:τ → μ → prop) (C:τ → prop) (D:μ → prop) (E:τ → μ → prop) \
         (F:τ → μ → prop) (G:π → ρ → ν → τ → prop) (d:σ) (o:σ) (t:τ) (s:σ) (m:μ)" in
      (* Closed theorems, as a theory's rules are: equality, and each fact
         beside another, which connect to any goal that mentions them. *)
      let rules =
        List.map (fun rule -> prove ~bound:World.intuitionistic (prop rule) (Iprover.iprover []))
          ([ "∀(x:ι) y. x = y ⇒ y = x"; "∀(x:ι) y z. x = y ⇒ y = z ⇒ x = z"; "∀(f:ι → κ) x y. x = y ⇒ f x = f y" ]
           @ List.concat_map (fun fact ->
               List.filter_map (fun other ->
                   if fact = other then None else Some (Printf.sprintf "%s. %s ⇒ %s ⇒ %s" binders fact other fact)) facts)
               facts) in
      let proves name conditions =
        let control = Search_control.start { Search_control.default with max_steps = 500 } in
        let curried = String.concat " ⇒ " (List.map (fun c -> "(" ^ c ^ ")") conditions) in
        let conjoined = String.concat " ∧ " (List.map (fun c -> "(" ^ c ^ ")") conditions) in
        let goal =
          prop ("∀(R:τ → σ → μ → prop) (A:τ → μ → prop) (B:τ → μ → prop) (C:τ → prop) (D:μ → prop) (E:τ → μ → prop) \
                 (F:τ → μ → prop) (G:π → ρ → ν → τ → prop) (d:σ) (o:σ) thesis. \
                 (∃(t:τ) (s:σ) (m:μ). " ^ conjoined ^ ") ⇒ (∀(t:τ) (s:σ) (m:μ). " ^ curried ^ " ⇒ thesis) ⇒ thesis") in
        let proved =
          try is_constructive (prove ~bound:World.intuitionistic goal (Iprover.iprover ~control rules))
          with Search_control.Resource_limit _ -> false in
        check (Printf.sprintf "%s: proved within a small budget: %d search steps" name (Search_control.used control)) proved in
      proves "an equivalence" [ "R t s m"; "s = d ⇔ A t m"; "s = o ⇔ B t m" ];
      proves "an implication from a conjunction" [ "R t s m"; "C t ∧ D m ⇒ E t m" ];
      proves "a truth" [ "R t s m"; "⊤"; "A t m" ];
      proves "an implication to three witnesses" [ "R t s m"; "s = o ⇒ ∃(p:π) (r:ρ) (v:ν). G p r v t" ];
      proves "all of them"
        [ "R t s m"; "s = d ⇔ A t m"; "s = o ⇔ B t m"; "C t ∧ D m ⇒ E t m"; "⊤"; "s = d ⇒ F t m";
          "s = o ⇒ ∃(p:π) (r:ρ) (v:ν). G p r v t" ]);
  run "duplicate assumptions are not matched as different ways" (fun () ->
      (* Each of three antecedents [P x], [P y], [P z] of an instance is
         matched by each of three facts, and every fact is assumed twice
         over: with every combination a search of its own, six matches an
         antecedent made 216 searches where 27 differ in anything, and the
         goal, which has no proof, went past its budget instead of
         being refused. *)
      let control = Search_control.start { Search_control.default with max_steps = 5_000 } in
      let facts = String.concat " ⇒ " (List.concat_map (fun x -> [ "P " ^ x; "P " ^ x ]) [ "a"; "b"; "c" ]) in
      let goal =
        "∀(P:α → prop) (R:α → α → α → prop) (G:α → prop) a b c. (∀x y z. P x ⇒ P y ⇒ P z ⇒ R x y z ⇒ G x) ⇒ " ^ facts ^ " ⇒ G a" in
      refused_with "refused within the budget" "iprover: no proof found" (fun () ->
          prove ~bound:World.intuitionistic (prop goal) (Iprover.iprover ~control ~depth:2 []));
      check (Printf.sprintf "in %d search steps" (Search_control.used control)) (Search_control.used control < 5_000));
  within_budget "a supplied equation connects to the antecedent needing its reverse" {|
/// The second of two arguments.
def second : α → α → α where
  second x y = y

/// Discarding the first argument.
lemma second_unit:
  shows ∀x y. second x y = y
  by (simp only: second.def)

/// The antecedent [a = second ?p a] is the rule's equation read backwards.
lemma reversed_antecedent:
    fixes P : α → prop
      and a : α
  assumes step: ∀p x. x = second p x ⇒ P x
    shows P a
  by (iprover only: step second_unit)
|};
  within_budget "a universal over a function is taken at the abstraction a goal under a binder makes" {|
/// The goal's [λW. lower W (h (k W))] meets [λW. lower W (?f W)] at the
/// abstraction [λW. h (k W)], which [holds] also states.
lemma function_instance:
    fixes lower : β → α → δ
      and h : γ → α
      and k : β → γ
      and P : (β → α) → prop
      and Q : (β → δ) → prop
  assumes combination: ∀f. P f ⇒ Q (λW. lower W (f W))
      and holds: P (λW. h (k W))
    shows Q (λW. lower W (h (k W)))
using combination holds
by iprover

/// Only the higher-order patterns [?angle W], under the binders of the
/// antecedent and of the conclusion, say which function the instance is
/// at: every member's term nonnegative bounds the sum of minorants.
lemma minorant_sum:
    fixes sum : σ → (β → ρ) → ρ
      and le : ρ → ρ → prop
      and lower : β → ρ → ρ
      and h : ρ → γ → ρ
      and k : β → γ
      and S : β → prop
      and C : σ
      and z a : ρ
  assumes combination: ∀angle. (∀W. S W ⇒ le z (angle W)) ⇒ le z (sum C (λW. lower W (angle W)))
      and nonnegative: ∀W. S W ⇒ le z (h a (k W))
    shows le z (sum C (λW. lower W (h a (k W))))
using combination nonnegative
by iprover
|};
  finish ()
