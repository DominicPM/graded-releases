(* Backward chaining with unification over hint rules: witnesses fixed by
   resolution, obligations left to the caller, and the failure reported. *)

open Graded
open Kernel
open Tactics
open Check

let prop s = Parser.parse_prop Logical_syntax.initial s

(* A toy resource calculus: [take p a f] says that the composite [p] splits
   into [a] and the frame [f]. The four rules extract an atom from a tree of
   composites, a Horn program whose conclusions overlap, so which clause
   applies is decided by the premises. *)
let take_here = "∀(a:α) f. take (star a f) a f"
let take_only = "∀(a:α). take a a empty"
let take_left = "∀(p:α) a f g. take p a f ⇒ take (star p g) a (star f g)"
let take_right = "∀(p:α) a f g. take p a f ⇒ take (star g p) a (star g f)"
let extraction = [ take_here; take_only; take_left; take_right ]

(* The goal with the rules as premises, so that one parse gives them the
   types of the goal, run through [backchain] given the premises themselves
   as its rules. *)
let with_rules rules conclusion =
  List.fold_right (fun rule goal -> "(" ^ rule ^ ") ⇒ " ^ goal) rules conclusion

let premised rules conclusion =
  let goals, _ = repeat disch_tac (mk_goal ~bound:World.intuitionistic (prop (with_rules rules conclusion))) in
  match goals with [ goal ] -> goal | _ -> failwith "the rules did not become premises"

(* The premises are discharged last first; the rules are tried in the order
   the theory lists them. *)
let rules_in_order (goal : goal) = List.rev_map snd goal.asl

let outcome ?depth rules conclusion =
  let goal = premised rules conclusion in
  Backchain.backchain ?depth (rules_in_order goal) goal

let solve ?depth rules conclusion =
  prove ~bound:World.intuitionistic (prop (with_rules rules conclusion)) (repeat disch_tac >> fun goal ->
      Backchain.backchain ?depth (rules_in_order goal) goal)

let conclusions goals = List.map (fun (g : goal) -> g.w) goals

let () =
  run "missing supplied dependencies become actual residual obligations" (fun () ->
      let premise = prop "(a:α) = b" and wanted = prop "(b:α) = a" in
      let rule = Conversion.sym (Conversion.assumption premise) in
      let original = mk_goal ~bound:World.intuitionistic wanted in
      let goals, justify = Backchain.backchain [rule] original in
      check "the dependency is returned to the caller instead of reintroduced after reconstruction"
        (List.equal Kernel.alpha_equal (conclusions goals) [premise]);
      refused_with "an unprovided assumption still cannot be laundered through justification"
        "backchain: the proof rests on an assumption the goal does not make"
        (fun () -> justify [Conversion.assumption premise]);
      let assumed = { original with asl = ["given", Conversion.assumption premise] } in
      let goals, justify = Backchain.backchain [rule] assumed in
      check "a dependency already in the goal stays an actual assumption"
        (goals = [] && List.exists (Kernel.alpha_equal premise) (hypotheses (justify []))));
  run "an obligation nothing fixes is left as a subgoal" (fun () ->
      let conclusion_text = "(∃f. take (star (a:α) b) a f ∧ extra f) ∧ (∀n:nat. n = n)" in
      let goals, justify = outcome extraction conclusion_text in
      let wanted = [ prop "(extra:α → prop) (b:α)"; prop "∀n:nat. n = n" ] in
      check "the instantiated obligation and the ground one are residual, in order"
        (List.equal Kernel.alpha_equal (conclusions goals) wanted);
      let proved = [ Conversion.assumption (List.hd wanted); prove ~bound:World.intuitionistic (List.nth wanted 1) (Iprover.iprover []) ] in
      refused_with "its justification refuses a proof resting on something the goal does not assume"
        "backchain: the proof rests on an assumption the goal does not make"
        (fun () -> justify proved);
      let goal = premised extraction conclusion_text in
      let extra_premise = { goal with asl = goal.asl @ [ ("extra", Conversion.assumption (List.hd wanted)) ] } in
      let goals, justify = Backchain.backchain (rules_in_order goal) extra_premise in
      check "an assumption of the goal then closes the instantiated obligation" (List.length goals = 1);
      let theorem = justify [ prove ~bound:World.intuitionistic (List.nth wanted 1) (Iprover.iprover []) ] in
      check "and the theorem proves the goal" (Kernel.alpha_equal (conclusion theorem) extra_premise.w));
  run "an unsolvable obligation that mentions a witness is reported" (fun () ->
      refused_reporting "the stuck obligation is named" "no rule or assumption solves"
        (fun () -> outcome extraction "∃f. take (star (a:α) b) c f"));
  run "depth bounds the chain of premises" (fun () ->
      refused_reporting "a bound that is too small stops the search" "backchain"
        (fun () -> outcome ~depth:1 extraction "∃f. take (star (star (a:α) b) c) b f"));
  run "a premise that repeats its goal is not searched again" (fun () ->
      let repeating =
        [ "∀(p:α) a f. take p a f ⇒ take p a f"; "∀(p:α) a f. take p a f ⇒ take p a f" ] @ extraction
      in
      check "a rule whose premise is its own conclusion does not hide the solution"
        (is_constructive (solve repeating "∃f. take (star (a:α) b) b f"));
      refused_reporting "and an unsolvable goal fails at once rather than after exponentially many repetitions"
        "no rule or assumption solves"
        (fun () -> outcome repeating "∃f. take (star (a:α) b) c f"));
  run "a rule that names an unknown is preferred to one that gives it a shape" (fun () ->
      let rules = [ "∀(p:α) x. keep p (wrap x)"; "∀(p:α). keep p p" ] in
      let goals, _ = outcome rules "∃f. keep (a:α) f ∧ extra f" in
      check "the later rule that adds no unknown is the one applied"
        (List.equal Kernel.alpha_equal (conclusions goals) [ prop "(extra:α → prop) (a:α)" ]));
  run "an obligation that is a beta-redex is solved and its proof bridged" (fun () ->
      let rules = [ "∀(q:α → prop) x. q x ⇒ holds_at q x"; "∀(y:α). hasp y" ] in
      check "the redex premise is the proof of the instance"
        (is_constructive (solve rules "holds_at (λy:α. hasp y) (a:α)")));
  run "a rule about a function written as an abstraction meets one by higher-order patterns" (fun () ->
      (* Differentiation by the operation heading the body: [λt. f t + g t]
         meets [λt. t + c] with [f] and [g] the abstractions of [t] and
         of [c], as [rule] reads it. The value the product rule computes
         reaches the goal through redexes such as [(λt. t + c) a]. *)
      let derivatives = [
        "∀(x:α). slope (λt:α. t) x unit";
        "∀(c:α) x. slope (λt:α. c) x null";
        "∀(f:α → α) g x df dg. slope f x df ⇒ slope g x dg ⇒ slope (λt. sum (f t) (g t)) x (sum df dg)";
        "∀(f:α → α) g x df dg. slope f x df ⇒ slope g x dg ⇒ \
         slope (λt. product (f t) (g t)) x (sum (product df (g x)) (product (f x) dg))" ] in
      check "a sum's derivative is found"
        (is_constructive (solve derivatives "∃d. slope (λt:α. sum t c) a d"));
      check "a product's derivative is the value the product rule computes"
        (is_constructive (solve derivatives
           "slope (λt:α. product t (sum t c)) a (sum (product unit (sum a c)) (product a (sum unit null)))"));
      (* [λt. c] meets no body mentioning [t]: the obligations that would
         need it are left to the caller. *)
      let goals, _ = outcome derivatives "slope (λt:α. product t t) a (sum (product null a) (product a null))" in
      let identity = prop "(slope:(α → α) → α → α → prop) (λt:α. t) (a:α) null" in
      check "the variable is not read as a constant"
        (List.equal Kernel.alpha_equal (conclusions goals) [ identity; identity ]));
  run "a pattern's solution met in its eta-short form still meets a rule" (fun () ->
      (* A body such as [c - t] or [c ⋅ t] is met in its eta-short form
         [(-) c] or [(⋅) c], which the rules for [λt. f t - g t] and
         [λt. f t ⋅ g t] must meet again as the abstraction. *)
      let derivatives = [
        "∀(x:α). slope (λt:α. t) x unit";
        "∀(c:α) x. slope (λt:α. c) x null";
        "∀(f:α → α) g x df dg. slope f x df ⇒ slope g x dg ⇒ slope (λt. sum (f t) (g t)) x (sum df dg)";
        "∀(f:α → α) g x df dg. slope f x df ⇒ slope g x dg ⇒ slope (λt. difference (f t) (g t)) x (difference df dg)";
        "∀(f:α → α) g x df dg. slope f x df ⇒ slope g x dg ⇒ \
         slope (λt. product (f t) (g t)) x (sum (product df (g x)) (product (f x) dg))" ] in
      check "an eta-short difference is differentiated"
        (is_constructive (solve derivatives "∃d. slope (λt:α. difference c t) a d"));
      check "an eta-short product is differentiated"
        (is_constructive (solve derivatives "∃d. slope (λt:α. product c t) a d"));
      check "and so is one nested in a sum"
        (is_constructive (solve derivatives "∃d. slope (λt:α. sum (difference c t) c) a d")));
  run "an equation that only fixes a witness waits for the obligations that compute it" (fun () ->
      (* The shape [rule derivative_value] leaves: a derivative is computed
         by the rules and the stated value is equated with it afterwards.
         Taking [d = v] first would fix [d] to [v] by unification and leave
         rule obligations that are false. *)
      let derivatives = [
        "∀(x:α). slope (λt:α. t) x unit";
        "∀(c:α) x. slope (λt:α. c) x null";
        "∀(f:α → α) g x df dg. slope f x df ⇒ slope g x dg ⇒ slope (λt. sum (f t) (g t)) x (sum df dg)";
        "∀(f:α → α) g x df dg. slope f x df ⇒ slope g x dg ⇒ slope (λt. difference (f t) (g t)) x (difference df dg)" ] in
      let computed = prop "(sum:α → α → α) ((difference:α → α → α) (null:α) (unit:α)) (null:α) = (v:α)" in
      List.iter (fun (order, conclusion) ->
          let goals, _ = outcome derivatives conclusion in
          check (order ^ ": the only obligation left equates the computed derivative with the value")
            (List.equal Kernel.alpha_equal (conclusions goals) [ computed ]))
        [ ("the derivative first", "∃d. slope (λt:α. sum (difference c t) c) a d ∧ d = v");
          ("the equation first", "∃d. d = v ∧ slope (λt:α. sum (difference c t) c) a d") ]);
  finish ()
