(** Derived equality reasoning and conversions.
    Nothing here is trusted: every theorem comes from the kernel rules.

    The kernel rules that accept fresh syntax take a variable context, or
    without one the free variables of that syntax, which is the smallest
    context over which it is well formed.  The wrappers below use the
    latter; the binary rules then take unions of contexts, as the paper's
    derived rules do. *)

[@@@warning "+4"]

open Kernel
open Syntax

type conversion = term -> thm

type outcome = Unchanged | Changed of thm

let reflexive tm = reflexivity tm

let assumption tm = assume tm

let beta_reduction tm = beta tm

let instantiate_theorem theta th = instantiate_variables theta th

let weaken vars th = instantiate_variables ~context:(Context.of_terms (context_union (context th) (List.sort_uniq term_compare vars))) [] th

let apply_to_term tm th = application_congruence (reflexive tm) th

let apply_to_theorem th tm = application_congruence th (reflexive tm)

let outcome_theorem tm = function Unchanged -> reflexive tm | Changed th -> th

let outcome_result tm = function Unchanged -> tm | Changed th -> right_side (conclusion th)

let theorem_then th = function Unchanged -> th | Changed next -> transitivity th next

let then_theorem outcome th = match outcome with Unchanged -> th | Changed first -> transitivity first th

let application_outcome f x function_outcome argument_outcome =
  match function_outcome, argument_outcome with
  | Unchanged, Unchanged -> Unchanged
  | (Changed _, _ | _, Changed _) -> Changed (application_congruence (outcome_theorem f function_outcome) (outcome_theorem x argument_outcome))

let abstraction_outcome v = function Unchanged -> Unchanged | Changed th -> Changed (abstraction_congruence v th)

let sym th =
  let tm = conclusion th in
  let l, _ = destruct_equation tm in
  let lth = reflexive l in
  equality_modus_ponens (application_congruence (apply_to_term (operator (operator tm)) th) lth) lth

let alpha tm1 tm2 =
  if alpha_equal tm1 tm2 then transitivity (reflexive tm1) (reflexive tm2)
  else Refusal.refuse "alpha: terms are not alpha-equivalent"

let beta_conversion tm =
  match tm with
  | Application ((Abstraction (v, _, _) as f), arg, _) ->
      if term_equal arg (var_term v) then beta_reduction tm else instantiate_theorem [ (arg, v) ] (beta_reduction (make_application (f, var_term v)))
  | Application _ | Abstraction _ | Variable _ | Constant _ -> Refusal.refuse "beta_conversion: not a beta-redex"

let operator_conversion (conv : conversion) tm =
  let l, r = destruct_application tm in
  apply_to_theorem (conv l) r

let operand_conversion (conv : conversion) tm =
  let l, r = destruct_application tm in
  apply_to_term l (conv r)

(** {!abstraction_conversion} over a traversal: an unchanged body is no
    inference, and only a body rewritten under hypotheses naming the binder
    is converted again at a fresh binder. *)
let abstraction_traversal (traverse : term -> outcome) tm =
  let v, bod = destruct_abstraction tm in
  match traverse bod with
  | Unchanged -> Unchanged
  | Changed converted when List.exists (is_free_in v) (hypotheses converted) ->
      let fresh = variant (free_variables tm @ context converted @ free_variables_of_list (hypotheses converted)) v in
      let body = substitute [fresh,to_variable v] bod in
      let renamed = make_abstraction (fresh,body) in
      Changed (theorem_then (alpha tm renamed) (abstraction_outcome fresh (traverse body)))
  | Changed converted -> Changed (abstraction_congruence v converted)

(** A conversion's theorem as a traversal's outcome.  Only a theorem that
    says nothing and assumes nothing counts as no change, so that a
    conversion's hypotheses are never dropped. *)
let classify tm th =
  if List.is_empty (hypotheses th) && term_equal (right_side (conclusion th)) tm then Unchanged else Changed th

let abstraction_conversion (conv : conversion) tm =
  outcome_theorem tm (abstraction_traversal (fun body -> classify body (conv body)) tm)

(* [⊢ t = t'] with [t'] the beta-normal form of [t], or [None] where [t]
   is already normal. A normal subterm costs no inference, so that the
   reduct of each step, a normal body with normal arguments substituted
   into it, is only traversed again: reducing [(λv1 ... vn. b) a1 ... an]
   would otherwise rebuild [b] by congruence after each of its [n] steps. *)
type beta_frame =
  | Beta_function of term * term
  | Beta_argument of term * thm option
  | Beta_body of term * term
  | Beta_reduct of term * thm option * thm

let beta_normalise charge tm =
  let memo = Term_nodes.create 32 in
  let rec normalise tm stack =
    Work_budget.step ();
    charge ();
    match Term_nodes.find_opt memo tm with
    | Some result -> deliver result stack
    | None ->
        match tm with
        | Application (f, x, _) -> normalise f (Beta_function (tm, x) :: stack)
        | Abstraction (v, body, _) -> normalise body (Beta_body (tm, var_term v) :: stack)
        | Variable _ | Constant _ -> finish tm None stack
  and finish tm result stack =
    Term_nodes.add memo tm result;
    deliver result stack
  and deliver result = function
    | [] -> result
    | Beta_function (original, x) :: stack -> normalise x (Beta_argument (original, result) :: stack)
    | Beta_argument (original, f') :: stack ->
        (match original with
         | Application (f, x, _) ->
             let congruence = match f', result with
               | None, None -> None
               | f', x' ->
                   let proof tm = function Some th -> th | None -> reflexive tm in
                   Some (application_congruence (proof f f') (proof x x')) in
             let reduced = match congruence with Some th -> right_side (conclusion th) | None -> original in
             if is_abstraction (operator reduced) then
               let step = beta_conversion reduced in
               normalise (right_side (conclusion step)) (Beta_reduct (original, congruence, step) :: stack)
             else finish original congruence stack
         | Abstraction _ | Variable _ | Constant _ -> Internal_error.violated "a beta-normalisation frame lost its application")
    | Beta_body (original, v) :: stack -> finish original (Option.map (abstraction_congruence v) result) stack
    | Beta_reduct (original, congruence, step) :: stack ->
        let step = match result with Some rest -> transitivity step rest | None -> step in
        finish original (Some (match congruence with Some th -> transitivity th step | None -> step)) stack in
  normalise tm []

let beta_normalise_within control tm =
  let control = Search_control.resolve (Some control) in
  match beta_normalise (fun () -> Search_control.step control) tm with Some th -> th | None -> reflexive tm

(* Outside a request, beta normalisation has an allowance of its own, the
   default's steps, counted here rather than charged to a control: the steps
   a control is charged are a request's, and are recorded as its work. *)
let beta_normalise_conversion tm =
  let remaining = ref Search_control.default.max_steps in
  let charge () =
    if !remaining = 0 then raise (Search_control.Resource_limit Search_control.step_budget_exhausted);
    decr remaining in
  match beta_normalise charge tm with Some th -> th | None -> reflexive tm

let conversion_rule (conv : conversion) th = equality_modus_ponens (conv (conclusion th)) th

let beta_rule th = conversion_rule beta_normalise_conversion th

let cut_hypothesis ath bth =
  if List.exists (fun hypothesis -> Work_budget.step (); alpha_equal (conclusion ath) hypothesis)
      (hypotheses bth) then
    equality_modus_ponens (deduction_antisymmetry ath bth) ath
  else bth

let instantiate_substitution (tmin, tyin) th = instantiate_theorem tmin (instantiate_type_variables tyin th)

let rec list_beta_conversion tm =
  match tm with
  | Application (Abstraction _, _, _) -> beta_conversion tm
  | Application (_, _, _) ->
      let th = operator_conversion list_beta_conversion tm in
      transitivity th (beta_conversion (right_side (conclusion th)))
  | Abstraction _ | Variable _ | Constant _ -> Refusal.refuse "list_beta_conversion: not an application of an abstraction"

let substitution_conversion eqs tm =
  if List.is_empty eqs then reflexive tm
  else
    let vs = List.map (fun th -> left_side (conclusion th)) eqs in
    let cong = List.fold_left application_congruence (reflexive (make_abstractions (vs, tm))) eqs in
    let l = list_beta_conversion (left_side (conclusion cong)) and r = list_beta_conversion (right_side (conclusion cong)) in
    transitivity (sym l) (transitivity cong r)

let substitution_rule eqs th = equality_modus_ponens (substitution_conversion eqs (conclusion th)) th

(** {2 Conversionals}

    Repeated conversions stop on alpha-equivalent results.  An optional
    request control shares cancellation and work limits; otherwise the
    default budget applies.  Recursive traversals charge a step at each
    level, so a cyclic or expanding rewrite system runs out of steps; a
    deep term is traversed however deep it is. *)

let all_conversion : conversion = reflexive

let no_conversion : conversion = fun _ -> Refusal.refuse "no_conversion"

let then_conversion (c1 : conversion) (c2 : conversion) : conversion =
 fun tm ->
  let th1 = c1 tm in
  transitivity th1 (c2 (right_side (conclusion th1)))

let orelse_conversion (c1 : conversion) (c2 : conversion) : conversion = fun tm -> try c1 tm with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> c2 tm

let first_conversion cs = List.fold_right orelse_conversion cs no_conversion

let every_conversion cs = List.fold_right then_conversion cs all_conversion

let try_conversion c = orelse_conversion c all_conversion

let changed_conversion (c : conversion) : conversion =
 fun tm ->
  let th = c tm in
  if alpha_equal (left_side (conclusion th)) (right_side (conclusion th)) then Refusal.refuse "changed_conversion" else th

(** Repeat only genuine changes, sharing the caller's cancellation and budget. *)
let repeat_with control c tm =
  let c = changed_conversion c in
  let rec loop proof current =
    Search_control.step control;
    match c current with
    | next -> loop (Changed (then_theorem proof next)) (right_side (conclusion next))
    | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> proof in
  loop Unchanged tm

let repeat_conversion ?control c tm = outcome_theorem tm (repeat_with (Search_control.resolve control) c tm)

(** One level of a traversal: an application or abstraction none of whose
    parts changed is no inference. *)
let subterm_traversal traverse tm =
  match tm with
  | Application (l, r, _) ->
      (* Right to left, as the arguments of the congruence were evaluated. *)
      let right = traverse r in
      let left = traverse l in
      application_outcome l r left right
  | Abstraction _ -> abstraction_traversal traverse tm
  | Variable _ | Constant _ -> Unchanged

let subterm_conversion (c : conversion) : conversion =
 fun tm -> outcome_theorem tm (subterm_traversal (fun part -> classify part (c part)) tm)

let then_traversal first second tm =
  match first tm with
  | Unchanged -> second tm
  | Changed th -> Changed (theorem_then th (second (right_side (conclusion th))))

(** A traversal's alternative, as {!orelse_conversion}: only the first
    conversion's failure selects the second. *)
let orelse_traversal (c : conversion) traverse tm =
  match c tm with
  | th -> classify tm th
  | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> traverse tm

let try_traversal traverse tm = try traverse tm with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> Unchanged

let depth_conversion ?control c tm =
  let control = Search_control.resolve control in
  let rec descend tm =
    Search_control.step control;
    then_traversal (subterm_traversal descend) (repeat_with control c) tm in
  outcome_theorem tm (descend tm)

let once_depth_conversion ?control c tm =
  let control = Search_control.resolve control in
  let rec descend tm =
    Search_control.step control;
    orelse_traversal c (subterm_traversal descend) tm in
  outcome_theorem tm (descend tm)

let redepth_conversion ?control c tm =
  let control = Search_control.resolve control in
  let c = changed_conversion c in
  let rec descend tm =
    Search_control.step control;
    then_traversal (subterm_traversal descend)
      (try_traversal (then_traversal (fun tm -> Changed (c tm)) descend)) tm in
  outcome_theorem tm (descend tm)

let top_depth_conversion ?control c tm =
  let control = Search_control.resolve control in
  let c = changed_conversion c in
  let rec descend tm =
    Search_control.step control;
    then_traversal (repeat_with control c)
      (then_traversal (subterm_traversal descend)
         (try_traversal (then_traversal (fun tm -> Changed (c tm)) descend))) tm in
  outcome_theorem tm (descend tm)

let left_operand_conversion c = operator_conversion (operand_conversion c)

let binary_operands_conversion c = then_conversion (left_operand_conversion c) (operand_conversion c)

let binder_conversion c = operand_conversion (abstraction_conversion c)
