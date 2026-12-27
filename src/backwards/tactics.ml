(** Goal-directed proof.

    A goal records its variable context, its assumptions, its conclusion,
    and the grade to which its proof is bounded.  A tactic that brings in a
    theorem or a witness whose grade exceeds that bound fails at once, so a
    classical lemma is rejected when it is used in a constructive proof, not
    after the proof is finished.  Tactics are not trusted: justifications
    produce theorems only through the kernel, and {!prove} and {!finalise}
    check the final theorem against the goal. *)

[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic
open Matching
open Dictionary_matching
open Rewrite

type goal = { ctx : term list; asl : (string * thm) list; ambient : (string * thm) list; w : term; bound : World.t }

let goal_scope goal =
  List.filter_map (fun v ->
      match destruct_variable v with
      | named -> Some named
      | exception Refusal.Refused _ -> None) goal.ctx

let compare_goal g h =
  let fact (label, th) (label', th') =
    match String.compare label label' with 0 -> compare_thm th th' | c -> c in
  (* Obligations of one goal share its fact lists. *)
  let facts left right = if left == right then 0 else List.compare fact left right in
  if g == h then 0 else
  match alpha_compare g.w h.w with
  | 0 -> (match facts g.asl h.asl with
      | 0 -> (match facts g.ambient h.ambient with
          | 0 -> (match List.compare alpha_compare g.ctx h.ctx with
              | 0 -> World.compare g.bound h.bound | c -> c)
          | c -> c)
      | c -> c)
  | c -> c

type justification = thm list -> thm

type goalstate = goal list * justification

type tactic = goal -> goalstate

type thm_tactic = thm -> tactic

(** Fail unless a grade is within the goal's bound, refusing for grade. *)
let admit_grade what g gr =
  if not (World.leq gr g.bound) then
    Refusal.refuse_as Grade_exceeded
      (Printf.sprintf "%s: grade %s exceeds the goal's grade %s" what (World_name.name gr)
         (World_name.name g.bound))

(** A theorem's grade joined with the support of its statement and context:
    everything a proof that uses it comes to depend on. *)
let support th =
  List.fold_left (fun gr tm -> World.join gr (term_support tm)) (grade th) (conclusion th :: context th @ hypotheses th)

(** Fail unless a theorem's grade is within the goal's bound. *)
let admit what g th = admit_grade what g (support th)

(** Whether a proof in this goal may rest on [h]: it is what one of the goal's
    facts states, or what one of them rests on. A premise rewritten by [simp]
    states its new form and rests on the original, which the enclosing proof
    discharges. *)
let available_hypothesis g h =
  (* The facts' conclusions are tried before their hypotheses, and the two
     fact lists are read in place rather than appended for each hypothesis. *)
  let concludes (_, a) = alpha_equal h (conclusion a) in
  let assumes (_, a) = List.exists (alpha_equal h) (hypotheses a) in
  List.exists concludes g.asl || List.exists concludes g.ambient
  || List.exists assumes g.asl || List.exists assumes g.ambient

(** Fail unless a theorem's variables are all the goal's. *)
let within_context what g th =
  if not (List.for_all (fun v -> term_member v g.ctx) (context th)) then
    Refusal.refuse (what ^ ": variables outside the goal's context")

(** Fail unless a theorem is within the goal's grade and its variables are
    the goal's. Its hypotheses are not checked: a theorem-tactic is given the
    antecedent that {!disch_then} assumes, which the enclosing justification
    discharges, and no proof in the goal rests on it yet. *)
let within_goal what g th =
  admit what g th;
  within_context what g th

(** Check that a theorem uses only facts and variables available here. *)
let applicable what g th =
  admit what g th;
  if not (List.for_all (available_hypothesis g) (hypotheses th)) then
    Refusal.refuse (what ^ ": unexpected hypotheses");
  within_context what g th

(** A variant of [v] whose name no variable of [avoid] has, whatever its
    type. The kernel tells variables apart by name and type together, but a
    reader cannot see two variables that share a name, so a goal never
    introduces one. *)
let readable_variant avoid v =
  let _, ty = destruct_variable v in
  variant (List.filter_map (fun u ->
      Work_budget.step ();
      if is_variable u then Some (make_variable (fst (destruct_variable u), ty)) else None) avoid) v

(* The free variables of a goal's assumptions, sorted without duplicates.
   A goal in a locale context carries every fact of the locale, and every
   binder introduction asks for these variables. The obligations a split or
   an introduction leaves share their assumption lists or extend them at the
   front, so the sets of this domain's most recent lists are kept, found by
   physical identity, and a list is merged from its facts' cached sets only
   down to a kept tail. *)
let assumption_frees_cache = Domain.DLS.new_key (fun () -> ref [])

(* The kept lists hold a finished proof's goals: an idle domain lets them go. *)
let () = Domain_cache.register (fun () -> Domain.DLS.set assumption_frees_cache (ref []))

let maximum_cached_assumption_lists = 8

let assumption_frees asl =
  let cache = Domain.DLS.get assumption_frees_cache in
  (* Each set with the work of computing it, which a later use of it charges
     again ({!Work_budget.measured}), so the work charged is that of
     computing it from nothing, whatever the cache holds. *)
  let rec frees asl =
    match List.find_opt (fun (cached, _, _) -> cached == asl) !cache with
    | Some (_, set, cost) -> Work_budget.charge cost; set
    | None ->
        match asl with
        | [] -> []
        | (_, th) :: rest -> Work_budget.step (); context_union (free_set (conclusion th)) (frees rest) in
  let set, cost = Work_budget.measured (fun () -> frees asl) in
  (match !cache with
   | (cached, _, _) :: _ when cached == asl -> ()
   | entries -> cache := (asl, set, cost) :: List.filteri (fun index _ -> index < maximum_cached_assumption_lists - 1) entries);
  set

(** The variables a goal already uses: its context and the free variables of
    its assumptions and conclusion, a variable possibly listed more than once. *)
let goal_frees g = g.ctx @ assumption_frees g.asl @ free_variables g.w

let goal_hypotheses g = List.concat_map (fun (_, th) -> hypotheses th) (g.asl @ g.ambient)

(** The theorem of a single-subgoal justification. *)
let one_just = function
  | [ th ] -> th
  | _ -> Internal_error.violated "a justification expecting one theorem received another number"

(** {2 Tacticals} *)

let all_tac : tactic = fun g -> ([ g ], one_just)

let no_tac : tactic = fun _ -> Refusal.refuse "no_tac"

(** Split a list after its first [n] elements. *)
let split_at n l =
  let rec split n prefix = function
    | rest when n = 0 -> List.rev prefix, rest
    | x :: xs -> Work_budget.step (); split (n - 1) (x :: prefix) xs
    | [] -> Internal_error.violated "a composed justification received too few theorems" in
  split n [] l

(** Apply a list of tactics to the goals of a state, one each. *)
let apply_each (tacs : tactic list) ((gls, just) : goalstate) : goalstate =
  let rec same_length left right = match left, right with
    | [], [] -> true
    | _ :: left, _ :: right -> Work_budget.step (); same_length left right
    | _ -> false in
  if not (same_length tacs gls) then Refusal.refuse "thenl: wrong number of tactics"
  else
    let results = List.map2 (fun tac g -> Work_budget.step (); tac g) tacs gls in
    List.iter (fun (goals, _) -> List.iter (fun _ -> Work_budget.step ()) goals) results;
    let gls' = List.concat_map fst results in
    let just' ths =
      let rec partition pending results ths =
        match results with
        | [] -> pending
        | (gl, j) :: rest ->
            Work_budget.step ();
            let mine, others = split_at (List.length gl) ths in
            partition ((j, mine) :: pending) rest others in
      let rec assemble proofs = function
        | [] -> proofs
        | (j, mine) :: rest ->
            Work_budget.step ();
            assemble (j mine :: proofs) rest in
      just (assemble [] (partition [] results ths))
    in
    (gls', just')

let then_ (t1 : tactic) (t2 : tactic) : tactic =
 fun g ->
  let ((gls, _) as state) = t1 g in
  apply_each (List.map (fun _ -> Work_budget.step (); t2) gls) state

let thenl (t1 : tactic) (tacs : tactic list) : tactic = fun g -> apply_each tacs (t1 g)

(* A combinator that tries something else recovers from a refusal of the
   step, never from a fault ({!Refusal.Fault}), for which nothing stands in. *)
let orelse (t1 : tactic) (t2 : tactic) : tactic = fun g -> try t1 g with Refusal.Refused {origin = Kernel_condition | Grade_exceeded | Not_applicable; _} -> t2 g

let ( >> ) = then_

let ( >>> ) = thenl

let ( <|> ) = orelse

let try_ t = orelse t all_tac

(** Whether a tactic left every part of the goal as it found it. Labels
    matter because a subsequent method may cite a local fact by name. *)
let unmoved g g' =
  let facts_equal a b = a == b || List.equal (fun (name, th) (name', th') ->
      String.equal name name' && compare_thm th th' = 0) a b in
  alpha_equal g.w g'.w
  && List.equal alpha_equal g.ctx g'.ctx
  && facts_equal g.asl g'.asl
  && facts_equal g.ambient g'.ambient
  && World.compare g.bound g'.bound = 0

let changed (t : tactic) : tactic =
 fun g ->
  match t g with
  | [ g' ], _ when unmoved g g' -> Refusal.refuse "changed: the goal is unchanged"
  | state -> state

(* A postorder description of the repeated tactic's justifications.  Keeping
   it separate from the traversal avoids using the OCaml stack both while a
   tactic is repeated and when its eventual proof is assembled. *)
type repetition =
  | Repetition_leaf
  | Repetition_node of justification * (repetition * int) list

type repetition_task =
  | Repeat_goal of goal
  | Finish_repetition of justification * int

type repetition_proof_task =
  | Prove_repetition of repetition * thm list
  | Finish_repetition_proof of justification * int

let repeat t g =
  let rec take n acc = function
    | rest when n = 0 -> acc, rest
    | x :: rest -> Work_budget.step (); take (n - 1) (x :: acc) rest
    | [] -> Internal_error.violated "a composed justification received too few theorems" in
  let rec build tasks trees goals = match tasks with
    | [] ->
        (match trees with
         | [tree, _] -> List.rev goals, tree
         | _ -> Internal_error.violated "repeat: invalid justification tree")
    | Repeat_goal goal :: rest ->
        Work_budget.step ();
        (match t goal with
         | children, justify ->
             let rec collect count pending = function
               | [] -> count, pending
               | child :: children ->
                   Work_budget.step ();
                   collect (count + 1) (Repeat_goal child :: pending) children in
             let count, pending = collect 0 [] children in
             let rec schedule pending tasks = match pending with
               | [] -> tasks
               | task :: pending -> Work_budget.step (); schedule pending (task :: tasks) in
             build (schedule pending (Finish_repetition (justify, count) :: rest)) trees goals
         | exception Refusal.Refused {origin = Kernel_condition | Grade_exceeded | Not_applicable; _} -> build rest ((Repetition_leaf, 1) :: trees) (goal :: goals))
    | Finish_repetition (justify, count) :: rest ->
        Work_budget.step ();
        let children, trees = take count [] trees in
        let leaves = List.fold_left (fun n (_, leaves) -> Work_budget.step (); n + leaves) 0 children in
        build rest ((Repetition_node (justify, children), leaves) :: trees) goals in
  let goals, tree = build [Repeat_goal g] [] [] in
  let justify ths =
    let rec take_proofs n acc = function
      | rest when n = 0 -> acc, rest
      | x :: rest -> Work_budget.step (); take_proofs (n - 1) (x :: acc) rest
      | [] -> Internal_error.violated "a composed justification received too few theorems" in
    let rec evaluate tasks values =
      Work_budget.step ();
      match tasks with
      | [] ->
          (match values with
           | [th] -> th
           | _ -> Internal_error.violated "repeat: invalid justification result")
      | Prove_repetition (Repetition_leaf, ths) :: rest -> evaluate rest (one_just ths :: values)
      | Prove_repetition (Repetition_node (justify, children), ths) :: rest ->
          (* Keep the original number: [children] is exhausted by [schedule]. *)
          let count = List.length children in
          let rec schedule children ths pending = match children with
            (* [apply_each] assembles child proofs right to left. *)
            | [] -> List.rev_append (List.rev pending) (Finish_repetition_proof (justify, count) :: rest)
            | (child, count) :: children ->
                Work_budget.step ();
                let ths', ths = take_proofs count [] ths in
                schedule children ths (Prove_repetition (child, List.rev ths') :: pending) in
          evaluate (schedule children ths []) values
      | Finish_repetition_proof (justify, count) :: rest ->
          let children, values = take_proofs count [] values in
          evaluate rest (justify (List.rev children) :: values) in
    evaluate [Prove_repetition (tree, ths)] [] in
  goals, justify

let every tacs goal =
  List.fold_left (fun ((goals, _) as state) tac ->
      Work_budget.step ();
      apply_each (List.map (fun _ -> Work_budget.step (); tac) goals) state)
    (all_tac goal) tacs

let first tacs goal =
  let rec choose = function
    | [] -> no_tac goal
    | tac :: rest ->
        Work_budget.step ();
        match tac goal with
        | state -> state
        | exception Refusal.Refused {origin = Kernel_condition | Grade_exceeded | Not_applicable; _} -> choose rest in
  choose tacs

let map_every f l = every (List.map (fun value -> Work_budget.step (); f value) l)

(** {2 Basic tactics} *)

(* The conclusion is compared first: it is cheap, and refinement tries a
   theorem against every pending obligation, most of which it does not prove. *)
let accept_as operation : thm_tactic =
 fun th g ->
  let proves = alpha_equal (conclusion th) g.w in
  if not (proves || eta_equal (conclusion th) g.w) then Refusal.refuse (operation ^ ": the theorem does not prove the goal");
  applicable operation g th;
  if proves then ([], fun _ -> th) else ([], fun _ -> eta_bridge g.w th)

let accept_tac = accept_as "accept_tac"

(** {!conv_tac} reporting its refusals as failures of [operation]. *)
let conv_as operation (conv : conversion) : tactic =
 fun g ->
  let th = conv g.w in
  applicable operation g th;
  if not (alpha_equal (left_side (conclusion th)) g.w) then Refusal.refuse (operation ^ ": the conversion does not rewrite the goal");
  let w' = right_side (conclusion th) in
  if alpha_equal w' truth_term then ([], fun _ -> equality_modus_ponens (sym th) truth)
  else ([ { g with w = w' } ], fun ths -> equality_modus_ponens (sym th) (one_just ths))

let conv_tac conv = conv_as "conv_tac" conv

let beta_tac = conv_tac beta_normalise_conversion

let rewrite_tac ?control ths = conv_as "rewrite" (rewrite_conversion ?control ths)

(** Substitute equations once along each path, without revisiting expansions. *)
let subst_tac ?control theorems =
  conv_as "subst" (every_conversion (List.map (fun theorem -> once_depth_conversion ?control (top_rewrite_conversion theorem)) theorems))

let pure_rewrite_tac ?control ths = conv_as "rewrite" (pure_rewrite_conversion ?control ths)

let asm_rewrite_tac ?control ths =
  let rewriting = rewrite_conversion_from ?control ths in
  fun g -> conv_as "rewrite" (rewriting (List.map snd g.asl)) g

let refl_tac : tactic =
 fun g ->
  let l, r = match as_equation g.w with Some shape -> shape | None -> Refusal.refuse "refl: the goal is not an equation" in
  if alpha_equal l r then accept_as "refl" (alpha l r) g
  else Refusal.refuse "refl: the two sides of the equation are not the same"

(** Function extensionality, reducing [f = g] to [∀x. f x = g x]. *)
let fun_ext_tac (g : goal) =
  let left, right = destruct_equation g.w in
  let dom, _ = destruct_function_type (type_of left) in
  let x = readable_variant (goal_frees g) (make_variable ("x", dom)) in
  let w = make_forall (x, make_equation (make_application (left, x), make_application (right, x))) in
  ([{g with w}], fun ths ->
    let equality = abstraction_congruence x (Logic.specialise x (one_just ths)) in
    transitivity (Conversion.sym (Schemas.eta left)) (transitivity equality (Schemas.eta right)))

(** Instantiate a checked induction principle at the goal's predicate. *)
let induction_tac principle (g : goal) =
  let variable, body = destruct_forall g.w in
  let theorem = try beta_rule (specialise_matching (make_abstraction (variable, body)) principle)
    with Refusal.Refused _ -> Refusal.refuse "induct: the principle's predicate cannot be instantiated at this goal" in
  admit "induct" g theorem;
  let premise, conclusion = destruct_implication (conclusion theorem) in
  if not (alpha_equal conclusion g.w) then Refusal.refuse "induct: the principle does not conclude the goal";
  ([{g with w = premise}], fun proofs -> modus_ponens theorem (one_just proofs))

(** Generalisation is a derived implication/quantifier transformation. Its
    reconstruction specialises every parameter and supplies the actual local
    proofs that were reverted. The goal's premises are all reverted, as
    Isabelle inserts the facts chained into an induction; an ambient fact
    that speaks of a generalised variable speaks of the value before the
    induction, so it is set aside in the subgoals rather than reverted. *)
let induct_on ?(arbitrary = []) names tactic (g : goal) =
  let variables, body = strip_forall g.w in
  let _, renamed = List.fold_left (fun (avoid, result) variable ->
      let fresh = readable_variant avoid variable in fresh :: avoid, (fresh, to_variable variable) :: result)
      (goal_frees g, []) variables in
  let renamed = List.rev renamed in
  let body = substitute renamed body in
  let parameters = List.map fst renamed in
  let resolve name =
    match List.find_opt (fun (_, v) -> v.var_name = name) renamed with
    | Some (v, _) -> v
    | None -> (match List.find_opt (fun v -> fst (destruct_variable v) = name) g.ctx with
        | Some v -> v | None -> Refusal.refuse ("induct: no parameter named " ^ name)) in
  let variables = List.map resolve names and arbitrary = List.map resolve arbitrary in
  let selected = variables @ arbitrary in
  if List.length selected <> List.length (List.sort_uniq alpha_compare selected) then
    Refusal.refuse "induct: the induction and arbitrary parameters must be distinct";
  let ordered = selected @ List.filter (fun v -> not (term_member v selected)) parameters in
  let _, dependent = List.fold_left (fun (seen, facts) (_, th) ->
      if Term_set.mem (conclusion th) seen then seen, facts else Term_set.add (conclusion th) seen, th :: facts)
      (Term_set.empty, []) g.asl in
  let dependent = List.rev dependent in
  let ambient = List.filter (fun (_, th) ->
      let free = free_variables_of_list (conclusion th :: hypotheses th) in
      not (List.exists (fun v -> term_member v free) ordered)) g.ambient in
  let body = List.fold_right (fun th body -> make_implication (conclusion th, body)) dependent body in
  (* Retain ambient variables even when unused: their types may be empty. *)
  let generalised = {g with asl = []; ambient; w = make_iterated_forall (ordered, body)} in
  let goals, justify = tactic generalised in
  goals, (fun proofs ->
      let theorem = Logic.specialise_list ordered (justify proofs) in
      let theorem = List.fold_left Logic.modus_ponens theorem dependent in
      Logic.generalise_list parameters theorem)

let conj_tac : tactic =
 fun g ->
  let l, r = destruct_conjunction g.w in
  ( [ { g with w = l }; { g with w = r } ],
    function [ a; b ] -> conj a b | _ -> Internal_error.violated "conj_tac: a justification received other than two theorems" )

let disj1_tac : tactic =
 fun g ->
  let l, r = destruct_disjunction g.w in
  ([ { g with w = l } ], fun ths -> left_disjunction (one_just ths) r)

let disj2_tac : tactic =
 fun g ->
  let l, r = destruct_disjunction g.w in
  ([ { g with w = r } ], fun ths -> right_disjunction l (one_just ths))

let eq_tac : tactic =
 fun g ->
  let l, r = destruct_equation g.w in
  ( [ { g with w = make_implication (l, r) }; { g with w = make_implication (r, l) } ],
    function [ a; b ] -> implication_antisymmetry_rule a b | _ -> Internal_error.violated "eq_tac: a justification received other than two theorems" )

(* Introduce the bound variable [x] of the goal as [x'], which the caller has
   checked is fresh and of the same type. *)
let introduce x' x body g =
  ( [ { g with ctx = context_union g.ctx [ x' ]; w = substitute [ (x', to_variable x) ] body } ],
    fun ths -> generalise x' (one_just ths) )

let x_gen_tac x' : tactic =
 fun g ->
  let x, body = destruct_forall g.w in
  if not (type_equal (snd (destruct_variable x)) (snd (destruct_variable x'))) then Refusal.refuse "x_gen_tac: wrong type"
  else if term_member x' (goal_frees g) then Refusal.refuse "x_gen_tac: variable is not fresh"
  else introduce x' x body g

let rename_tac x x' : tactic =
 fun g ->
  if not (type_equal (type_of x) (type_of x')) then Refusal.refuse "rename_tac: wrong type"
  else if not (term_member x g.ctx) then Refusal.refuse "rename_tac: the variable is not fixed in the goal"
  else if term_member x' (goal_frees g @ free_variables_of_list (List.concat_map (fun (_, th) -> conclusion th :: hypotheses th) g.ambient)) then
    Refusal.refuse "rename_tac: variable is not fresh"
  else
    let renamed th = Conversion.instantiate_theorem [ (x', to_variable x) ] th in
    let relabel = List.map (fun (label, th) -> (label, renamed th)) in
    ( [ { g with ctx = List.map (fun v -> if alpha_equal v x then x' else v) g.ctx; asl = relabel g.asl; ambient = relabel g.ambient;
          w = substitute [ (x', to_variable x) ] g.w } ],
      fun ths -> Conversion.instantiate_theorem [ (x, to_variable x') ] (one_just ths) )

(* A readable variant of the bound variable avoids every variable of the
   goal and keeps its type, so it needs no second freshness check. *)
let gen_tac : tactic =
 fun g ->
  let x, body = destruct_forall g.w in
  introduce (readable_variant (goal_frees g) x) x body g

let label_tac s : thm_tactic =
 fun th g ->
  admit "label_tac" g th;
  ( [ { g with asl = (s, th) :: g.asl; ctx = context_union g.ctx (free_set (conclusion th)) } ],
    fun ths -> cut_hypothesis th (one_just ths) )

(* Label in the same order and discharge in its reverse. Without any
   hypotheses, all remaining cuts are identities. *)
let labels_tac labels =
  let cuts = List.rev_map snd labels in
  fun g ->
    let asl, ctx = List.fold_left (fun (asl, ctx) (label, theorem) ->
        Work_budget.step ();
        admit "label_tac" g theorem;
        (label, theorem) :: asl, context_union ctx (free_set (conclusion theorem)))
        (g.asl, g.ctx) labels in
    let justify proofs =
      let rec discharge theorem pending = match pending with
        | [] -> theorem
        | _ when hypotheses theorem = [] -> theorem
        | fact :: rest ->
            Work_budget.step ();
            discharge (cut_hypothesis fact theorem) rest in
      discharge (one_just proofs) cuts in
    [{g with ctx; asl}], justify

let assume_tac = label_tac ""

let disch_then (ttac : thm_tactic) : tactic =
 fun g ->
  match (as_negation g.w) with
  | Some a ->
      let gls, j = ttac (assumption a) { g with w = falsity_term } in
      (gls, fun ths -> not_intro (discharge a (j ths)))
  | None ->
      let a, c = destruct_implication g.w in
      let gls, j = ttac (assumption a) { g with w = c } in
      (gls, fun ths -> discharge a (j ths))

let disch_tac = disch_then assume_tac

let undisch_tac tm : tactic =
 fun g ->
  match List.partition (fun (_, th) -> alpha_equal (conclusion th) tm) g.asl with
  | (_, th) :: _, rest -> ([ { g with asl = rest; w = make_implication (tm, g.w) } ], fun ths -> modus_ponens (one_just ths) th)
  | [], _ -> Refusal.refuse "undisch_tac: no such assumption"

let mp_tac : thm_tactic =
 fun th g ->
  within_goal "mp_tac" g th;
  ([ { g with w = make_implication (conclusion th, g.w) } ], fun ths -> modus_ponens (one_just ths) th)

let exists_tac t : tactic =
 fun g ->
  let x, body = destruct_exists g.w in
  admit_grade "exists_tac" g (term_support t);
  if not (free_variables_within g.ctx t) then
    Refusal.refuse "exists_tac: the witness is not over the goal's context"
  else ([ { g with w = substitute [ (t, to_variable x) ] body } ], fun ths -> exists g.w t (one_just ths))

let unique_tac : tactic =
 fun g ->
  let x, body = destruct_unique_exists g.w in
  let y = readable_variant (x :: goal_frees g) x in
  let other = substitute [y, to_variable x] body in
  let uniqueness = make_iterated_forall ([x; y], make_implication (make_conjunction (body, other), make_equation (x, y))) in
  ([{g with w = make_exists (x, body)}; {g with w = uniqueness}], function
    | [existence; uniqueness] -> uexists_intro existence uniqueness
    | _ -> Internal_error.violated "unique_tac: a justification received other than existence and uniqueness proofs")

let x_choose_tac x' : thm_tactic =
 fun th g ->
  within_goal "x_choose_tac" g th;
  let x, body = destruct_exists (conclusion th) in
  if term_member x' (goal_frees g) then Refusal.refuse "x_choose_tac: variable is not fresh"
  else
    let pat = assumption (substitute [ (x', to_variable x) ] body) in
    ( [ { g with ctx = context_union g.ctx [ x' ]; asl = ("", pat) :: g.asl } ],
      fun ths -> choose x' th (one_just ths) )

let choose_tac : thm_tactic =
 fun th g ->
  let x, _ = destruct_exists (conclusion th) in
  x_choose_tac (readable_variant (goal_frees g) x) th g

let disj_cases_tac : thm_tactic =
 fun th g ->
  within_goal "disj_cases_tac" g th;
  let l, r = destruct_disjunction (conclusion th) in
  ( [ { g with asl = ("", assumption l) :: g.asl }; { g with asl = ("", assumption r) :: g.asl } ],
    function [ a; b ] -> disj_cases th a b | _ -> Internal_error.violated "disj_cases_tac: a justification received other than two theorems" )

let contr_tac : thm_tactic =
 fun th g ->
  within_goal "contr_tac" g th;
  if alpha_equal (conclusion th) falsity_term then ([], fun _ -> contradiction g.w th) else Refusal.refuse "contr_tac"

let match_mp_tac : thm_tactic =
 fun th g ->
  admit "match_mp_tac" g th;
  let vs, sth = specialise_all_variables (goal_frees g) th in
  let _, con = destruct_implication (conclusion sth) in
  let tmi, tyi = term_match ~fixed:(hypothesis_types th) (free_variables_of_list (hypotheses th)) con g.w in
  let instance = instantiate_substitution (tmi, tyi) sth in
  let instance =
    let ant, con = destruct_implication (conclusion instance) in
    if alpha_equal con g.w then instance else eta_bridge (make_implication (ant, g.w)) instance in
  admit "match_mp_tac" g instance;
  let ant' = fst (destruct_implication (conclusion instance)) in
  let leftover =
    List.filter (fun v -> is_free_in v ant') (List.map (instantiate tyi) vs)
    |> List.filter (fun v -> not (replaces tmi v))
  in
  let subgoal = List.fold_right (fun v b -> make_exists (v, b)) leftover ant' in
  let rec elim vs th =
    match vs with
    | [] -> modus_ponens instance th
    | v :: rest -> choose v th (elim rest (assumption (snd (destruct_exists (conclusion th)))))
  in
  ([ { g with w = subgoal } ], fun ths -> elim leftover (one_just ths))

let rec strip_assume_tac : thm_tactic =
 fun th g ->
  let c = conclusion th in
  if is_conjunction c then (strip_assume_tac (left_conjunct th) >> strip_assume_tac (right_conjunct th)) g
  else if is_disjunction c then (disj_cases_tac th >> first_assum_pop strip_assume_tac) g
  else
    match connective c with
    | Exists _ -> (choose_tac th >> first_assum_pop strip_assume_tac) g
    | Truth | Falsity | Conj _ | Disj _ | Imp _ | Neg _ | Eq _ | Forall _ | Uexists _ | Other -> assume_tac th g

(** Remove the most recent assumption and apply a theorem-tactic to it. *)
and first_assum_pop ttac g =
  match g.asl with (_, th) :: rest -> ttac th { g with asl = rest } | [] -> Refusal.refuse "no assumptions"

let pop_assum ttac = first_assum_pop ttac

let first_assum ttac g =
  let rec choose = function
    | [] -> no_tac g
    | (_, th) :: rest ->
        Work_budget.step ();
        match ttac th g with
        | state -> state
        | exception Refusal.Refused {origin = Kernel_condition | Grade_exceeded | Not_applicable; _} -> choose rest in
  choose g.asl

(** {2 Working with the assumptions} *)

let first_x_assum (ttac : thm_tactic) : tactic =
 fun g ->
  (* The assumption goes from the subgoals the step leaves, not from the goal
     the step is given: a theorem-tactic that checks a theorem's hypotheses
     against the goal would otherwise refuse the very assumption it was
     handed. *)
  let drop th (gls, just) =
    (List.map (fun g' ->
         Work_budget.step ();
         { g' with asl = List.filter (fun (_, b) -> Work_budget.step (); b != th) g'.asl }) gls, just)
  in
  let rec go = function
    | [] -> Refusal.refuse "first_x_assum: no assumption applies"
    | (_, th) :: rest ->
        Work_budget.step ();
        match ttac th g with
        | state -> drop th state
        | exception Refusal.Refused {origin = Kernel_condition | Grade_exceeded | Not_applicable; _} -> go rest
  in
  go g.asl

let assumption_theorems g =
  List.map (fun (_, th) -> Work_budget.step (); th) g.asl

let assum_list (f : thm list -> tactic) : tactic = fun g -> f (assumption_theorems g) g

let subgoal_then tm (ttac : thm_tactic) : tactic =
 fun g ->
  if not (free_variables_within g.ctx tm) then
    Refusal.refuse "subgoal_then: the proposition is not over the goal's context";
  let th = assumption tm in
  admit "subgoal_then" g th;
  (* The lemma is assumed in the second goal as well as handed to the
     theorem-tactic.  Without that, a tactic that checks a theorem's
     hypotheses against the goal — {!accept_tac}, {!conv_tac} — would refuse
     it, since until the first subgoal is proved the lemma is a hypothesis
     the goal does not list. *)
  let gls, just = ttac th { g with asl = ("", th) :: g.asl } in
  ( { g with w = tm } :: gls,
    function
    | lemma :: ths -> cut_hypothesis lemma (just ths)
    | [] -> Internal_error.violated "a lemma's justification received no theorems" )

let strip_tac = gen_tac <|> conj_tac <|> disch_then strip_assume_tac

(** {2 Running tactics} *)

let mk_goal ~bound ?(ctx = []) w =
  { ctx = variable_set (ctx @ free_variables w); asl = []; ambient = []; w; bound }

(** Check a finished proof against its goal: conclusion, hypotheses available
    from the goal's facts (premises or ambient facts, which a method may cite,
    and what those rest on), context within the goal's, and grade within the
    bound. *)
type finalisation_failure = Wrong_conclusion | Unexpected_hypotheses | Variables_outside_context | Excessive_grade

let explain_finalisation_failure = function
  | Wrong_conclusion -> "proof: the proof has the wrong conclusion"
  | Unexpected_hypotheses -> "proof: the proof has unexpected hypotheses"
  | Variables_outside_context -> "proof: the proof uses variables outside the goal's context"
  | Excessive_grade -> "proof: the proof exceeds the goal's grade"

let finalisation_failure g th =
  if not (alpha_equal (conclusion th) g.w) then Some Wrong_conclusion
  else if not (List.for_all (available_hypothesis g) (hypotheses th)) then
    Some Unexpected_hypotheses
  else if not (List.for_all (fun v -> term_member v g.ctx) (context th)) then
    Some Variables_outside_context
  else if not (World.leq (grade th) g.bound) then
    Some Excessive_grade
  else None

let finalise g th =
  match finalisation_failure g th with
  | None -> th
  | Some Excessive_grade -> Refusal.refuse_as Grade_exceeded (explain_finalisation_failure Excessive_grade)
  | Some (Wrong_conclusion | Unexpected_hypotheses | Variables_outside_context as failure) ->
      Refusal.refuse (explain_finalisation_failure failure)

let joined_grade theorems =
  List.fold_left (fun bound theorem -> World.join bound (grade theorem)) World.intuitionistic theorems

let prove ~bound ?ctx w tac =
  let g = mk_goal ~bound ?ctx w in
  match tac g with
  | [], just -> finalise g (just [])
  | _ -> Refusal.refuse "proof: unsolved goals"
