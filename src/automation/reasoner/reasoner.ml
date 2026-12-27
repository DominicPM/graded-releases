[@@@warning "+4"]

(** The classical reasoner: safe steps, search, and the tactics that combine
    them with simplification.

    Two invariants hold throughout, and the module depends on both.

    A refusal raised while a step is being {e offered} ({!Refusal.Refused}) means the step does not apply, and the search
    moves on; that is the only thing {!attempt} catches.  A grade above the goal's bound arrives this way, which is what
    lets the ladder fall back on its intuitionistic part under a constructive
    bound instead of failing outright.  Anything that is a mistake in this
    code raises [Invalid_argument] instead, which {!attempt} does not catch.

    A justification that fails is a bug and must be seen.  The searches here
    build their theorems as they close goals, so every justification they
    run goes through {!Search.reconstruct}, which turns the kernel's
    refusal into {!Internal_error.Violated}: no {!attempt}, and no tactic
    alternative, mistakes it for a step that does not apply or a search
    that found nothing.  The engines this module falls back on keep the
    same discipline. *)

open Kernel
open Syntax
open Conversion
open Logic
open Tactics

(** {2 Tracing and limits} *)

type bound = Steps | Nodes

type limits = { safe_steps : int; search_nodes : int; stated : bound list }

let default_limits = {safe_steps = 200; search_nodes = 2000; stated = []}

(** A search of {!auto} or {!force} that counts the bounds [counts] is tried
    only if the source stated none or it counts one of those stated: a bound
    given is a bound on the whole method, and a search that cannot count it,
    as the intuitionistic and tableau searches count neither [steps] nor
    [nodes], is left out rather than run past it. *)
let keeps limits counts (stage : tactic) : tactic =
  if List.is_empty limits.stated || List.exists (fun bound -> List.mem bound counts) limits.stated then stage
  else fun _ -> Refusal.refuse "this search counts none of the method's stated bounds"

(** An engine's own limit reached: the search gives up.  It is not a
    refusal, so that nothing inside the search mistakes it for a step that
    does not apply, and it becomes one at the tactic's boundary, under the
    tactic's name, so that an alternative is tried.  The request's shared
    budget and cancellation are {!Search_control}'s and are not this. *)
exception Gave_up of string

let validate limits depth =
  if limits.safe_steps < 1 || limits.search_nodes < 1 || depth < 0 then
    invalid_arg "reasoner limits must be positive and depth nonnegative"

let report control fmt = Printf.ksprintf (Search_control.report control ~engine:"reasoner") fmt

let show tm = Trace_printing.term tm

(** Run a tactic in a {!Proof_trace} span showing its goal, when traced. *)
let traced kind label (t : tactic) : tactic =
 fun g -> if Proof_trace.on () then Proof_trace.span kind label ~detail:(fun () -> show g.w) (fun () -> t g) else t g

(** {2 Small helpers} *)

let rec split_at n l =
  if n = 0 then ([], l)
  else match l with x :: xs -> let a, b = split_at (n - 1) xs in (x :: a, b) | [] -> invalid_arg "split_at"

(** Offer a tactic as a step.  An ordinary failure — a rule that does not
    match, or one the goal's bound refuses — means it does not apply; a
    procedure's fault passes on. *)
let attempt (t : tactic) (g : goal) : goalstate option =
  match t g with state -> Some state | exception Refusal.Refused {origin = Kernel_condition | Grade_exceeded | Not_applicable; _} -> None

(** {2 Witnesses by unification}

    An existential goal [∃xs. P1 ∧ ... ∧ Pn] is often settled by what is
    already known: some [Pi] is an assumption, an instance of reflexivity,
    or the conclusion of an introduction rule, once the [xs] are chosen to
    make it so.  The search has no metavariables of its own, so here the
    [xs] stand as metavariables for as long as it takes to unify the
    conjuncts with those candidates, and each complete choice this finds is
    offered as a witness. *)

(** At most this many choices of witnesses are found for one goal. *)
let witness_limit = 4

(** The choices of witnesses for an existential goal that unify its
    conjuncts with the assumptions, with reflexivity, and with [rules]. *)
let witness_choices ?inhabitant control rules g =
  match strip_exists g.w with
  | [], _ -> []
  | xs, body ->
      List.map snd (Rules.witnesses ~step:(fun () -> Search_control.step control) ~limit:witness_limit ~rules ?inhabitant g xs
                      (strip_conjunctions body))

let exists_tacs ws = List.fold_left (fun t w -> then_ t (exists_tac w)) all_tac ws

(** Close an existential goal with a witness that makes every conjunct an
    assumption or an instance of reflexivity.  Nothing is left to prove, so
    nothing can be lost, and this is a safe step. *)
let witness_close control : tactic =
 fun g ->
  let closes ws =
    match (exists_tacs ws >> repeat conj_tac >> (first_assum accept_tac <|> refl_tac)) g with
    | ([], _) as state -> Some state
    | _ -> None
    | exception Refusal.Refused _ -> None in
  match List.find_map closes (witness_choices control (fun _ -> []) g) with
  | Some state -> state
  | None -> Refusal.refuse "reasoner: no witness closes the goal"

(** The witnesses an existential goal may be given, each a step that may
    lose a proof: its conjuncts may also be settled through [rs]'s
    introduction rules, and a variable none of them constrains, as in
    [∃n : ℕ. ⊤], is given an inhabitant of its type. *)
let witness_states control rs g : goalstate list =
  let rules g = List.map Rules.thm_of (Rules.intro_candidates rs g) in
  List.filter_map (fun ws -> attempt (exists_tacs ws) g)
    (witness_choices ~inhabitant:(Rules.inhabitant rs g) control rules g)

(** {2 Taking an assumption apart}

    Each of these removes the assumption it used, which is what makes the
    safe steps terminate: what replaces it is strictly smaller. *)

let asm_rest a g = List.filter (fun (_, b) -> b != a) g.asl

(** Add theorems derived from an assumption.  {!Tactics.first_x_assum} takes
    the assumption they came from out of the result, so this replaces it.
    A theorem resting on hypotheses goes in as an assumption of its statement,
    and the justification cuts it in: a proof of the goal then has only
    hypotheses the goal states, which is what a certified proof of it is
    checked against.  A theorem resting on none goes in as it is, since it
    needs no cutting in and assuming it would fix its type variables, which
    a rewrite or a rule may still instantiate. *)
let replace parts g =
  let ctx = List.fold_left (fun c p -> context_union c (variable_set (free_variables (conclusion p)))) g.ctx parts in
  let fact p = if List.is_empty (hypotheses p) then p else assumption (conclusion p) in
  ( [ { g with ctx; asl = List.rev_map (fun p -> ("", fact p)) parts @ g.asl } ],
    fun ths -> List.fold_left (fun th p -> cut_hypothesis p th) (one_just ths) parts )

(** An existential assumption that says nothing: a choice of its variables
    makes every conjunct an instance of reflexivity, as substitution leaves
    [∃us vs. t = us ++ vs] once [t = xs ++ ys] is known.  Taking it apart
    would add only fresh names and an equation between them and the terms
    they stand for, which the simplifier then orients towards the names,
    rewriting what is known about the terms into what is known about names
    the goal never mentions.  It is a truth of logic alone, so it goes.  One
    the other assumptions witness is kept and taken apart as usual: those
    assumptions may yet be simplified out of the form that witnesses it,
    and its parts are then what the proof needs. *)
let tautological control a g =
  match witness_close control { g with w = conclusion a; asl = [] } with
  | [], _ -> true
  | _ -> false
  | exception Refusal.Refused _ -> false

let decompose_asm control ~split : tactic =
  let step a g =
    let c = conclusion a in
    if is_conjunction c then replace [ left_conjunct a; right_conjunct a ] g
    else if is_equation c && type_equal (type_of (left_side c)) prop_type then
      let f, b = equality_implication_rule a in
      replace [ f; b ] g
    else
      (* Nothing else can be taken apart. *)
      match[@warning "-4"] connective c with
      | Uexists _ ->
          replace [ existence a; uniqueness a ] g
      | Exists _ when tautological control a g ->
          ([ g ], one_just)
      | Exists (v, b) ->
          let v' = Tactics.readable_variant (goal_frees g) v in
          let body = substitute [ (v', to_variable v) ] b in
          ( [ { g with ctx = context_union g.ctx [ v' ]; asl = ("", assumption body) :: g.asl } ],
            fun ths -> choose v' a (one_just ths) )
      | _ when split && is_disjunction c ->
          let l, r = destruct_disjunction c in
          ( [ { g with asl = ("", assumption l) :: g.asl }; { g with asl = ("", assumption r) :: g.asl } ],
            fun ths ->
              match ths with [ t1; t2 ] -> disj_cases a t1 t2 | _ -> invalid_arg "reasoner: disjunction" )
      | _ -> Refusal.refuse "reasoner: nothing to take apart"
  in
  first_x_assum step <|> fun _ -> Refusal.refuse "reasoner: no assumption to take apart"

(** Detach the consequent of an assumed implication whose antecedent is also
    assumed.  The implication goes, so this cannot repeat for ever. *)
let detach_asm : tactic =
  let step a g =
    match as_implication (conclusion a) with Some (p, q) ->
        if List.exists (fun (_, b) -> alpha_equal (conclusion b) q) g.asl then
          Refusal.refuse "reasoner: the consequent is already assumed"
        else (
          match List.find_opt (fun (_, b) -> alpha_equal (conclusion b) p) g.asl with
          | Some (_, b) -> replace [ modus_ponens a b ] g
          | None -> Refusal.refuse "reasoner: the antecedent is not assumed")
    | None -> Refusal.refuse "reasoner: not an implication"
  in
  first_x_assum step <|> fun _ -> Refusal.refuse "reasoner: no implication to detach"

(** Quantify an assumed implication over what its antecedents claim to
    exist: [∀xs. A1 ⇒ ... ⇒ An ⇒ C], where an [Ai] is [∃ys. B] or a
    conjunction with such a conjunct, becomes [∀xs ys. A1 ⇒ ... ⇒ B ⇒ ... ⇒
    An ⇒ C], with [(∃y. P) ∧ Q] read as [∃y. P ∧ Q], as Isabelle's
    [ex_imp] normalises a rule's premises.  The two say the same thing,
    intuitionistically, so nothing is lost; but only the second is a rule
    whose antecedents the assumptions settle by unification, forwards and
    backwards, where an existential antecedent would need a witness chosen
    before anything is known about it.  The assumption goes, and what
    replaces it has fewer existential antecedents, so this cannot repeat
    for ever. *)
let exists_antecedent_asm : tactic =
  let step a g =
    let c = conclusion a in
    let rec antecedents tm = if is_implication tm then let p, q = destruct_implication tm in p :: antecedents q else [] in
    let rec claims_existence tm =
      (* Only an existential or a conjunction can claim existence. *)
      match[@warning "-4"] connective tm with
      | Exists _ -> true
      | Conj (l, r) -> claims_existence l || claims_existence r
      | _ -> false in
    let rec under_forall tm = match as_forall tm with Some (_, b) -> under_forall b | None -> tm in
    if not (List.exists claims_existence (antecedents (under_forall c))) then
      Refusal.refuse "reasoner: no existential antecedent"
    else
      let avoid = goal_frees g @ free_variables_of_list (hypotheses a) in
      let vs, sth = Logic.specialise_all_variables avoid a in
      let premises = antecedents (conclusion sth) in
      let taken = ref (avoid @ vs @ free_variables (conclusion sth)) in
      (* [pull tm] is [(ys, tm', prove)] with [tm'] the claim of [tm] about
         fresh [ys] and [prove] deriving [tm] from [tm']. *)
      let rec pull tm =
        (* Only an existential or a conjunction has a witness to pull out. *)
        match[@warning "-4"] connective tm with
        | Exists (y, body) ->
            let y' = Tactics.readable_variant !taken y in
            taken := y' :: !taken;
            let ys, body', prove = pull (substitute [ (y', to_variable y) ] body) in
            (y' :: ys, body', fun th -> exists tm y' (prove th))
        | Conj (l, r) ->
            let yl, l', prove_l = pull l in
            let yr, r', prove_r = pull r in
            (yl @ yr, make_conjunction (l', r'), fun th -> conj (prove_l (left_conjunct th)) (prove_r (right_conjunct th)))
        | _ -> ([], tm, Fun.id) in
      let pulled = List.map pull premises in
      let body = List.fold_left (fun th _ -> undischarge th) sth premises in
      let body =
        List.fold_left2 (fun th p (_, p', prove) -> if alpha_equal p p' then th else cut_hypothesis (prove (assumption p')) th)
          body premises pulled in
      let body = List.fold_right (fun (_, p', _) th -> discharge p' th) pulled body in
      replace [ generalise_list (vs @ List.concat_map (fun (ys, _, _) -> ys) pulled) body ] g
  in
  first_x_assum step <|> fun _ -> Refusal.refuse "reasoner: no existential antecedent to quantify"

(* Whether [s = t] substitutes the goal variable [s] by [t]. Between two
   propositional variables this would only rename, and taking the equation
   apart into two implications is the better move, so that case is left to
   {!decompose_asm}. *)
let substitutes g s t =
  is_variable s && (not (is_variable t && type_equal (type_of s) prop_type)) && (not (is_free_in s t))
  && List.exists (alpha_equal s) g.ctx

let substitution g tm = match as_equation tm with Some (l, r) -> substitutes g l r || substitutes g r l
  | None -> false

(** Substitute an assumed equation between a variable and a term throughout,
    and drop it.  This is where much of the reasoner's practical reach comes
    from: it is what turns an equation between a parameter and a term into
    the fact that they are the same thing.  A sort's coherence premise, such
    as [↑c = l] for a complete ordered field [c] in a context fixing an
    ordered field [l], is not one: matching reads it as the dictionaries'
    agreement, and substituting [↑c] for [l] would write every goal through
    the route the elaborator does not. *)
let subst_asm dictionaries : tactic =
  let orient g a =
    if Dictionary_matching.local_coherence dictionaries a then None else
    match as_equation (conclusion a) with Some (l, r) ->
        if substitutes g l r then Some (a, l) else if substitutes g r l then Some (sym a, r) else None
    | None -> None
  in
  let step a g =
    match orient g a with
    | None -> Refusal.refuse "reasoner: not an equation to substitute with"
    | Some (eq, _) ->
        (* The equation is dropped rather than substituted into, so what is
           mapped here is the rest of the assumptions. *)
        let rest = asm_rest a g in
        let others = List.map (fun (n, b) -> (n, substitution_rule [ eq ] b)) rest in
        let conv = substitution_conversion [ eq ] g.w in
        let w' = right_side (conclusion conv) in
        if alpha_equal w' g.w && List.for_all2 (fun (_, b) (_, b') -> alpha_equal (conclusion b) (conclusion b')) rest others then
          Refusal.refuse "reasoner: the substitution changes nothing"
        else
          ( [ { g with asl = others; w = w' } ],
            fun ths ->
              let th = equality_modus_ponens (sym conv) (one_just ths) in
              List.fold_left (fun th (_, b) -> cut_hypothesis b th) th others )
  in
  first_x_assum step <|> fun _ -> Refusal.refuse "reasoner: no equation to substitute"

(** {2 The steps}

    Every step below is intuitionistic, so a constructive bound leaves the
    engine itself untouched: only the declared rules are filtered, and only
    where their own grade asks for more than the goal allows. *)

let closers = [ first_assum accept_tac; refl_tac; accept_tac truth; first_assum contr_tac ]

(** One safe step, in the order that settles a goal soonest.  With
    [~split:false] the steps that leave more than one subgoal are left out,
    which is what {!clarify} wants. *)
let safe_step control ~split rs : tactic =
 fun g ->
  let rules =
    List.filter Rules.is_safe (Rules.intro_candidates rs g)
    |> List.filter (fun r -> split || Rules.arity r <= 1)
    |> List.map (Rules.apply_intro ~what:"reasoner" ~dictionaries:(Rules.dictionaries rs) ~instantiate:false ~step:(fun () -> Search_control.step control))
  in
  let elims =
    List.filter Rules.is_safe (Rules.elim_candidates rs g)
    |> List.filter (fun r -> split || Rules.arity r <= 1)
    |> List.map (Rules.apply_elim ~what:"reasoner" ~dictionaries:(Rules.dictionaries rs) ~instantiate:false ~step:(fun () -> Search_control.step control) ?trace:None)
  in
  let goal_steps = if split then [ gen_tac; disch_tac; conj_tac; eq_tac; fun_ext_tac ] else [ gen_tac; disch_tac; fun_ext_tac ] in
  let steps =
    closers
    @ [ witness_close control; subst_asm (Rules.dictionaries rs); decompose_asm control ~split:false; detach_asm; exists_antecedent_asm ]
    @ goal_steps
    @ rules @ elims
    @ if split then [ decompose_asm control ~split:true ] else []
  in
  match List.find_map (fun t -> Search_control.step control; attempt t g) steps with
  | Some state ->
      if Search_control.tracing control then report control "safe: %s" (show g.w);
      state
  | None -> Refusal.refuse "reasoner: no safe step applies"

(** [⊢ ∀xs. A1 ⇒ ... ⇒ An ⇒ B ⇒ ⊥] from [⊢ ∀xs. A1 ⇒ ... ⇒ An ⇒ ¬B], and
    any other theorem as it is. *)
let negation_as_implication th =
  let vs, sth = Logic.specialise_all_variables [] th in
  let rec antecedents tm = if is_implication tm then let a, c = destruct_implication tm in a :: antecedents c else [] in
  let antecedents = antecedents (conclusion sth) in
  let body = List.fold_left (fun th _ -> undischarge th) sth antecedents in
  if not (is_negation (conclusion body)) then th
  else generalise_list vs (List.fold_right discharge antecedents (not_elim body))

(** An assumed universal implication [∀xs. A1 ⇒ ... ⇒ An ⇒ C] used
    forwards, as Isabelle's [allE] and [impE] would use it: each choice of
    the [xs] under which every [Ai] is an assumption, a conjunction of
    them, or an instance of reflexivity gives that instance of [C], which
    [ss] simplifies, as Isabelle's clasimp simplifies the facts it derives.
    The simplified instance is added as an assumption, and the universal
    kept for another instance, so this is a guess.  An instance that
    simplification leaves as it was is not offered when it is atomic: the
    backward use of the universal below reaches whatever such an instance
    proves by itself or with the other assumptions, without guessing in
    advance which instance to take.  An equation that substitutes a goal
    variable is the exception: substitution, not a backward step, is what
    uses it, so [∀r. E r ⇒ r = f a] and [E v] give [v = f a] for {!subst_asm}
    wherever [v] occurs, under binders and beside other such results.
    So [∀x. P x ⇒ a < x] and [P a] prove
    [⊥] through [¬x < x], where no backward step applies.  A disjunction,
    conjunction or existential is offered as it is: the backward use
    concludes only the whole of it, and it is its parts, once the safe
    steps take it apart, that the goal needs, as [∀x. P x ⇒ Q x ∨ R x] and
    [P a] prove [(S ∨ Q a) ∨ R a] by cases on [Q a ∨ R a]. *)
let forward_states control ss g : goalstate list =
  let rec known p =
    match List.find_opt (fun (_, b) -> alpha_equal (conclusion b) p) g.asl with
    | Some (_, b) -> Some b
    | None ->
        if is_conjunction p then
          let l, r = destruct_conjunction p in
          (match known l, known r with Some a, Some b -> Some (conj a b) | _ -> None)
        else if is_equation p && alpha_equal (left_side p) (right_side p) then Some (reflexive (left_side p))
        else None in
  let assumed tm = List.exists (fun (_, b) -> alpha_equal (conclusion b) tm) g.asl in
  (* Whether another assumed universal has a premise this fact would settle:
     the fact is then a step of a forward chain, as [A x] is from [∀x. B x ⇒
     A x] and [B x] beside [∀x. A x ⇒ C x]. *)
  let enables a fact =
    List.exists (fun (_, b) ->
        b != a && is_forall (conclusion b)
        && (let _, sth = Logic.specialise_all_variables (goal_frees g) b in
            let premises, _ = strip_implications (conclusion sth) in
            List.exists (fun part -> Option.is_some (Dictionary_matching.term_match_opt (goal_frees g) part fact))
              (List.concat_map strip_conjunctions premises)))
      g.asl in
  let instances (_, a) =
    if not (is_forall (conclusion a)) then []
    else
      let vs, sth = Logic.specialise_all_variables (goal_frees g) a in
      let premises, conclusion = strip_implications (conclusion sth) in
      let parts = List.concat_map strip_conjunctions premises in
      (* Each part must have something to unify with: an assumption with
         the same head, or reflexivity; and every variable must occur in a
         part, or no choice settles it. *)
      let head tm = fst (strip_applications tm) in
      let candidate part =
        is_equation part
        || (let h = head part in
            List.exists (alpha_equal h) vs || List.exists (fun (_, b) -> alpha_equal (head (Kernel.conclusion b)) h) g.asl) in
      if List.is_empty premises || connective conclusion = Falsity
         || not (List.for_all (fun v -> List.exists (is_free_in v) parts) vs)
         || not (List.for_all candidate parts) then []
      else
        List.filter_map (fun (tyi, ws) ->
            if not (List.is_empty tyi) then None
            else
              let instance = instantiate_theorem (List.combine ws (List.map to_variable vs)) sth in
              let premises, conclusion = strip_implications (Kernel.conclusion instance) in
              if assumed conclusion || connective conclusion = Truth then None
              else
                let proofs = List.filter_map known premises in
                if List.length proofs <> List.length premises then None
                else
                  (* The instance is assumed in the goal it opens. *)
                  let eq = Simp.simp_conversion (Simp.with_polarity (Simp.with_bound ss g.bound) Simp.Negative) conclusion in
                  let simplified = right_side (Kernel.conclusion eq) in
                  let compound = is_disjunction simplified || is_conjunction simplified || is_exists simplified in
                  if (alpha_equal simplified conclusion && not compound && not (enables a simplified) && not (substitution g simplified))
                     || assumed simplified || connective simplified = Truth then None
                  else
                    let fact = equality_modus_ponens eq (List.fold_left modus_ponens instance proofs) in
                    Some ([ { g with asl = ("", fact) :: g.asl } ], fun ths -> cut_hypothesis fact (one_just ths)))
          (Rules.witnesses ~step:(fun () -> Search_control.step control) ~limit:witness_limit ~every:true g vs parts) in
  List.concat_map instances g.asl

(** The steps that may lose a proof, each of which costs one of the search's
    allowance: which disjunct to prove, which rule to apply, which witness
    to choose, and which term to take apart; each with whether it takes a
    term apart. *)
let unsafe_alternatives ?forward control rs g : (goalstate * bool) list =
  (* An assumed implication used backwards, under any universal quantifiers
     it has: if what it concludes matches the goal, the goal becomes what it
     needs.  A quantified variable the conclusion leaves open is chosen by
     unifying the antecedents with the assumptions, as a rule's would be.
     A negation it concludes is the implication of [⊥] it abbreviates, so
     that [∀x. ¬(P x ∧ Q x)] proves [⊥] from an instance of [P x ∧ Q x]. *)
  let backchain =
    List.filter_map
      (fun (_, a) ->
        (* Only an implication, a universal or a negation is introduced. *)
        match[@warning "-4"] connective (conclusion a) with
        | Imp (_, _) | Forall (_, _) | Neg _ -> Some (Rules.introduction_tactic ~step:(fun () -> Search_control.step control) (negation_as_implication a))
        | _ -> None)
      g.asl
  in
  let tried tactics = List.filter_map (fun t -> Search_control.step control; attempt t g) tactics in
  let guesses =
    witness_states control rs g
    @ tried
        ([ disj1_tac; disj2_tac ] @ backchain
         @ List.map (Rules.apply_intro ~what:"reasoner" ~dictionaries:(Rules.dictionaries rs) ~instantiate:true ~step:(fun () -> Search_control.step control)) (Rules.intro_candidates rs g))
    (* An elimination rule is offered once for each assumption it takes
       apart, so that which of them to take apart is one guess. *)
    @ List.concat_map (fun r ->
        Search_control.step control;
        Rules.elim_alternatives ~what:"reasoner" ~dictionaries:(Rules.dictionaries rs) ~instantiate:true
          ~step:(fun () -> Search_control.step control) r g)
        (Rules.elim_candidates rs g) in
  let splits = tried (List.map (fun (r, v) -> Rules.split_tactic (Rules.thm_of r) v) (Rules.split_candidates rs g)) in
  let forward = match forward with Some ss -> forward_states control ss g | None -> [] in
  List.map (fun state -> (state, false)) guesses @ List.map (fun state -> (state, true)) splits
  @ List.map (fun state -> (state, false)) forward

let unsafe_states ?forward control rs g = List.map fst (unsafe_alternatives ?forward control rs g)

(** {2 Depth-first search}

    Without metavariables, closing one subgoal cannot spoil another, so the
    subgoals are solved left to right and their theorems simply handed to the
    justification: no frontier is needed, and none is kept. *)

(** The number of nodes of a term, including applications, under the
    search's budget. Shared nodes retain their occurrence multiplicity. *)
let term_size control tm =
  Syntax.term_size ~step:(fun () -> Search_control.step control) ~include_applications:true tm

(** [left] counts the safe steps taken in a row on this branch.  Every safe
    step built in makes the goal smaller, so a run of them long enough to
    reach the limit means a declared rule is going round in a cycle, and the
    search gives up: another engine, which does not take the declared safe
    steps, may still succeed.

    A step that may lose a proof costs one of the [fuel] the branch has,
    except where it is the only one there is besides taking a variable
    apart, and leaves only goals smaller than the one it was taken on.  A
    rule so applied fixes no variable of the goal, so taking one apart can
    wait for the goals the rule leaves; no proof is lost by taking the rule
    first, so it is no guess.  Such a step, as a syntax-directed
    introduction rule takes on a term built by its constructor, is counted
    with the safe steps in a row while that run has room, and the goals
    shrinking bounds a run of them; so the depth of the search bounds its
    guesses, not the depth of the term a chain of such rules takes apart.
    The other alternatives are still tried after it, each at the cost of a
    guess. *)
let rec solve control limits rs simplify left fuel g =
  if left <= 0 then raise (Gave_up "too many safe steps in a row");
  let step = match attempt (safe_step control ~split:true rs) g with
    | Some _ as result -> result
    | None -> Option.bind simplify (fun (tactic, _) -> attempt tactic g) in
  match step with
  | Some (gs, just) -> solve_all control limits rs simplify (left - 1) fuel gs just
  | None ->
      if fuel <= 0 then None
      else
        let labelled = unsafe_alternatives ?forward:(Option.map snd simplify) control rs g in
        let alternatives = List.map fst labelled in
        let forced = match List.filter (fun (_, split) -> not split) labelled with
          | [ ((gs, _) as only, _) ] when left > 1 ->
              let size = term_size control g.w in
              if List.for_all (fun sub -> term_size control sub.w < size) gs then Some only else None
          | _ -> None in
        let branch index ((gs, just) as alternative) =
          let free = match forced with Some only -> only == alternative | None -> false in
          let continue () =
            if free then solve_all control limits rs simplify (left - 1) fuel gs just
            else solve_all control limits rs simplify limits.safe_steps (fuel - 1) gs just in
          if Proof_trace.events () then
            Proof_trace.span Proof_trace.Branch
              (Printf.sprintf "alternative %d of %d, %d guesses left" (index + 1) (List.length alternatives) (if free then fuel else fuel - 1))
              ~detail:(fun () -> String.concat " ; " (List.map (fun sub -> show sub.w) gs)) continue
          else continue () in
        let rec go index = function
          | [] -> None
          | alternative :: rest -> (match branch index alternative with Some th -> Some th | None -> go (index + 1) rest) in
        go 0 alternatives

and solve_all control limits rs simplify left fuel gs just =
  let rec go acc = function
    | [] -> Some (Search.reconstruct "reasoner" (fun () -> just (List.rev acc)))
    | g :: rest ->
        (match solve control limits rs simplify left fuel g with
         | None -> None | Some th -> go (th :: acc) rest)
  in
  go [] gs

(** {2 Best-first search}

    Here the order of exploration is global, so the states really are kept,
    ordered by a cost that prefers a state with fewer and smaller goals and
    one reached by fewer guesses. *)

type node = { n_goals : goal list; n_used : int; n_build : thm list -> thm }

module Frontier = Stdlib.Set.Make (struct
  type t = int * int * node

  let compare (c1, s1, _) (c2, s2, _) = compare (c1, s1) (c2, s2)
end)

let add_size a b = if a > max_int - b then max_int else a + b

let goal_size control g =
  List.fold_left (fun n (_, th) -> add_size n (term_size control (conclusion th))) (term_size control g.w) g.asl

let cost control n =
  let goals = List.length n.n_goals in
  let penalty = if goals > max_int / 3 then max_int else 3 * goals in
  List.fold_left (fun a g -> add_size a (goal_size control g)) (add_size n.n_used penalty) n.n_goals

let expand n gs just =
  let rest = match n.n_goals with _ :: rest -> rest | [] -> Internal_error.violated "a node with no goals was expanded" in
  {
    n_goals = gs @ rest;
    n_used = n.n_used;
    n_build =
      (fun ths ->
        let mine, others = split_at (List.length gs) ths in
        n.n_build (just mine :: others));
  }

let best_search control limits rs depth g =
  let seq = ref 0 in
  let add frontier n =
    if n.n_used > depth then frontier
    else (
      incr seq;
      Frontier.add (cost control n, !seq, n) frontier)
  in
  let rec go frontier nodes =
    Search_control.poll control;
    match Frontier.min_elt_opt frontier with
      | None -> None
      | Some ((_, _, n) as entry) -> (
          let frontier = Frontier.remove entry frontier in
          match n.n_goals with
          | [] -> Some (Search.reconstruct "reasoner" (fun () -> n.n_build []))
          | first :: _ -> (
              if nodes >= limits.search_nodes then
                raise (Gave_up (Printf.sprintf "node limit of %d reached" limits.search_nodes));
              if Proof_trace.on () then (Proof_trace.work 1; Proof_trace.depth n.n_used);
              match attempt (safe_step control ~split:true rs) first with
              | Some (gs, just) -> go (add frontier (expand n gs just)) (nodes + 1)
              | None ->
                  let children =
                    List.map (fun (gs, just) -> { (expand n gs just) with n_used = n.n_used + 1 }) (unsafe_states control rs first)
                  in
                  go (List.fold_left add frontier children) (nodes + 1)))
  in
  go (add Frontier.empty { n_goals = [ g ]; n_used = 0; n_build = (fun ths -> one_just ths) }) 0

(** {2 The ladder} *)

let with_rules rs ths = Rules.add_intros (Rules.add_elims rs ths) ths

let working_rs rs ths = match rs with Some rs -> with_rules rs ths | None -> with_rules Rules.empty_rs ths

(** The simpset the reasoner simplifies with: the one in force, the extra
    theorems, and the ruleset's split rules, which ordinary {!Simp.simp}
    leaves off. *)
let working_ss ss rs ths =
  let base = match ss with Some ss -> ss | None -> Simp.basic_ss in
  Simp.addsplits (Simp.addsimps base ths) (Rules.split_rules rs)

(** Bound successful repetitions on each branch, giving up at the limit;
    every attempted rule also charges [control]. *)
let repeat_bounded control limit tactic =
  let rec iterate left g =
    Search_control.step control;
    if left <= 0 then raise (Gave_up "too many safe steps in a row");
    match attempt (changed tactic) g with
    | None -> all_tac g
    | Some state -> then_ (fun _ -> state) (iterate (left - 1)) g in
  iterate limit

(** {2 Keeping the reason a search failed}

    A chain of alternatives [t1 <|> t2 <|> …] fails with the last
    alternative's message, and for {!force} that is a bare "no proof found".
    Where an earlier alternative found a proof and had it refused for grade,
    that refusal is the more useful answer: the goal is provable, only not
    within the bound asked for.  [t1 <||> t2] is [t1 <|> t2], except that
    where both fail and only the first failed for grade, the first's message
    is kept.  No other messages are ranked: which of two engines' complaints
    matters more cannot be told from the complaints. *)
let ( <||> ) (t1 : tactic) (t2 : tactic) : tactic =
 fun g ->
  match t1 g with
  | state -> state
  | exception (Refusal.Refused {origin = first; _} as refusal) -> (
      match t2 g with
      | state -> state
      | exception Refusal.Refused {origin = Kernel_condition | Not_applicable | Fault; _} when first = Grade_exceeded -> raise refusal)

(** Restate a refusal for grade under the user's [name] for the tactic that
    reports it. *)
let refusal_under name reason = Refusal.refuse_as Grade_exceeded (name ^ ": " ^ reason)

(** A tactic that must make progress, failing under the user's [name] for
    it where it leaves the goal as it was or gives up.  A refusal for grade
    is passed on as one. *)
let progress name (t : tactic) : tactic =
 fun g ->
  match changed t g with
  | state -> state
  | exception Refusal.Refused {origin = Grade_exceeded; reason} -> refusal_under name reason
  | exception Refusal.Refused _ -> Refusal.refuse (name ^ ": no step applies")
  | exception Gave_up why -> Refusal.refuse (name ^ ": " ^ why)

let safe ?rs ?(limits = default_limits) ?control ths : tactic =
 traced Proof_trace.Engine "safe" @@ fun g ->
  Mechanism_usage.(note_engine Reasoner);
  validate limits 0;
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let rs = working_rs rs ths in
  progress "safe" (repeat_bounded control limits.safe_steps (safe_step control ~split:true rs)) g

let clarify ?rs ?(limits = default_limits) ?control ths : tactic =
 traced Proof_trace.Engine "clarify" @@ fun g ->
  Mechanism_usage.(note_engine Reasoner);
  validate limits 0;
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let rs = working_rs rs ths in
  progress "clarify" (repeat_bounded control limits.safe_steps (safe_step control ~split:false rs)) g

let simplify_safe name control limits ~split rs ss =
  let safe = try_ (changed (repeat_bounded control limits.safe_steps (safe_step control ~split rs))) in
  let rec iterate left scope g =
    Search_control.step control;
    if left <= 0 then raise (Gave_up "too many rounds of simplification");
    then_ safe (fun prepared ->
        (* Freeze the eligible variables after logical introductions, before
           the first split. A fresh recursive tail is not another input, but
           a field a split of an input found, as the list a record holds, is
           the input's own part. *)
        let facts = prepared.w :: List.map (fun (_, th) -> conclusion th) prepared.asl in
        let scope = match scope with
          | None -> Simp.split_scope (goal_frees prepared)
          | Some scope ->
              let before = goal_frees g in
              Simp.widen_split_scope ss scope
                ~fresh:(List.filter (fun v -> not (List.exists (alpha_equal v) before)) (goal_frees prepared)) facts in
        let scoped = Simp.restrict_splits (Simp.with_control ss control) scope in
        match attempt (changed (Simp.asm_full_simp_tac_ss scoped)) prepared with
        | None -> all_tac prepared
        | Some state -> then_ (fun _ -> state) (iterate (left - 1) (Some scope)) prepared) g
  in
  traced Proof_trace.Phase (name ^ ": safe steps and simplification") (progress name (iterate limits.safe_steps None))

let clarsimp ?rs ?ss ?(limits = default_limits) ?control ths : tactic =
 traced Proof_trace.Engine "clarsimp" @@ fun g ->
  Mechanism_usage.(note_engine Reasoner);
  validate limits 0;
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let rs = working_rs rs ths in
  simplify_safe "clarsimp" control limits ~split:false rs (working_ss ss rs ths) g

(** Run a search and refuse to leave anything behind. *)
let searched name search : tactic =
 fun g ->
  match search g with
  | Some th -> Search.conclude name g th
  | None -> Refusal.refuse (name ^ ": no proof found")
  | exception Gave_up why -> Refusal.refuse (name ^ ": " ^ why)

(** {2 Remembering what a goal came to}

    The searches below meet the same goal again and again — at every depth
    of an iterative deepening, and in both passes of {!force} — and what a
    deterministic tactic makes of a goal does not change.  Goals are keyed
    by what they say, alpha-invariantly, and by their labels, context and
    bound, and each premise and ambient fact by everything its theorem says — its
    hypotheses, context and grade as well as its conclusion — so that a
    remembered state is exactly the one the tactic would produce.  The
    state's justification is built from the assumption theorems of the goal
    it was made for; two branches of a search may hold assumptions that
    read alike but rest on different hypotheses, as the bodies of two
    existentials taken apart under the same fresh name do, and a state
    remembered from one would hand the other a theorem resting on what it
    never assumed.  Only an ordinary failure is remembered as one: an
    exhausted budget, a cancellation or a bug goes on propagating. *)

module Goals = Stdlib.Map.Make (struct
  type t = goal

  let compare = Tactics.compare_goal
end)

let remembered (t : tactic) : tactic =
  let table = ref Goals.empty in
  fun g ->
    match Goals.find_opt g !table with
    | Some (Ok state) -> state
    | Some (Error (origin, reason)) -> Refusal.refuse_as origin reason
    | None -> (
        match t g with
        | state ->
            table := Goals.add g (Ok state) !table;
            state
        | exception (Refusal.Refused {origin; reason} as refusal) ->
            table := Goals.add g (Error (origin, reason)) !table;
            raise refusal)

let fast ?rs ?(depth = 8) ?(limits = default_limits) ?control ths : tactic =
 traced Proof_trace.Engine "fast" @@ fun g ->
  Mechanism_usage.(note_engine Reasoner);
  validate limits depth;
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let rs = working_rs rs ths in
  searched "fast" (fun g -> Search.deepen ~depth (fun d -> solve control limits rs None limits.safe_steps d g)) g

let best ?rs ?(depth = 8) ?(limits = default_limits) ?control ths : tactic =
 traced Proof_trace.Engine "best" @@ fun g ->
  Mechanism_usage.(note_engine Reasoner);
  validate limits depth;
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let rs = working_rs rs ths in
  searched "best" (best_search control limits rs depth) g

(** {2 The intuitionistic search beside others}

    The intuitionistic search is one stage among several, tried at every
    node of the simplifying search and again as a last resort of {!auto} and
    {!force}.  Where it has a proof it is quick; where it has none, its cost
    depends on the facts in scope more than on the goal, and it may use
    every step the request has.  Exhaustion is not a refusal, so it would
    end the whole tactic, though the simplifier, the classical search or the
    tableau might have closed the goal.  So each attempt is limited
    ({!Search_control.limited}) to {!nested_steps} steps, which it spends
    from the request's own, and a spent allowance refuses the attempt as a
    search without a proof does.  The attempts at the nodes of one
    simplifying search share {!nested_pool} steps between them: a search
    that was hopeless at one node usually is at its neighbours. *)
let nested_steps = 2_000

let nested_pool = 20_000

(** The steps an intuitionistic search may spend as the last resort of
    {!auto} and {!force}, which run no later search to fall back on. *)
let fallback_steps = 20_000

(** [search] limited to [steps] search steps: refused, as a search that found
    no proof is, when they are spent. *)
let limited_iprover ~steps search : tactic =
 fun g ->
  match Search_control.limited ~steps (fun () -> search g) with
  | Some state -> state
  | None ->
      Refusal.refuse
        (Printf.sprintf
           "iprover: no proof found within %d search steps beside the other searches; cite the facts it needs, or call iprover on its own"
           steps)

(** The intuitionistic search of a simplifying search, limited as
    {!nested_steps} says, its attempts together as {!nested_pool} says. *)
let pooled_iprover control search : tactic =
  let pool = ref nested_pool in
  fun g ->
    if !pool <= 0 then Refusal.refuse "iprover: the steps allowed for it beside the other searches are spent"
    else
      let before = Search_control.used control in
      Fun.protect
        ~finally:(fun () -> pool := !pool - (Search_control.used control - before))
        (fun () -> limited_iprover ~steps:(min nested_steps !pool) search g)

(** Introduction rules can expose new redexes. Simplify inside search, not
    only before it; recursive datatype splitting remains outside this search
    so a newly introduced recursive field cannot trigger unbounded unfolding. *)
let simplifying_search control limits rs ss depth =
  let finish = keeps limits [] (pooled_iprover control (Iprover.iprover ~control ~depth:(min depth 4) [])) in
  (* What simplification and the shallow intuitionistic search make of a
     goal is the same at every depth of the deepening, so it is worked out
     once per goal. *)
  let forward = Simp.with_control (Simp.clear_splits ss) control in
  let simplify =
    remembered
      ((changed (Simp.asm_full_simp_tac_ss forward) >> try_ finish)
       <|> finish) in
  let deepen g = Search.deepen ~depth (fun d -> solve control limits rs (Some (simplify, forward)) limits.safe_steps d g) in
  traced Proof_trace.Phase "simplifying search" (searched "simplifying search" deepen)

(** Only where the goal's bound admits a classical proof is the classical
    search worth starting. *)
let classically (t : tactic) : tactic =
 fun g -> if World.leq (World.classical) g.bound then t g else Refusal.refuse "blast: a classical search is beyond the goal's bound"

(** Close a goal by linear arithmetic, as Isabelle's simplifier closes one
    with its arithmetic procedure: [arith] decides the conclusion from the
    assumptions, and from those only that bind nothing, so that what it is
    asked stays small.  A goal whose conclusion binds something is not
    offered, nor is a proof that needs more than intuitionistic logic
    accepted: the step must not raise the grade of what the reasoner would
    otherwise prove. *)
let linear arith : tactic =
 fun g ->
  let rec quantifier_free tm = match tm with
    | Abstraction _ -> false
    | Application (f, x, _) -> quantifier_free f && quantifier_free x
    | Variable _ | Constant _ -> true in
  if not (quantifier_free g.w) then Refusal.refuse "arith: the goal binds a variable"
  else
    let facts = List.filter_map (fun (_, th) -> if quantifier_free (conclusion th) then Some th else None) g.asl in
    match traced Proof_trace.Phase "linear arithmetic" (arith facts) g with
    | [], just ->
        let th = Search.reconstruct "arith" (fun () -> just []) in
        if World.leq (grade th) World.intuitionistic then ([], fun _ -> th)
        else Refusal.refuse "arith: the proof is beyond intuitionistic logic"
    | _ -> Refusal.refuse "arith: goals are left"

let force ?rs ?ss ?arith ?(depth = 8) ?(limits = default_limits) ?control ths : tactic =
 traced Proof_trace.Engine "force" @@ fun g ->
  Mechanism_usage.(note_engine Reasoner);
  validate limits depth;
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let solved (t : tactic) : tactic =
   fun g -> match t g with ([], just) -> ([], just) | _ -> Refusal.refuse "force: the goal is not closed"
  in
  if depth > max_int / 2 then invalid_arg "reasoner force depth is too large";
  let rsv = working_rs rs ths in
  let ssv = Simp.clear_splits (working_ss ss rsv ths) in
  let arithmetic = match arith with Some arith -> linear arith | None -> fun _ -> Refusal.refuse "force: no arithmetic" in
  (* Every search on one goal.  A goal the second pass below leaves as the
     first did has been searched already, and the answer is remembered
     rather than searched for again. *)
  let searches =
    remembered
      (keeps limits [Steps] (simplifying_search control limits rsv ssv (2 * depth))
       <||> arithmetic
       <||> keeps limits [Steps] (fast ?rs ~control ~limits ~depth:(2 * depth) ths)
       <||> keeps limits [Nodes] (best ?rs ~control ~limits ~depth:(2 * depth) ths)
       <||> keeps limits []
              (fun g ->
                limited_iprover ~steps:fallback_steps
                  (Iprover.iprover ~control ~depth ~inhabitant:(Rules.inhabitant rsv g) ths) g)
       <||> keeps limits [] (classically (fun g -> Blast.blast ~control ~depth ~inhabitant:(Rules.inhabitant rsv g) ths g))
       <||> fun _ -> Refusal.refuse "force: no proof found")
  in
  (* Search the simplified goal before introducing datatype alternatives.
     An existential equation often determines its witness by unification;
     splitting its arguments first can obscure that equation indefinitely. *)
  let passes =
    traced Proof_trace.Phase "first pass: simplify, then search"
      (solved (try_ (simplify_safe "force" control limits ~split:false rsv ssv) >> searches))
    <||> traced Proof_trace.Phase "second pass: clarsimp, then search"
      (solved (try_ (clarsimp ?rs ?ss ~control ~limits ths) >> searches)) in
  match passes g with
  | state -> state
  | exception Refusal.Refused {origin = Grade_exceeded; reason} -> refusal_under "force" reason

let auto ?rs ?ss ?arith ?(depth = 3) ?(limits = default_limits) ?control ths : tactic =
 traced Proof_trace.Engine "auto" @@ fun g ->
  Mechanism_usage.(note_engine Reasoner);
  validate limits depth;
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let rsv = working_rs rs ths in
  let ss = working_ss ss rsv ths in
  let arithmetic = match arith with Some arith -> linear arith | None -> fun _ -> Refusal.refuse "auto: no arithmetic" in
  let closes (t : tactic) : tactic =
   fun g -> match t g with ([], just) -> ([], just) | _ -> Refusal.refuse "auto: the goal is not closed" in
  (* The search clears the splits itself, so what it makes of a goal is the
     same in both passes below, and a goal the second pass leaves as the
     first did is not searched again. *)
  let search =
    remembered
      (closes (simplifying_search control limits rsv ss depth)
       <|> arithmetic
       <|> closes (fast ?rs ~depth ~control ~limits ths)
       <|> keeps limits [] (limited_iprover ~steps:fallback_steps (Iprover.iprover ~depth ~control ths))) in
  let pass ss = try_ (simplify_safe "auto" control limits ~split:true rsv ss) >> try_ search in
  (* Splitting a datatype variable rewrites every term built on it, and a
     supplied rule stated about that term no longer matches its unfolded
     cases: [0 ≤ product xs f] splits into [0 ≤ f x ⋅ product t f], which
     [product_nonneg] cannot conclude.  When the splitting pass leaves goals,
     the goal is searched again without datatype alternatives, exactly as
     {!force} searches before splitting; its residue is kept otherwise. *)
  match traced Proof_trace.Phase "pass with datatype splits" (pass ss) g with
  | [], _ as closed -> closed
  | residual ->
      (try closes (traced Proof_trace.Phase "pass without datatype splits" (pass (Simp.clear_splits ss))) g
       with Refusal.Refused _ -> residual)
