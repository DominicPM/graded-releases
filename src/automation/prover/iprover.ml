[@@@warning "+4"]

(** Intuitionistic proof search.

    The search is a sequent calculus with one formula on the right, run
    backwards from the goal: every rule it applies is a rule of
    intuitionistic logic, so what it finds is a constructive proof and the
    theorem it returns is graded at [I] unless a premise it was handed asks
    for more.

    The propositional rules are Dyckhoff's contraction-free calculus.  Its
    left rules for implication analyse the antecedent instead of
    duplicating the assumption — [(a ∧ b) ⇒ c] becomes [a ⇒ b ⇒ c], and an
    implication whose antecedent is already assumed becomes its consequent —
    so no assumption need ever be used twice and the propositional search
    terminates.  A negation [¬b] is read as the implication [b ⇒ ⊥]
    throughout, so those same rules deal with it, and a contradiction among
    the assumptions turns into an assumed [⊥] rather than needing a rule of
    its own.

    The quantifier rules are the usual ones: a universal goal and an
    existential assumption introduce a parameter, and a universal assumption
    and an existential goal a metavariable, whose value unification fixes
    when a branch closes.  A universal assumption is instantiated at its
    whole quantifier prefix at once.  An assumed equation between a variable
    and a term without it is used up by substituting for the variable.  Since a type may be empty, a proof whose witness
    the search never fixed is no proof, and is refused.

    A goal that is a proposition variable concluded only by assumed
    clauses [∀xs. a₁ ⇒ … ⇒ aₙ ⇒ thesis], the thesis of an [obtain], is
    the disjunction of the clauses' existentials, and is proved as that
    ({!thesis_goal}), as an assumed elimination scheme is used as the
    disjunction it states ({!elimination_cases}).

    Rules that cannot lose a proof are applied at once and never retracted.
    What is left — which disjunct to prove, which witness to look for, which
    universal to instantiate, and which implication with a universal
    antecedent to apply — is tried in turn under a bound on the number of
    such steps along a branch, raised one at a time until a proof is found.

    The search works on formulae carrying metavariables, and builds nothing;
    each rule instead returns a function from the final substitution to the
    theorem, which is run once the search is over.  Nothing here is trusted:
    that function goes through the kernel's rules like anything else. *)

open Kernel
open Syntax
open Conversion
open Logic
open Search
open Instances

(** {2 Tracing} *)

let report control fmt = Printf.ksprintf (Search_control.report control ~engine:"iprover") fmt

let show tm = Trace_printing.term tm

(** {2 Sequents} *)

(** A sequent: the assumptions and the one formula to be proved from them.
    A proof of it is a theorem concluding the goal, under the final
    substitution, whose hypotheses are among the assumptions. *)
type sequent = {
  asms : term list;
  goal : term;
  rules : (term * term list option * fact) list;
      (** The universals among the supplied theorems, each with its atoms and
          the fact it came from, whose instances are taken at fresh type
          variables ({!Search.renew}).
          They are kept off the assumptions and instantiated only while they
          connect ({!Search.connects}) to the sequent, as {!Blast} does:
          the set-of-support strategy, which takes the theorems a search was
          handed to be consistent among themselves.  A rule none of whose
          atoms has a fixed head, like unique choice over an arbitrary
          relation, can never connect, and is always offered instead:
          [None] in place of its atoms. *)
  halves : term list;
      (** The two directions {!directions} gives each universal equivalence
          the search was handed, among the assumptions and the rules beside
          the equivalence itself.  Taken as far as the assumptions
          instantiate it, a direction is used only where that leaves a fact,
          its antecedents all discharged: what is left an implication is
          what the equivalence's own instance gives as well. *)
  watch : progress;
      (** The progress of this invocation, shared by every sequent of it. *)
  taken : term list;
      (** The instances of universals already assumed along this branch
          whose antecedents were all settled, and which no rule of the
          search consumes whole: a second copy is never needed, so an
          instance equal to one of these is not taken again.  Without this,
          a universal that can always be instantiated at the same
          assumptions is instantiated afresh at every level of the
          search, each time with a new parameter and a new case split
          for the same facts, and a goal it cannot help with takes time
          exponential in the depth to refuse. *)
  wholes : term list;
      (** The assumptions the invertible left rules have taken apart along
          this branch, as they stood before: an equivalence assumed whole
          is two implications by the time the goal is met, a conjunction
          its two conjuncts, an implication from a conjunction a curried
          one.  What a goal restates of an assumption, as the conditions of
          an [obtain] restate those of the fact it uses, is matched against
          the assumption as it was stated as well as against what became
          of it ({!witnesses_matched_at_once}): a proof of it is the
          assumption itself, which the rule that took it apart already
          cuts from the proof of what it left. *)
}

(** A step that cannot lose a proof: the sequents it leaves, and how this
    sequent's theorem is built from theirs. *)
type step = sequent Search.step

let rec try_each = function
  | [] -> None
  | f :: rest -> ( match f () with Some th -> Some th | None -> try_each rest)

(** Whether an instance of a universal is already among the assumptions, or
    was assumed earlier along the branch (the field [taken]).  Both are
    compared under the metavariables fixed so far. *)
let assumed_instance env sq formula =
  List.exists (equal env formula) sq.asms || List.exists (equal env formula) sq.taken

(** The sequent that has assumed an instance of a universal, remembering it
    unless it is an implication: the left rules for an implication consume
    it, replacing it by weaker assumptions in the premises of one of them, so
    a later instance of the universal is then not the same as the first. *)
let assume_instance env sq formula =
  (* An implication or a negation may be needed again; anything else is taken once. *)
  match[@warning "-4"] connective (head env formula) with
  | Imp _ | Neg _ -> { sq with asms = formula :: sq.asms }
  | _ -> { sq with asms = formula :: sq.asms; taken = formula :: sq.taken }

(** An assumption read as an implication: its antecedent, its consequent,
    and how to prove the implication from the assumption.  A negation [¬b]
    is the implication [b ⇒ ⊥]. *)
let as_imp env a =
  (* Only an implication or a negation has an antecedent. *)
  match[@warning "-4"] connective (head env a) with
  | Imp (ant, c) -> Some (ant, c, fun e -> assumption (instantiate e a))
  | Neg b -> Some (b, falsity_term, fun e -> not_elim (assumption (instantiate e a)))
  | _ -> None

(** The step [step], which took the assumption [a] apart, remembering [a]
    as the sequents it leaves stood before ({!sequent.wholes}). *)
let consuming a ((env, step) : env * step) : env * step =
  (env, { step with premises = List.map (fun sq -> { sq with wholes = a :: sq.wholes }) step.premises })

(** {2 The rules that cannot lose a proof}

    Each returns the sequents to be proved instead, and never needs to be
    reconsidered, so the search applies them before anything else. *)

(** The equation [p = q] between propositions, proved as the implications
    [p ⇒ q] and [q ⇒ p]. *)
let equivalence_goal env sq p q : env * step =
  ( env,
    { premises = [ { sq with goal = make_implication (p, q) }; { sq with goal = make_implication (q, p) } ];
      build = fun _ ths ->
        let a, b = two ths in
        implication_antisymmetry_rule a b } )

(** The invertible rules for a goal.  An equation between propositions is
    taken apart into its two implications here only where its sides do not
    unify.  The sides of [?x = ⊤], for a witness [?x] still to be found,
    do: reflexivity proves it at the witness, which the implications cannot
    find, since [⊤ ⇒ ?x] is proved from nothing.  Such an equation is left
    to {!solve}, which tries reflexivity first and the implications after
    it. *)
let safe_goal env sq : (env * step) option =
  let existential_antecedent =
    match as_imp env sq.goal with
    | Some (ant, c, _) -> (
        match as_exists (head env ant) with Some (v, b) -> Some (ant, v, b, c) | None -> None)
    | None -> None
  in
  (* Every other goal has no invertible rule. *)
  match[@warning "-4"] connective (head env sq.goal) with
  | Truth -> Some (env, { premises = []; build = fun _ _ -> truth })
  | (Imp _ | Neg _) as shape when Option.is_some existential_antecedent ->
      (* [(∃x. P x) ⇒ c] is proved as [∀x. P x ⇒ c]: the form {!imp_left}
         gives the same implication as an assumption, so that an assumed
         copy of the goal, already in that form, closes it as {!assumed}
         compares them.  Introduced instead, the antecedent would leave the
         goal [c], which the universal concludes only by an instance and
         a proof of its antecedent, each a choice. *)
      let ant, v, b, c = match existential_antecedent with
        | Some parts -> parts
        | None -> Internal_error.violated "an existential antecedent vanished" in
      let env, v' = new_param env (type_of v) in
      let body = substitute [ (v', to_variable v) ] b in
      Some
        ( env,
          { premises = [ { sq with goal = make_forall (v', implies (body, c)) } ];
            build = fun e ths ->
              let w = instantiate e v' and p = instantiate e body and ex = instantiate e ant in
              let instance = specialise w (one ths) in
              let instance = if alpha_equal (conclusion instance) (make_negation p) then not_elim instance else instance in
              let th = discharge ex (choose w (assumption ex) (modus_ponens instance (assumption p))) in
              (* The goal's own connective: [(∃x. P x) ⇒ ⊥] is not [¬∃x. P x]. *)
              (* Otherwise the shape is an implication, whose proof is already [th]. *)
              match[@warning "-4"] shape with Neg _ -> not_intro th | _ -> th } )
  | Conj (p, q) ->
      Some
        ( env,
          { premises = [ { sq with goal = p }; { sq with goal = q } ];
            build = fun _ ths ->
              let a, b = two ths in
              conj a b } )
  | Imp (p, q) ->
      Some (env, { premises = [ { sq with asms = p :: sq.asms; goal = q } ]; build = fun e ths -> discharge (instantiate e p) (one ths) })
  | Neg p ->
      Some
        ( env,
          { premises = [ { sq with asms = p :: sq.asms; goal = falsity_term } ];
            build = fun e ths -> not_intro (discharge (instantiate e p) (one ths)) } )
  | Eq (p, q) when type_equal (type_of p) prop_type && Option.is_none (unify env p q) -> Some (equivalence_goal env sq p q)
  | Forall (v, b) ->
      let env, c = new_param env (type_of v) in
      Some (env, { premises = [ { sq with goal = substitute [ (c, to_variable v) ] b } ]; build = fun e ths -> generalise (instantiate e c) (one ths) })
  | _ -> None

(** The left rules for an implication, by the shape of its antecedent.
    Each replaces the assumption by a simpler one, so the assumption is
    never needed twice.  An antecedent that is itself an implication, or a
    universal, or an atom that only unification matches, is a choice, and is
    left to {!choose_rule}. *)
let imp_left env sq imply rest ant c : (env * step) option =
  (* Any other antecedent can only be one already assumed. *)
  match[@warning "-4"] connective (head env ant) with
  | Truth ->
      Some (env, { premises = [ { sq with asms = c :: rest } ]; build = fun e ths -> cut_hypothesis (modus_ponens (imply e) truth) (one ths) })
  | Falsity -> Some (env, { premises = [ { sq with asms = rest } ]; build = fun _ ths -> one ths })
  | Conj (a1, a2) ->
      Some
        ( env,
          { premises = [ { sq with asms = make_implication (a1, implies (a2, c)) :: rest } ];
            build = fun e ths ->
              let x = instantiate e a1 and y = instantiate e a2 in
              let lemma = discharge x (disch_imp ~consequent:c y (modus_ponens (imply e) (conj (assumption x) (assumption y)))) in
              cut_hypothesis lemma (one ths) } )
  | Disj (a1, a2) ->
      Some
        ( env,
          { premises = [ { sq with asms = implies (a1, c) :: implies (a2, c) :: rest } ];
            build = fun e ths ->
              let x = instantiate e a1 and y = instantiate e a2 in
              let l1 = disch_imp ~consequent:c x (modus_ponens (imply e) (left_disjunction (assumption x) y)) in
              let l2 = disch_imp ~consequent:c y (modus_ponens (imply e) (right_disjunction x (assumption y))) in
              cut_hypothesis l1 (cut_hypothesis l2 (one ths)) } )
  | Eq (a1, a2) when type_equal (type_of a1) prop_type ->
      Some
        ( env,
          { premises = [ { sq with asms = make_implication (make_implication (a1, a2), implies (make_implication (a2, a1), c)) :: rest } ];
            build = fun e ths ->
              let x = instantiate e (make_implication (a1, a2)) and y = instantiate e (make_implication (a2, a1)) in
              let lemma =
                discharge x (disch_imp ~consequent:c y (modus_ponens (imply e) (implication_antisymmetry_rule (assumption x) (assumption y))))
              in
              cut_hypothesis lemma (one ths) } )
  | Exists (v, b) ->
      (* [(∃x. P x) ⇒ c] becomes [∀x. P x ⇒ c], bound by a fresh parameter.
         The theorem generalises that name again once every metavariable is
         settled, so it must be one no metavariable can come to mention:
         avoiding the present sequent is not enough, since a metavariable
         may later stand for a variable of the problem that it does not
         show. *)
      let env, v' = new_param env (type_of v) in
      let body = substitute [ (v', to_variable v) ] b in
      Some
        ( env,
          { premises = [ { sq with asms = make_forall (v', implies (body, c)) :: rest } ];
            build = fun e ths ->
              let w = instantiate e v' and p = instantiate e body in
              let lemma =
                generalise w (disch_imp ~consequent:c p (modus_ponens (imply e) (exists (instantiate e ant) w (assumption p))))
              in
              cut_hypothesis lemma (one ths) } )
  | _ ->
      (* An antecedent already assumed: the implication becomes its
         consequent.  This is the only rule for an atomic antecedent, which
         is what makes the propositional search terminate.  The comparison
         is made under the metavariables fixed so far: once an earlier
         choice has settled one, an antecedent mentioning it is as plainly
         assumed as one that never had it. *)
      if List.exists (fun b -> equal env b ant) rest then
        Some
          ( env,
            { premises = [ { sq with asms = c :: rest } ];
              build = fun e ths -> cut_hypothesis (modus_ponens (imply e) (assumption (instantiate e ant))) (one ths) } )
      else
        (* So is an equation whose sides are already the same: reflexivity
           proves it without fixing anything. *)
        (* Only a reflexive equation discharges the antecedent. *)
        match[@warning "-4"] connective (head env ant) with
        | Eq (l, r) when equal env l r ->
            Some
              ( env,
                { premises = [ { sq with asms = c :: rest } ];
                  build = fun e ths -> cut_hypothesis (modus_ponens (imply e) (reflexive (left_side (instantiate e ant)))) (one ths) } )
        | _ -> None

(** An assumed equation that {!Search.eliminable} accepts is used up by
    substitution: its variable is replaced in the goal and every other
    assumption, the equation itself kept, as {!Blast} does on a branch.
    Rewriting with an assumption is intuitionistic, and without it nothing
    else here would prove [P x] from [x = c] and [P c]. *)
let substitute_equation env sq a l r rest : (env * step) option =
  match eliminable env l r with
  | None -> None
  | Some (x, t, flipped) ->
      let rest = List.map (instantiate env) rest and goal = instantiate env sq.goal in
      if not (List.exists (is_free_in x) (goal :: rest)) then None
      else
        let env, z = new_param env (type_of x) in
        let templates = List.map (fun f -> if is_free_in x f then Some (f, template x z f) else None) rest in
        let replaced p = substitute [ (t, to_variable z) ] p in
        let asms = a :: List.map2 (fun f p -> match p with Some (_, p) -> replaced p | None -> f) rest templates in
        let goal_template = template x z goal in
        Some
          ( env,
            { premises = [ { sq with asms; goal = replaced goal_template } ];
              build = fun e ths ->
                let equation = assumption (instantiate e a) in
                let equation = if flipped then sym equation else equation in
                let th = equality_modus_ponens (sym (rewriting e z goal_template equation)) (one ths) in
                List.fold_left
                  (fun th -> function
                    | None -> th
                    | Some (f, p) -> cut_hypothesis (equality_modus_ponens (rewriting e z p equation) (assumption (instantiate e f))) th)
                  th templates } )

(** The cases of an assumption [∀thesis. (∀x. A x ⇒ thesis) ⇒ … ⇒ thesis],
    the shape of an [obtains] theorem: the variable [thesis] and, for each
    case, its variables and antecedents; [None] for any other formula.

    Such an assumption says exactly the disjunction of its cases, each the
    existential of its antecedents, so it is used as that disjunction
    would be, by the invertible left rules for [∨] and [∃], and nothing is
    lost.  Left to the choices, it waited behind every universal fact that
    could conclude the goal, its own conclusion matching any goal: an
    [obtain]'s continuation was tried first and its antecedents searched
    for to the full depth, although the cases' antecedents settle them. *)
let elimination_cases env a =
  (* Only a universal over a proposition is an elimination scheme. *)
  match[@warning "-4"] connective (head env a) with
  | Forall (thesis, body) when type_equal (type_of thesis) prop_type ->
      let rec spine cases tm =
        match as_implication tm with Some (case, rest) -> (
            match Thesis.case thesis case with
            | Some case -> spine (case :: cases) rest
            | None -> None)
        | None -> if alpha_equal tm thesis then Some (thesis, List.rev cases) else None
      in
      spine [] body
  | _ -> None

(** The sequents {!elimination_cases} leaves of the assumption [a] and the
    rest [rest]: one for each case, its variables taken at fresh
    parameters and its antecedents assumed; and how a proof of the goal
    from each proves it from [a]. *)
let use_elimination env sq a rest (_, cases) : env * step =
  let env, opened =
    List.fold_left
      (fun (env, opened) (vars, ants) ->
        let env, params = List.fold_left (fun (env, ps) v -> let env, p = new_param env (type_of v) in (env, p :: ps)) (env, []) vars in
        let params = List.rev params in
        let sub = List.map2 (fun p v -> (p, to_variable v)) params vars in
        (env, (params, List.map (substitute sub) ants) :: opened))
      (env, []) cases
  in
  let opened = List.rev opened in
  ( env,
    { premises = List.map (fun (_, ants) -> { sq with asms = ants @ rest }) opened;
      build = fun e ths ->
        let goal = instantiate e sq.goal in
        List.fold_left modus_ponens (specialise goal (assumption (instantiate e a)))
          (List.map2
             (fun (params, ants) th ->
               let th = List.fold_right (fun ant th -> discharge (instantiate e ant) th) ants th in
               generalise_list (List.map (instantiate e) params) th)
             opened ths) } )

(** A goal that is a proposition variable [thesis], occurring in no rule and
    in no assumption but the clauses [∀xs. a₁ ⇒ … ⇒ aₙ ⇒ thesis] that
    conclude it, is the disjunction of the clauses' cases, each the
    existential of its antecedents, and with no such clause it is [⊥]
    ({!Thesis}).  It is the goal of an [obtain], whose continuation is that
    clause: the right rule dual to {!use_elimination}.

    Nothing is lost, so the rule is applied at once, and only while no
    assumption has a metavariable that a choice might yet bind to a term
    mentioning [thesis].  Left as it was, the clause concluded the goal
    whatever its variables, which only the parameters of an existential the
    other assumptions give can supply; its instance was taken towards the
    goal at every level, and a universal giving that existential was carried
    through its antecedents before the clause's antecedent could say at
    which instance, where the existential goal takes it at once at the
    instance the goal makes of its conclusion. *)
let thesis_goal env sq : (env * step) option =
  let thesis = head env sq.goal in
  match Thesis.clauses env thesis ~rules:(List.map (fun (rule, _, _) -> rule) sq.rules) sq.asms with
  | None -> None
  | Some (clauses, others) ->
      Some
        ( env,
          { premises = [ { sq with asms = others; goal = Thesis.disjunction thesis clauses } ];
            build = fun e ths -> Thesis.prove thesis (List.map (instantiate e) clauses) (one ths) } )

let concat_map_splits control f values =
  let rec walk prefix choices = function
    | [] -> List.rev choices
    | value :: rest ->
        scan control;
        let remainder () = List.fold_left (fun tail item -> scan control; item :: tail) rest prefix in
        let more = f value remainder in
        walk (value :: prefix) (List.rev_append more choices) rest in
  walk [] [] values

(** The left rules, all but splitting a disjunction when [splitting] is
    false, and only that when it is true. *)
let safe_asm ~splitting control env sq : (env * step) option =
  let use a e = assumption (instantiate e a) in
  first_split ~step:(fun () -> scan control)
    (fun a rest ->
      (* Every other assumption has no safe rule. *)
      match[@warning "-4"] connective (head env a) with
      | Disj (p, q) when splitting ->
          let rest = rest () in
          Some
            (consuming a
               ( env,
                 { premises = [ { sq with asms = p :: rest }; { sq with asms = q :: rest } ];
                   build = fun e ths ->
                     let x, y = two ths in
                     disj_cases (use a e) x y } ))
      | Forall _ when splitting -> (
          match elimination_cases env a with
          | Some ((_, _ :: _ :: _) as cases) -> Some (use_elimination env sq a (rest ()) cases)
          | _ -> None)
      | _ when splitting -> None
      | Forall _ -> (
          match elimination_cases env a with
          | Some ((_, ([] | [ _ ])) as cases) -> Some (use_elimination env sq a (rest ()) cases)
          | _ -> None)
      | Disj _ -> None
      | Eq (l, r) when not (type_equal (type_of l) prop_type) -> substitute_equation env sq a l r (rest ())
      | Falsity -> Some (env, { premises = []; build = fun e _ -> contradiction (instantiate e sq.goal) (use a e) })
      | Truth -> Some (env, { premises = [ { sq with asms = rest () } ]; build = fun _ ths -> one ths })
      | Conj (p, q) ->
          Some
            (consuming a
               ( env,
                 { premises = [ { sq with asms = p :: q :: rest () } ];
                   build = fun e ths ->
                     let th = use a e in
                     cut_hypothesis (left_conjunct th) (cut_hypothesis (right_conjunct th) (one ths)) } ))
      | Exists (v, b) ->
          let env, c = new_param env (type_of v) in
          Some
            (consuming a
               ( env,
                 { premises = [ { sq with asms = substitute [ (c, to_variable v) ] b :: rest () } ];
                   build = fun e ths -> choose (instantiate e c) (use a e) (one ths) } ))
      | Eq (p, q) when type_equal (type_of p) prop_type ->
          Some
            (consuming a
               ( env,
                 { premises = [ { sq with asms = make_implication (p, q) :: make_implication (q, p) :: rest () } ];
                   build = fun e ths ->
                     let f, b = equality_implication_rule (use a e) in
                     cut_hypothesis f (cut_hypothesis b (one ths)) } ))
      | _ -> (
          match as_imp env a with
          | Some (ant, c, imply) -> Option.map (consuming a) (imp_left env sq imply (rest ()) ant c)
          | None -> None))
    sq.asms

(** A goal that is already assumed is closed outright. *)
let assumed control env sq : (env * step) option =
  if List.exists (fun a -> scan control; equal env a sq.goal) sq.asms then
    Some (env, { premises = []; build = fun e _ -> assumption (instantiate e sq.goal) })
  else None

(** A goal that the rules would take apart into several, a conjunction or an
    equivalence, but that a universal concludes whole, is closed by that
    universal ({!Instances.close_whole}).  Nothing is chosen, so the rule
    cannot lose a proof. *)
let settled control env sq : (env * step) option =
  Option.map
    (fun (env, proof) -> (env, { premises = []; build = fun e _ -> proof e }))
    (close_whole control env ~engine:"iprover" ~rules:sq.rules ~asms:sq.asms sq.goal)

(** The assumptions are taken apart before the goal, all but a disjunction,
    whose split would take the goal apart twice over: what they give may be
    the goal itself, as [B] is from [A ⇔ B] and [A], and taking a goal apart
    that is already assumed only makes as many goals of it, each to be found
    again among the assumptions' parts. *)
let safe control env sq =
  let ( <|> ) r f = match r with Some _ -> r | None -> f () in
  assumed control env sq
  <|> (fun () -> safe_asm ~splitting:false control env sq)
  <|> (fun () -> settled control env sq)
  <|> (fun () -> thesis_goal env sq)
  <|> (fun () -> safe_goal env sq)
  <|> fun () -> safe_asm ~splitting:true control env sq

(** How a universal is taken: only at the instance the goal makes of a
    conjunct of its conclusion whose antecedents the assumptions then
    settle; at the instance the goal makes of its conclusion or of any
    conjunct of it, and failing those as the assumptions alone instantiate
    it; or only as the assumptions instantiate it. *)
type direction = Settled | Directed | Undirected

(** How {!witnesses_matched_at_once} took an existential goal apart: a
    part the assumptions are to match, a conjunction of two, or an
    existential, as it was, opened at the metavariable for its witness. *)
type opened = Part | Both of opened * opened | Witness of term * term * opened

(** {2 The search}

    [solve control lim env sq sk] looks for a proof of [sq] using at most [lim]
    steps that involve a choice, and hands its success continuation the
    environment reached and a function building the theorem from the final
    environment.  The continuation answers [None] to ask for another proof,
    which is how the search backtracks. *)

let rec solve control lim env sq sk =
  Search_control.step control;
  tick control sq.watch;
  match safe control env sq with
  | Some (env, step) -> solve_all control lim env step.premises (fun env proofs -> sk env (assembled step proofs))
  | None -> unsafe control lim env sq sk

and solve_all control lim env sqs sk =
  match sqs with
  | [] -> sk env []
  | sq :: rest ->
      (* As in {!Blast}: a sequent proved in another way that binds the
         metavariables it shares with the rest alike leaves the rest to fail
         as it did. *)
      let failed = ref [] in
      solve control lim env sq (fun env' mk ->
          let reached = imprint env env' in
          if (match reached with Some imprint -> List.exists (equal_imprint imprint) !failed | None -> false) then None
          else
            let before = refused () in
            match solve_all control lim env' rest (fun env mks -> sk env (mk :: mks)) with
            | Some th -> Some th
            | None ->
                if refused () = before then Option.iter (fun imprint -> failed := imprint :: !failed) reached;
                None)

and unsafe control lim env sq sk =
  (* An assumed equation closes the goal read either way round: which side
     of an equation a fact or a rule happened to state first is no reason
     for a proof to fail. *)
  let flipped = reversed env sq.goal in
  let close =
    List.find_map
      (fun a ->
        scan control;
        let closed env' proof =
          if Search_control.tracing control then report control "close %s" (show (instantiate env' sq.goal));
          sk env' proof
        in
        let assumed e target = conform (instantiate e target) (assumption (instantiate e a)) in
        let direct () = Option.bind (unify env a sq.goal) (fun env' -> closed env' (fun e -> assumed e sq.goal)) in
        let reversed () =
          Option.bind flipped (fun g -> Option.bind (unify env a g) (fun env' -> closed env' (fun e -> sym (assumed e g))))
        in
        match direct () with Some th -> Some th | None -> reversed ())
      sq.asms
  in
  let reflexive () =
    match as_equation (head env sq.goal) with Some (l, r) -> (
        match unify env l r with
        | Some env -> sk env (fun e -> conform (instantiate e sq.goal) (reflexive (instantiate e l)))
        | None -> None)
    | None -> None
  in
  (* An equation between propositions whose sides unify, left whole by the
     safe rules for its reflexivity to be tried, falls back to its two
     implications once reflexivity leads to no proof. *)
  let equivalence () =
    match[@warning "-4"] connective (head env sq.goal) with
    | Eq (p, q) when type_equal (type_of p) prop_type ->
        let env, step = equivalence_goal env sq p q in
        solve_all control lim env step.premises (fun env proofs -> sk env (assembled step proofs))
    | _ -> None
  in
  match close with
  | Some th -> Some th
  | None -> (
      match reflexive () with
      | Some th -> Some th
      | None -> (
          match equivalence () with
          | Some th -> Some th
          | None -> if lim <= 0 then None else choose_rule control (lim - 1) env sq sk))

(** An existential goal [∃xs. a₁ ∧ … ∧ aₙ] whose conjuncts the assumptions
    match all at once, as {!Search.simultaneous} finds them, at
    metavariables for all of [xs]: closed in one choice, as an instance of
    a universal at the goal is closed whose antecedents the assumptions
    match together.  The goal {!thesis_goal} makes of an [obtain] is such
    an existential, of the conditions the obtained facts already state.
    Left to the witness rule, each existential took a choice, and a
    conjunct that is itself a universal or an implication was taken apart
    before it could meet the assumption it is, leaving an instance of that
    assumption to be chosen.

    A conjunct that is itself an existential, or a conjunction, is taken
    apart the same way, at metavariables for its own witnesses, and its
    parts matched with the rest: the assumption it restates was an
    existential too, which the left rules have already opened into its
    parts, so nothing matches it whole.  Matched whole, the condition
    [∃x ∈ S. P x] of an [obtain] beside the opened [x₀ ∈ S] and [P x₀]
    failed the whole goal, which was left to the witness rule, one
    witness a choice, with every universal in scope tried at each.

    A part that is a disjunction is matched whole, or by either disjunct:
    the assumption it restates was a disjunction too, which the left rules
    split into a case for each disjunct before the goal was met, so in
    each case only the disjunct that case assumes is there to match.
    Matched whole only, the condition [d = 1 ∨ d = -1] of an [obtain]
    beside the case [d₀ = 1] failed the whole goal in every case, and each
    was left to the witness rule.

    The left rules rewrite what they take apart in other ways too, and a
    condition that restates the assumption it came from meets only the
    pieces of it: an equivalence is two implications, an implication from
    a conjunction a curried one, [⊤] is gone.  So a part is matched against
    the assumptions the left rules took apart as they stood before
    ({!sequent.wholes}) as well as those that are left; an equivalence
    also by an assumption for each of its two implications; and [⊤] needs
    no match. *)
and witnesses_matched_at_once control env sq sk =
  let scope = params env (sq.goal :: sq.asms) in
  (* The goal taken apart at its existentials and conjunctions, and the
     parts left, in order. *)
  let rec open_goal env tm =
    match as_exists (head env tm) with
    | Some (v, b) ->
        let env, y = new_meta env scope (type_of v) in
        let env, shape, parts = open_goal env (substitute [ (y, to_variable v) ] b) in
        (env, Witness (head env tm, y, shape), parts)
    | None -> (
        match as_conjunction (head env tm) with
        | Some (p, q) ->
            let env, left, ps = open_goal env p in
            let env, right, qs = open_goal env q in
            (env, Both (left, right), ps @ qs)
        | None -> (env, Part, [ tm ]))
  in
  (* The proof of the goal, rebuilt along the existentials and the
     conjunctions taken apart, from the proofs of the parts in order. *)
  let rec rebuild shape proofs =
    match shape with
    | Part -> (
        match proofs with
        | proof :: proofs -> (proof, proofs)
        | [] -> Internal_error.violated "a conjunct of an existential lost its proof")
    | Both (left, right) ->
        let left, proofs = rebuild left proofs in
        let right, proofs = rebuild right proofs in
        ((fun e -> conj (left e) (right e)), proofs)
    | Witness (goal, y, body) ->
        let body, proofs = rebuild body proofs in
        ((fun e -> witnessed (instantiate e goal) (instantiate e y) (body e)), proofs)
  in
  (* What a part is matched against: the assumptions, and the assumptions
     the left rules took apart as they were stated. *)
  let candidates = sq.asms @ sq.wholes in
  (* The ways a part is matched: whole; a disjunction, by either disjunct,
     the proof weakened to the disjunction; an equivalence, by assumptions
     for each of its two implications, which the left rules may have left
     where they split an assumed equivalence; and [⊤] by nothing. *)
  let rec part_matchers env part =
    let whole = matchers env part candidates in
    (* Any other part is matched whole. *)
    match[@warning "-4"] connective (head env part) with
    | Truth -> [ (fun env -> Some (env, fun _ -> truth)) ]
    | Disj (p, q) ->
        let weakened weaken = List.map (fun matcher env -> Option.map (fun (env, proof) -> (env, weaken proof)) (matcher env)) in
        whole
        @ weakened (fun proof e -> left_disjunction (proof e) (instantiate e q)) (part_matchers env p)
        @ weakened (fun proof e -> right_disjunction (instantiate e p) (proof e)) (part_matchers env q)
    | Eq (p, q) when type_equal (type_of p) prop_type ->
        let first env implication =
          List.find_map (fun matcher -> scan control; matcher env) (matchers env implication candidates) in
        let halves env =
          Option.bind (first env (make_implication (p, q))) (fun (env, forward) ->
              Option.map (fun (env, backward) -> (env, fun e -> implication_antisymmetry_rule (forward e) (backward e)))
                (first env (make_implication (q, p)))) in
        whole @ [ halves ]
    | _ -> whole
  in
  let env, shape, parts = open_goal env sq.goal in
  Search.simultaneous control env (List.map (part_matchers env) parts) (fun matched proofs ->
      if Search_control.tracing control then report control "witnesses for %s, its conjuncts matched together" (show sq.goal);
      let proof, _ = rebuild shape proofs in
      sk matched proof)

(** The rules that choose: a disjunct, a witness, an instance of a
    universal, or an implication to apply whose antecedent is one of the two
    shapes the left rules cannot take apart.  Each costs one of the steps
    the search is allowed. *)
and choose_rule control lim env sq sk =
  (* Taken once here, for every chain below, rather than at each. *)
  let distinct_asms = distinct env sq.asms in
  let goal_rules =
    (* Only a disjunction or an existential offers a choice of right rule. *)
    match[@warning "-4"] connective (head env sq.goal) with
    | Disj (p, q) ->
        [ (fun () ->
            if Search_control.tracing control then report control "left disjunct of %s" (show sq.goal);
            solve control lim env { sq with goal = p } (fun e mk -> sk e (fun e -> left_disjunction (mk e) (instantiate e q))));
          (fun () ->
            if Search_control.tracing control then report control "right disjunct of %s" (show sq.goal);
            solve control lim env { sq with goal = q } (fun e mk -> sk e (fun e -> right_disjunction (instantiate e p) (mk e))))
        ]
    | Exists _ ->
        [ (fun () -> witnesses_matched_at_once control env sq sk);
          (fun () ->
            (* The whole existential prefix is opened at once, for one
               step, as a universal's is: a witness a binder at a time took
               one of the steps the bound allows for each, with every rule in
               scope tried behind each. *)
            let scope = params env (sq.goal :: sq.asms) in
            let rec open_prefix env goal =
              match as_exists (head env goal) with
              | None -> (env, goal, fun _ proof -> proof)
              | Some (v, b) ->
                  let env, y = new_meta env scope (type_of v) in
                  let env, body, wrap = open_prefix env (substitute [ (y, to_variable v) ] b) in
                  (env, body, fun e proof -> witnessed (instantiate e goal) (instantiate e y) (wrap e proof))
            in
            let env, body, wrap = open_prefix env sq.goal in
            if Search_control.tracing control then report control "witnesses for %s" (show sq.goal);
            solve control lim env { sq with goal = body } (fun e mk -> sk e (fun e -> wrap e (mk e))))
        ]
    | _ -> []
  in
  (* A universal is instantiated at its whole quantifier prefix at once,
     for one step, as {!Blast} does: instantiating one binder at a time
     would charge a rule over [n] variables [n] of the steps the bound
     allows, and every universal on the left, relevant or not, would then
     be tried at each of them. *)
  let instance ?(direction = Undirected) a () =
    note_instance sq.watch;
    let half = List.memq a sq.halves in
    let { env; ps; universal = a; supplied; body; specialised } = open_universal env ~rules:sq.rules ~scope:(sq.goal :: sq.asms) a in
    match as_imp env body with
    | Some (ant, c, _) when supplied && elimination_rule a ->
        (* A supplied rule concluding its own thesis, whatever the goal, is
           an elimination rule, and is used as one: by elim-resolution, its
           major premise matched against an assumption as it is
           instantiated, for one step.  Instantiated on its own, a rule that
           concludes anything would be taken at every level of the search,
           used or not, and its major premise matched for another step. *)
        try_each
          (List.map
             (fun (env, proof) () ->
               if Search_control.tracing control then report control "instance of %s" (show a);
               solve control lim env { sq with asms = c :: sq.asms } (fun e mk ->
                   sk e (fun e -> cut_hypothesis (modus_ponens (specialised e) (proof e)) (mk e))))
             (ways control env ant sq.asms))
    | _ ->
        (* A universal that could conclude the goal is first taken at the
           instance the goal makes of its conclusion: what that fixes may
           settle its antecedents, as [∀u v. (∃c y. y ∈ T ∧ u = f y c) ⇒ …
           ⇒ (∃c y. y ∈ T ∧ g u v = f y c)] beside [y₀ ∈ T] and [y₁ ∈ T]
           is settled by the goal [∃c y. y ∈ T ∧ g (f y₀ c₀) (f y₁ c₁) = f
           y c], where neither membership alone tells [y₀] from [y₁]. A
           missing antecedent may come from another supplied universal:
           keep the directed residual implication so its atoms connect
           that rule, rather than discarding the goal's instantiation.

           A conclusion that is a conjunction offers each conjunct as well,
           past the conjunct's own antecedents and universals, as the goal
           will have been taken apart into them: [∀u c v. … ⇒ R u v ∧ (R a
           u ⇒ S u v)] is taken at the instance the goal [R u v], or the
           goal [S u v], makes of it. Such an instance is used backwards,
           for that conjunct alone: what the assumptions leave of its
           antecedents, and the conjunct's own antecedents, are proved in
           place of the goal. Assumed whole instead, it would leave the goal
           to be searched for again beside it, at every level.

           Several helpers of one induction conclude conjunctions of the
           same shape, so a goal meets a conjunct of each: [?x ∈ conv(?S)]
           of the base case's helper and [t • x + (1 - t) • y ∈ conv(?S)]
           of the step's. Only the step's has antecedents the assumptions
           settle; the base case's leaves [t • x + (1 - t) • y ∈ S] to
           prove, which nothing proves, and searching for it to the full
           depth first at each such goal exhausted the budget. So the
           conjuncts of every universal whose antecedents the assumptions
           settle are tried first ({!Settled}), and only then those that
           leave antecedents to prove. *)
        (* The antecedents {!chain} left undecided, each matching more than
           one assumption, may still be matched all at once, when together
           they say which assumption each needs: the conditions of an
           [obtain] beside the facts of a configuration fix one another's
           variables.  Where the instance concludes the goal, each way of
           matching every antecedent together, as {!matches} offers them,
           closes the goal outright, as {!Search.simultaneous} finds them,
           before the instance is left to match them one choice at a time.
           An antecedent no assumption matches, one to be proved, leaves
           nothing to match together and costs one look at the
           assumptions. *)
        let matched_at_once env formula proof =
          let rec split env ants tm =
            let tm = head env tm in
            (* Anything else ends the antecedents. *)
            match[@warning "-4"] connective tm with
            | Imp (ant, c) when not (flexible env ant) -> split env (ant :: ants) c
            | _ -> (List.rev ants, tm) in
          match split env [] formula with
          | [], _ -> None
          | ants, tm -> (
              match unify env tm sq.goal with
              | None -> None
              | Some env ->
                  Search.simultaneous control env (List.map (fun ant -> matchers env ant sq.asms) ants) (fun env proofs ->
                      if Search_control.tracing control then report control "instance of %s at the goal, its antecedents matched together" (show a);
                      sk env (fun e ->
                          conform (instantiate e sq.goal) (List.fold_left (fun th discharged -> modus_ponens th (discharged e)) (proof e) proofs)))) in
        let whole () =
          match unify env (consequent env body) sq.goal with
          | None -> None
          | Some env ->
              let env, formula, proof = chain control env ps distinct_asms body specialised in
              match unify env formula sq.goal with
              | Some env ->
                  if Search_control.tracing control then report control "instance of %s at the goal" (show a);
                  sk env (fun e -> conform (instantiate e sq.goal) (proof e))
              | None -> (
                  match matched_at_once env formula proof with
                  | Some th -> Some th
                  | None ->
                      if assumed_instance env sq formula then None
                      else (
                        if Search_control.tracing control then report control "instance of %s towards the goal" (show a);
                        solve control lim env (assume_instance env sq formula) (fun e mk ->
                            sk e (fun e -> cut_hypothesis (proof e) (mk e))))) in
        let conjunct ~settled (index, (env, candidate, _, _)) () =
          match unify env candidate sq.goal with
          | None -> None
          | Some env ->
              let env, formula, proof = chain control env ps distinct_asms body specialised in
              let settles = is_conjunction (head env formula) in
              if settles <> settled then None
              else
                match List.nth_opt (routes env ps formula) index with
                | None -> None
                | Some (env, leaf, antecedents, build) ->
                match unify env leaf sq.goal with
                | None -> None
                | Some env ->
                    if Search_control.tracing control then report control "instance of %s at a conjunct" (show a);
                    solve_all control lim env (List.map (fun ant -> { sq with goal = ant }) antecedents) (fun e mks ->
                        sk e (fun e -> conform (instantiate e sq.goal) (build e (proof e) (List.map (fun mk -> mk e) mks)))) in
        let candidates =
          if is_conjunction (consequent env body) then List.mapi (fun index route -> (index, route)) (routes env ps body)
          else [] in
        (* An instance whose next antecedent is an atom {!chain} could not
           discharge, matching no assumption or several, is first taken at
           each assumption it does match, what is left of it chained again,
           within the one step that took the instance.  Assumed as an
           implication, its antecedent's match was a second choice, made at
           the next level: two steps for one, behind every rule in scope at
           each.  Two instances of [∀k f. f ∈ E k ⇒ index f = k] beside [x ∈
           E i] and [x ∈ E j] show [i = j]: four levels that way, with the
           theory of sets in scope at each, against two.

           Those matches come before the implication and do not replace it,
           which is still assumed once none of them leads to a proof, so
           nothing the implication gave is lost.  Only as an assumption is
           it rewritten by an assumed equation: the instance of [∀p. A # m =
           p ++ [x] ⇒ e = (B, A)] matches nothing in the case [y = A], whose
           substitution has made [A # m = p₀ ++ [x]] into [y # m = p₀ ++
           [x]], until it is assumed and rewritten in the same way.  And an
           antecedent nothing matches yet, as [u ∈ W] of [∀u v. u ∈ W ⇒ v ∈
           W ⇒ u - v ∈ W] before the instances that show it, is matched by
           what a later step assumes. *)
        let rec matched_instance env formula proof k =
          let implication =
            (* Only an implication or a negation has an antecedent. *)
            match[@warning "-4"] connective (head env formula) with
            | Imp (ant, c) -> Some (ant, c, proof)
            | Neg b -> Some (b, falsity_term, fun e -> not_elim (proof e))
            | _ -> None in
          match implication with
          | Some (ant, c, imply) when atomic env ant && not (flexible env ant) -> (
              (* A way that leaves the metavariables as another does is not
                 taken again: the matches of one antecedent each start
                 another chain, which matches the antecedents after it, so
                 that [n] antecedents of [k] matches each made [kⁿ] searches
                 for one step, whatever the duplicate assumptions among
                 them.  Each search so started is charged as any other. *)
              let matched =
                try_each
                  (List.map
                     (fun (env, discharged) () ->
                       let env, formula, proof =
                         chain control env ps distinct_asms c (fun e -> modus_ponens (imply e) (discharged e)) in
                       matched_instance env formula proof k)
                     (ways control env ant sq.asms)) in
              match matched with Some th -> Some th | None -> k env formula proof)
          | _ -> k env formula proof in
        (* A direction of an equivalence is taken this way only where the
           assumptions discharge every antecedent and leave a fact.  An
           instance left an implication or a denial is what the
           equivalence's own instance gives, split by the left rules into
           both directions at once; and the left rules consume it, so it is
           not remembered among those [taken] but offered again at every
           level, each time one more choice for nothing new.  A search with
           no proof, over an equivalence specialised at two carriers, went
           past its step budget that way. *)
        let undirected () =
          let env, formula, proof = chain control env ps distinct_asms body specialised in
          let consumed = let shape = head env formula in is_implication shape || is_negation shape in
          if (half && consumed) || assumed_instance env sq formula then None
          else
            matched_instance env formula proof (fun env formula proof ->
                if assumed_instance env sq formula then None
                else (
                  if Search_control.tracing control then report control "instance of %s" (show a);
                  solve control lim env (assume_instance env sq formula) (fun e mk ->
                      sk e (fun e -> cut_hypothesis (proof e) (mk e))))) in
        match direction with
        | Settled -> try_each (List.map (conjunct ~settled:true) candidates)
        | Directed -> try_each ((whole :: List.map (conjunct ~settled:false) candidates) @ [ undirected ])
        | Undirected -> undirected ()
  in
  (* Of the universals, those that could conclude the goal come first, by
     their conclusion or a conjunct of it: a fact with nothing to say about
     the goal would otherwise be explored, to the full depth, before the one
     the proof needs. *)
  let concludes a =
    let rec conclusions env tm =
      (* Anything else is a single conclusion. *)
      match[@warning "-4"] connective tm with
      | Forall (v, b) ->
          let env, y = new_meta env [] (type_of v) in
          conclusions env (substitute [ (y, to_variable v) ] b)
      | Imp (_, q) -> conclusions env q
      | Conj (p, q) ->
          let env, ps = conclusions env p in
          let env, qs = conclusions env q in
          (env, ps @ qs)
      | _ -> (env, [ tm ])
    in
    let env, cs = conclusions env (head env a) in
    let goal = instantiate env sq.goal in
    connects env (index env [ goal ]) cs
  in
  let connected =
    match sq.rules with
    | [] -> []
    | rules ->
        let env, known = atoms env (params env (sq.goal :: sq.asms)) (sq.goal :: sq.asms) in
        let known = index env known in
        List.filter_map (fun (a, xs, _) ->
            match xs with None -> Some a | Some xs -> if connects env known xs then Some a else None) rules
  in
  let universal a = is_forall (head env a) in
  let leading = List.filter (fun a -> universal a && concludes a) (sq.asms @ connected) in
  (* After those, the assumptions come before the supplied rules: they are
     the goal's own premises and the facts chained into it, where the rules
     are every introduction and elimination rule the theory registers that
     connects to the sequent.  Behind those rules, an assumption the proof
     needed at each of a few levels, a universal premise to instantiate or
     an implication to apply, was reached only once every combination of
     the rules had been tried at the levels above it. *)
  let rule_instances = List.filter_map (fun a -> if List.memq a leading then None else Some (instance a)) connected in
  let asm_rules =
    List.map (instance ~direction:Settled) leading
    @ List.map (instance ~direction:Directed) leading
    @ concat_map_splits control
      (fun a rest ->
        if is_forall (head env a) then (if List.memq a leading then [] else [ instance a ])
        else (
            match as_imp env a with
            | None -> []
            | Some (ant, c, imply) ->
                let rest = rest () in
                (match as_imp env ant with
                | Some (a1, a2, _) ->
                    (* Dyckhoff's rule for a nested implication: prove the
                       inner consequent from the inner antecedent, with the
                       outer implication available in the weaker form
                       [a2 ⇒ c]. *)
                    [ (fun () ->
                        if Search_control.tracing control then report control "apply %s" (show a);
                        solve control lim env { sq with asms = a1 :: implies (a2, c) :: rest; goal = a2 } (fun e mk1 ->
                            solve control lim e { sq with asms = c :: rest } (fun e mk2 ->
                                sk e (fun e ->
                                    let x = instantiate e a1 and y = instantiate e a2 in
                                    let th = imply e in
                                    let inner_form = fst (destruct_implication (conclusion th)) in
                                    let in_form th = in_form_of inner_form th in
                                    let weaker = disch_imp ~consequent:c y (modus_ponens th (in_form (disch_imp ~consequent:a2 x (assumption y)))) in
                                    let inner = cut_hypothesis weaker (disch_imp ~consequent:a2 x (mk1 e)) in
                                    cut_hypothesis (modus_ponens th (in_form inner)) (mk2 e)))))
                    ]
                | None -> (
                    if is_forall (head env ant) then
                        (* The one antecedent no left rule takes apart: prove
                           it outright, then use the consequent.  A
                           consequent that is only a metavariable — the
                           thesis of an elimination rule — is used first
                           instead, where closing the goal with it fixes it
                           to the goal: the antecedent proved before would
                           have for its conclusion a formula nothing yet
                           determines, which every rule concludes. *)
                        let apply antecedent_first =
                          if Search_control.tracing control then report control "apply %s" (show a);
                          let prove_ant env k = solve control lim env { sq with goal = ant } k in
                          let use_c env k = solve control lim env { sq with asms = c :: rest } k in
                          let build mk1 mk2 e = cut_hypothesis (modus_ponens (imply e) (mk1 e)) (mk2 e) in
                          if antecedent_first then
                            prove_ant env (fun e mk1 -> use_c e (fun e mk2 -> sk e (build mk1 mk2)))
                          else use_c env (fun e mk2 -> prove_ant e (fun e mk1 -> sk e (build mk1 mk2)))
                        in
                        [ (fun () -> apply (not (flexible env c))) ]
                    else
                        (* Matched when tried, not when the rules are listed:
                           every implication among the assumptions is listed
                           at every node, and most nodes close before one is
                           reached. *)
                        [ (fun () ->
                            try_each
                              (List.map
                                 (fun (env, proof) () ->
                                   if Search_control.tracing control then report control "apply %s" (show a);
                                   solve control lim env { sq with asms = c :: rest } (fun e mk ->
                                       sk e (fun e -> cut_hypothesis (modus_ponens (imply e) (proof e)) (mk e))))
                                 (ways control env ant rest)))
                        ]))))
      sq.asms
  in
  try_each (goal_rules @ asm_rules @ rule_instances)

(** {2 The tactic} *)

open Tactics

(** A universal equivalence [∀x. a x ⇒ (p x ⇔ q x)], its antecedents and
    universals in any order, as its two directions [∀x. a x ⇒ p x ⇒ q x]
    and [∀x. a x ⇒ q x ⇒ p x]; [None] for any other theorem.  Taken whole,
    such a fact is instantiated and its instance split into the two
    implications only once assumed, so nothing used it forwards from what
    the assumptions settle: with [∀I. P I ⇔ Q I] and [∀I. Q I ⇔ R I] beside
    [P I], the goal [R I] took an instance of each, then a choice to apply
    each implication at an assumption, four steps along a branch where
    every other universal in scope was tried at each, where the
    directions give [Q I] and then [R I] by {!Instances.chain}, one step
    each.  An equivalence with no universal in front is left as it is: the
    left rules already split it as they meet it.  The equivalence is kept
    beside its directions, as an assumption or a rule like any other, and
    a direction is used forwards only where it gives a fact
    ({!sequent.halves}). *)
let directions th =
  let rec go avoid bound th =
    (* Nothing else can be opened or split. *)
    match[@warning "-4"] connective (conclusion th) with
    | Forall _ ->
        let vs, th = Logic.specialise_all_variables avoid th in
        Option.map (List.map (generalise_list vs)) (go (vs @ avoid) (vs @ bound) th)
    | Imp (a, _) -> Option.map (List.map (discharge a)) (go avoid bound (undischarge th))
    | Eq (p, q) when type_equal (type_of p) prop_type ->
        (* A side that is itself a universal variable, as in
           [∀p. lift (drop p) ⇔ p], would make one direction conclude
           every goal, instantiating its antecedent with the goal itself
           and so feeding the search ever larger goals.  Such an
           equivalence is kept whole, where it concludes only an
           equivalence. *)
        let open_side t = List.exists (alpha_equal (fst (strip_applications t))) bound in
        if open_side p || open_side q then None
        else
          let forward, backward = equality_implication_rule th in
          Some [ forward; backward ]
    | _ -> None
  in
  if is_forall (conclusion th) then go [ conclusion th ] [] th else None

(** The greatest number of steps involving a choice the search may take
    along one branch; it works up to this, a step at a time. *)
let iprover ?(depth = 8) ?control ?(dictionaries = Dictionary_matching.no_dictionaries) ?inhabitant ths : tactic =
 fun original ->
  Mechanism_usage.(note_engine Intuitionistic_search);
  Proof_trace.span Proof_trace.Engine "iprover" ~detail:(fun () -> show original.w) @@ fun () ->
  if depth < 0 then invalid_arg "search depth must be nonnegative";
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  if Search_control.tracing control then report control "start (depth %d)" depth;
  Search_control.poll control;
  let ths, gl, restore = canonical_forms ~control dictionaries ths original in
  let ths, beyond = within_bound gl ths in
  (* Each universal equivalence is preceded by its two directions, which
     are marked as such. *)
  let expand ths =
    List.concat_map (fun th ->
        match directions th with
        | Some ds -> List.map (fun d -> (d, true)) ds @ [ (th, false) ]
        | None -> [ (th, false) ]) ths in
  let asl = expand (List.map snd gl.asl) and ths = expand ths in
  let available = List.map fst (asl @ ths) in
  let env = new_env ((gl.w :: gl.ctx) @ List.map conclusion available) in
  let env, facts =
    List.fold_left
      (fun (env, acc) th ->
        let env, f = fact env th in
        (env, f :: acc))
      (env, []) available
  in
  let facts = List.rev facts in
  (* The goal's own assumptions, universal or not, are assumptions of the
     sequent; the universals among the supplied theorems are its rules. *)
  let own = List.take (List.length asl) facts in
  let supplied = List.drop (List.length asl) facts in
  let halves = List.concat (List.map2 (fun f (_, half) -> if half then [ f.formula ] else []) facts (asl @ ths)) in
  let rules, others = List.partition (fun f ->
      not (List.is_empty f.flexible) || (is_forall f.formula)) supplied in
  let env, rules =
    List.fold_left
      (fun (env, acc) f ->
        let env, xs = atoms env [] [ f.formula ] in
        let anchored = List.exists (fun x -> not (is_meta env (fst (strip_applications x)))) xs in
        (env, (f.formula, (if anchored then Some xs else None), f) :: acc))
      (env, []) rules
  in
  let watch = progress control ~engine:"iprover" in
  let sq = { asms = List.map (fun f -> f.formula) (own @ others); goal = gl.w; rules = List.rev rules; halves; watch; taken = []; wholes = [] } in
  (* A fact is discharged only where the proof really rests on it, so an
     unused premise does not raise the grade of the result. *)
  let discharge _ th = Search.discharge_by_facts facts th in
  (* A witness the search never fixed would be a free variable of its own,
     which is exactly what a type with no elements may not supply.  It is
     given an inhabitant of its type where one is known ({!Search.inhabit});
     otherwise the proof is rejected and the search goes on looking.  Any
     other refusal while the theorem is built is a bug, and is not taken for
     a failed branch. *)
  let undetermined = ref false in
  let inhabitant = Option.value inhabitant ~default:(context_inhabitant gl) in
  let ours v = List.exists (fun w -> alpha_equal v w) gl.ctx in
  let finish e mk =
    let th = reconstruct "iprover" (fun () -> inhabit e ~inhabitant ~ours (discharge e (mk e))) in
    if List.for_all ours (context th) then Some th
    else (
      undetermined := true;
      refuse ();
      None)
  in
  let round d = begin_round watch ~round:d ~bound:depth; solve control d env sq finish in
  match (try deepen ~depth round with Search_control.Resource_limit limit -> exhausted control watch limit) with
  | None ->
      no_proof "iprover" gl ~beyond
        (long_search control watch
           (if !undetermined then
              "iprover: no proof found; an existential goal was left without a witness, which an empty type cannot supply"
            else "iprover: no proof found"))
  | Some th -> conclude "iprover" original (restore th)

let lowering_steps = 2_000

let lower ?depth ?control ?dictionaries ?inhabitant ths (original : goal) th =
  let control = Search_control.resolve control in
  match Search_control.detached ~steps:lowering_steps (fun () -> iprover ?depth ~control ?dictionaries ?inhabitant ths original) with
  | Some ([], justify) ->
      let lower = justify [] in
      if World.leq (grade lower) (grade th) && not (World.leq (grade th) (grade lower)) then begin
        if Search_control.tracing control then
          report control "an intuitionistic proof lowers the grade of the classical one to %s" (World_name.name (grade lower));
        lower
      end
      else th
  | Some (_ :: _, _) | None -> th
  | exception Refusal.Refused {reason; _} ->
      if Search_control.tracing control then report control "no intuitionistic proof lowers the grade of the classical one: %s" reason;
      th
