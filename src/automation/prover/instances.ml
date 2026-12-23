[@@@warning "+4"]

(** Instances of universal facts, for the intuitionistic and the classical
    search.

    Both searches use a universal assumption or supplied fact by taking an
    instance of it at metavariables, and both need the same few things of
    that: to open its whole quantifier prefix, to carry the instance through
    the antecedents that exactly one assumption matches, and, before taking
    a goal apart, to ask whether one universal concludes it whole.  They are
    here so that the two searches cannot differ in what an instance is.

    Nothing is trusted: an instance is a function from the final
    substitution to a theorem built through the kernel. *)

open Kernel
open Syntax
open Conversion
open Logic
open Search

(** {1 Building blocks} *)

(** Charge one unit of work against the budget and poll for cancellation. *)
let scan control = Work_budget.step (); Search_control.poll control

(** An implication written so that every rule sees one shape: [x ⇒ ⊥] is
    written [¬x]. *)
let implies (x, y) = if alpha_equal y falsity_term then make_negation x else make_implication (x, y)

(** Whether a formula is, under the metavariables fixed so far, a
    metavariable applied to arguments: nothing yet says which formula it is,
    and it unifies with nearly any. *)
let flexible env p = is_meta env (fst (strip_applications (head env p)))

(** The theorem of [implies (x, consequent)], instantiated, from one of
    [consequent] under the hypothesis [x].  Both read the form from the
    consequent as the search wrote it: the instance of a formula [x ⇒ ?p]
    is [x ⇒ ⊥] once [?p] stands for [⊥], and a theorem [¬x] in its place
    is no proof of it, which the kernel finds only when it is used. *)
let disch_imp ~consequent x th = if alpha_equal consequent falsity_term then not_intro (discharge x th) else discharge x th

(** A theorem of [x ⇒ ⊥] or of [¬x] restated in the form [target] has, for a
    use where the kernel compares the two as they are.  An antecedent
    written [x ⇒ ⊥] keeps that form, while {!implies} and {!disch_imp}, given
    its parts, write [¬x]. *)
let in_form_of target th =
  let c = conclusion th in
  if alpha_equal c target then th
  else
    (* Only [¬ p] and [p ⇒ ⊥] convert to each other. *)
    match[@warning "-4"] (connective target, connective c) with
    | Imp (_, f), Neg _ when alpha_equal f falsity_term -> not_elim th
    | Neg _, Imp (_, f) when alpha_equal f falsity_term -> not_intro th
    | _ -> th

(** The ways an antecedent is matched, each a choice: by an assumption it
    unifies with, an equation either way round, or, an atomic equation, by
    reflexivity, which may determine a quantified argument, as in [(∀x. x =
    a ⇒ P) ⇒ P]; an argument that leaves without an inhabitant is rejected
    when the theorem is built.  An equivalence is not closed by
    reflexivity here: [lift ?a ⇔ lift ?b] would only ever be met by making
    its sides the same, whatever the assumptions say of either.  Each gives
    the environment reached and the antecedent's proof. *)
let matchers env ant asms : (env -> (env * (env -> thm)) option) list =
  let reflexive =
    (* Only an equation can be closed by reflexivity. *)
    match[@warning "-4"] connective (head env ant) with
    | Eq (l, r) when atomic env ant ->
        [ (fun env -> Option.map (fun env -> (env, fun e -> conform (instantiate e ant) (reflexive (instantiate e l)))) (unify env l r)) ]
    | _ -> []
  in
  (* The proof assumes the assumption as it is, restated as the antecedent
     unification made it equal to. *)
  let flipped =
    match reversed env ant with
    | None -> []
    | Some g ->
        List.map (fun b env ->
            Option.map (fun env -> (env, fun e -> sym (conform (instantiate e g) (assumption (instantiate e b))))) (unify env b g)) asms
  in
  reflexive
  @ List.map (fun b env -> Option.map (fun env -> (env, fun e -> conform (instantiate e ant) (assumption (instantiate e b)))) (unify env b ant)) asms
  @ flipped

(** The ways {!matchers} offers, each tried in the environment given. *)
let matches env ant asms : (unit -> (env * (env -> thm)) option) list =
  List.map (fun matcher () -> matcher env) (matchers env ant asms)

(** The assumptions of [asms] with each of those equal to an earlier one,
    under the metavariables fixed so far, left out. *)
let distinct env asms =
  List.rev (List.fold_left (fun acc a -> if List.exists (equal env a) acc then acc else a :: acc) [] asms)

(** The ways {!matchers} offers that lead somewhere different, the first
    [limit] of them: those whose matches leave the metavariables fixed as
    they were before alike are one way, whichever assumption, or whichever
    reading of an equation, made them, so that duplicate assumptions and a
    symmetric equation give one way and not two.  Each polls [control]. *)
let ways ?(limit = max_int) control env ant asms : (env * (env -> thm)) list =
  let rec go kept count = function
    | [] -> List.rev kept
    | _ when count >= limit -> List.rev kept
    | matched :: rest -> (
        Search_control.poll control;
        match matched () with
        | Some ((reached, _) as way) when not (List.exists (fun (other, _) -> same_effect env reached other) kept) ->
            go (way :: kept) (count + 1) rest
        | Some _ | None -> go kept count rest) in
  go [] 0 (matches env ant asms)

(** An instance of a universal, [tm] under the metavariables of [env] and
    proved by [proof], taken as far as it goes without a choice: an
    antecedent that exactly one assumption matches, as {!matches} offers
    them, is discharged and the consequent taken, and a universal
    consequent instantiated at its prefix, for as long as either applies.
    That holds of an antecedent of any shape, not only of an atom: [∀s.
    (∀i. ¬ r i ⇒ f s i = i) ⇒ D s ⇒ thesis], the premise of an [obtain],
    beside [∀i. ¬ r i ⇒ f s₀ i = i] and [D s₀], gives [thesis] in one
    step, and [∀i. ¬ r i ⇒ f s i = i] beside [¬ r x] gives [f s x = x].
    Left to the rules for a universal or a negated antecedent, the first
    would be proved afresh — a parameter, an instance of the assumed
    universal and a match, each a choice — and the second by Dyckhoff's
    rule for a nested implication, which fixes nothing of [i].  An
    atomic antecedent is discharged in no other way, so [∀i. i ∈ Y ⇒
    ∀x. x ∈ f i ⇒ P x i] beside [i ∈ Y] and [x ∈ f i] is used in one step,
    not four: its instance, the match of [i ∈ Y], the instance of [x] and
    the match of [x ∈ f i], each counted as a choice, would let every other
    universal in scope be tried at every one of them.  An antecedent that
    matches nothing yet, or more than one assumption, is passed over while
    the rest are matched, and tried again once they have fixed what they
    could: [∀y. y ∈ T ⇒ u = f y ⇒ C y] beside [y₀ ∈ T], [y₁ ∈ T] and
    [u = f y₁] gives [C y₁], the second antecedent telling the first which
    membership it needs.  Those still undecided are left to be matched as
    a choice, in the order they came, and where none after the first of
    them was discharged the chain stops there as before; the universal
    itself stays, to be instantiated afresh should an assumption it needs
    come later.

    An antecedent the left rules would take apart without a choice is taken
    apart here first, so that what it is made of is matched in the same
    step: [(∃y. B) ⇒ C] is read as [B ⇒ C] at a fresh metavariable for
    [y], as though [y] were one more variable of the prefix, and [(A ∧ B)
    ⇒ C] as [A ⇒ B ⇒ C].  So [∀x. (∃s. P s ∧ R x s) ⇒ C x] beside [P s]
    and [R x s] gives [C x] in one step, where the instance, the existential
    antecedent's own universal and the match of each conjunct would each
    have been a choice.

    Only the universal's own formula is taken apart this way.  A consequent
    that is a metavariable, as in [∀p. lift (g p) ⇒ p], one direction of
    [∀p. lift (g p) ⇔ p], concludes whatever a match makes it, and is left
    as it stands: beside [lift (g U)] for [U] that universal itself, the
    match makes the consequent [U], whose instance meets [lift (g U)] once
    more, without end, and every round a fresh metavariable charged to no
    budget.  Each universal the chain does take apart costs a search step
    of [control], and each match polls it. *)
let chain control env ps asms tm proof : env * term * (env -> thm) =
  let unique env ant =
    scan control;
    (* A third way settles it as the second does. *)
    match ways ~limit:2 control env ant asms with
    | [ found ] -> Some found
    | _ -> None in
  (* [deferred] are the antecedents passed over so far, newest first, each
     assumed in [proof]; [stopped] is where the chain would have stopped at
     the first of them, and [progressed] whether one after it has been
     discharged since; [within] is whether the walk has reached the value
     of a metavariable, which it does not take apart. *)
  let rec go within env deferred stopped progressed tm proof =
    let within = within || is_meta env tm in
    let tm = head env tm in
    (* The implication [tm] states, [¬b] being [b ⇒ ⊥], proved by [proof]. *)
    let implication =
      (* Only an implication or a negation has an antecedent. *)
      match[@warning "-4"] connective tm with
      | Imp (ant, c) -> Some (head env ant, c, proof)
      | Neg b -> Some (head env b, falsity_term, fun e -> not_elim (proof e))
      | _ -> None in
    let stop = Option.value stopped ~default:(env, tm, proof) in
    (* Every other formula ends the chain. *)
    match[@warning "-4"] connective tm, implication with
    | Forall _, _ when not within ->
        Search_control.step control;
        let rec prefix env proof tm =
          match as_forall tm with Some (v, b) ->
              let env, y = new_meta env ps (type_of v) in
              let instance = substitute [ (y, to_variable v) ] b in
              prefix env (fun e -> conform (instantiate e instance) (specialise (instantiate e y) (proof e))) instance
          | None -> go within env deferred stopped progressed tm proof in
        prefix env proof tm
    | _, Some (ant, c, imply) when (is_exists ant) ->
        let v, b = destruct_exists ant in
        let env, y = new_meta env ps (type_of v) in
        let body = substitute [ (y, to_variable v) ] b in
        go within env deferred stopped progressed (implies (body, c)) (fun e ->
            let p = instantiate e body in
            disch_imp ~consequent:c p (modus_ponens (imply e) (witnessed (instantiate e ant) (instantiate e y) (assumption p))))
    | _, Some (ant, c, imply) when is_conjunction ant ->
        let a1, a2 = destruct_conjunction ant in
        go within env deferred stopped progressed (make_implication (a1, implies (a2, c))) (fun e ->
            let x = instantiate e a1 and y = instantiate e a2 in
            discharge x (disch_imp ~consequent:c y (modus_ponens (imply e) (conj (assumption x) (assumption y)))))
    | _, Some (ant, c, imply) -> (
        match unique env ant with
        | Some (env, discharged) -> go within env deferred stopped (not (List.is_empty deferred)) c (fun e -> modus_ponens (imply e) (discharged e))
        | None ->
            go within env (ant :: deferred) (Some stop) progressed c (fun e -> modus_ponens (imply e) (assumption (instantiate e ant))))
    | _ -> settle env (List.rev deferred) stopped progressed tm proof
  (* The antecedents passed over are tried again once the rest have fixed
     what they could, and those still undecided are the antecedents of
     what is concluded, in the order they came. *)
  and settle env pending stopped progressed tm proof =
    let rec retry env kept progressed proof = function
      | [] -> (env, List.rev kept, progressed, proof)
      | ant :: rest -> (
          match unique env ant with
          | Some (env, discharged) -> retry env kept true (fun e -> cut_hypothesis (discharged e) (proof e)) rest
          | None -> retry env (ant :: kept) progressed proof rest) in
    let env, kept, progressed, proof = retry env [] progressed proof pending in
    match stopped with
    | Some stop when not progressed -> stop
    | _ ->
        let formula, proof = List.fold_right (fun ant (c, proof) ->
            (implies (ant, c), fun e -> disch_imp ~consequent:c (instantiate e ant) (proof e))) kept (tm, proof) in
        (env, formula, proof) in
  go false env [] None false tm proof

(** What the body of an instantiated universal concludes, past its
    antecedents. *)
let rec consequent env tm =
  match as_implication (head env tm) with Some (_, c) -> consequent env c
  | None -> head env tm

(** The ways a formula of implications, universals and conjunctions
    concludes each of its conjuncts, in order: for each, the conjunct with
    the universals on the way to it taken at new metavariables over [ps],
    the antecedents met on the way, and how a proof of the formula and
    proofs of those antecedents prove the conjunct under a final
    environment. *)
let rec routes env ps formula : (env * term * term list * (env -> thm -> thm list -> thm)) list =
  (* Every other formula is a single route, the formula itself. *)
  match[@warning "-4"] connective (head env formula) with
  | Imp (a, c) ->
      List.map (fun (env, leaf, antecedents, build) ->
          (env, leaf, a :: antecedents, fun e th proofs ->
              match proofs with
              | proof :: others -> build e (modus_ponens th proof) others
              | [] -> Internal_error.violated "a route's antecedents outnumber their proofs"))
        (routes env ps c)
  | Conj (p, q) ->
      List.map (fun (env, leaf, antecedents, build) ->
          (env, leaf, antecedents, fun e th proofs -> build e (left_conjunct th) proofs)) (routes env ps p)
      @ List.map (fun (env, leaf, antecedents, build) ->
          (env, leaf, antecedents, fun e th proofs -> build e (right_conjunct th) proofs)) (routes env ps q)
  | Forall (v, b) ->
      let env, y = new_meta env ps (type_of v) in
      let instance = substitute [ (y, to_variable v) ] b in
      List.map (fun (env, leaf, antecedents, build) ->
          (env, leaf, antecedents, fun e th proofs -> build e (conform (instantiate e instance) (specialise (instantiate e y) th)) proofs))
        (routes env ps instance)
  | _ -> [ (env, head env formula, [], fun _ th _ -> th) ]

(** A universal opened for use: its instance at fresh metavariables over
    the parameters of the sequent, and the proof of that instance. *)
type opened = {
  env : env;  (** The environment with the metavariables of the prefix. *)
  ps : term list;  (** The parameters the metavariables may stand for. *)
  universal : term;
      (** The universal itself; a supplied rule is renewed at fresh type
          variables, so that a polymorphic rule may serve at several types in
          one proof. *)
  supplied : bool;  (** Whether it is a supplied rule rather than an assumption. *)
  body : term;  (** What the universal says of the metavariables. *)
  metas : term list;  (** The metavariables of the prefix, in order. *)
  specialised : env -> thm;  (** A proof of [body] under the final environment. *)
}

(** [open_universal env ~rules ~scope a] opens the universal [a], an
    assumption or one of the supplied [rules] (told by physical identity),
    at its whole quantifier prefix; the metavariables may stand for the
    parameters of the formulae in [scope]. *)
let open_universal env ~rules ~scope a : opened =
  let rule = List.find_opt (fun (r, _, _) -> r == a) rules in
  let supplied = Option.is_some rule in
  let env, universal = match rule with Some (_, _, f) -> renew env f | None -> (env, a) in
  let ps = params env scope in
  let rec prefix env taken tm =
    match as_forall tm with Some (v, b) ->
        let env, y = new_meta env ps (type_of v) in
        prefix env (y :: taken) (substitute [ (y, to_variable v) ] b)
    | None -> (env, List.rev taken, tm)
  in
  let env, taken, body = prefix env [] (head env universal) in
  let specialised e =
    conform (instantiate e body) (List.fold_left (fun th y -> specialise (instantiate e y) th) (assumption (instantiate e universal)) taken) in
  { env; ps; universal; supplied; body; metas = taken; specialised }


(** {1 Closing a goal by one universal} *)

(** [close_whole control env ~engine ~rules ~asms goal] looks, among the
    universals of [asms] and the supplied [rules], for one that concludes
    [goal] whole when [goal] is a conjunction or an equivalence, which a
    search would otherwise take apart into several goals.  Its conclusion
    must unify with [goal], and every antecedent must then be settled by
    {!chain}, by a single assumption each.  The instance may bind only the
    metavariables it introduced, so that it is no commitment about any the
    caller had.  A goal proved this way is proved outright, which none of
    the goals it would be taken apart into can be: a universal that
    concludes each part may need an antecedent only the whole supplies.
    [∀i o. i ∈ C ⇒ o ∈ C ⇒ E i o ⇒ A i ∧ (∀p. …) ∧ (∀c. … ⇔ …)] is the goal
    at [i] and [o], stated with its quantifiers bracketed another way, and
    proved part by part it needs the biconditional's two directions and
    each universal part found again, each with a choice among the
    assumptions for its antecedents.  Gives the environment reached and a
    proof of the instance of [goal] under the final environment. *)
let close_whole control env ~engine ~rules ~asms goal =
  (* A metavariable of the prefix that nothing fixed would be a witness the
     proof leaves open, which a type that may be empty cannot supply, and
     the proof would be refused when it is built, after this step has been
     taken as one that cannot fail. *)
  let determined env tm = not (List.exists (is_meta env) (free_variables (instantiate env tm))) in
  let splits tm =
    (* Only a conjunction or an equivalence splits. *)
    match[@warning "-4"] connective tm with
    | Conj _ -> true
    | Eq (p, _) -> type_equal (type_of p) prop_type
    | _ -> false
  in
  (* Only a universal whose conclusion is a conjunction or an equivalence
     can conclude such a goal whole. *)
  let rec splitting tm =
    (* Only a universal or an implication has a body to look inside. *)
    match[@warning "-4"] connective tm with Forall (_, b) | Imp (_, b) -> splitting b | _ -> splits tm in
  if not (splits (head env goal)) then None
  else
    let scope = goal :: asms in
    let asms = distinct env asms in
    List.find_map
      (fun a ->
        if not (splitting (head env a)) then None
        else (
          scan control;
          let opened = open_universal env ~rules ~scope a in
          let conclusion = consequent opened.env opened.body in
          if flexible opened.env conclusion then None
          else
            match unify opened.env conclusion goal with
            | None -> None
            | Some env' -> (
                let env', formula, proof = chain control env' opened.ps asms opened.body opened.specialised in
                match unify env' formula goal with
                | Some env' when same_effect env env env' && List.for_all (determined env') opened.metas ->
                    if Search_control.tracing control then
                      Search_control.report control ~engine
                        (Printf.sprintf "instance of %s settles the goal" (Trace_printing.term opened.universal));
                    Some (env', fun e -> conform (instantiate e goal) (proof e))
                | _ -> None)))
      (List.filter (fun a -> is_forall (head env a)) asms
       @ List.map (fun (r, _, _) -> r) rules)
