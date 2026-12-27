[@@@warning "+4"]

(** A classical tableau prover.

    The goal is denied and put on a branch together with the assumptions,
    and the search closes every branch that one can be split into.  The
    rules are the usual signed ones: those that decompose a formula in
    place, those that split the branch in two, those that introduce a
    parameter for an existential, and those that add a fresh instance of a
    universal, whose metavariable unification fixes when a branch closes.  A
    branch closes on a formula and the negation of one it unifies with, or
    on a denied reflexivity.  An equation between a variable and a term
    without it is used up by substituting for the variable.

    Decomposing and splitting make the formulae on a branch strictly
    smaller, so they cannot go on for ever and the search commits to them;
    only fresh instances of a universal can, and those are what the depth
    bounds.  Which universal to instantiate is a choice, and the search
    backtracks over it as over unification at a closure; the universals
    among the supplied theorems are instantiated only where they connect to
    the branch.

    The reasoning is classical, and the grade says so where the proof needs
    it.  Turning a refutation back into a proof is {!Schemas.reductio}, at
    [C] unless the denial was not used or the proposition is stable, as are
    the rules that take [¬¬p] to [p] or [¬(p ∧ q)] to a split.  But the
    goal's universal, implicational and negative structure is stripped by
    the intuitionistic right rules before anything is denied, so a goal that
    ends in a denial may be proved without reaching a classical rule at all,
    and stands at [I].  A refutation that reaches one still chooses the
    facts for an intuitionistic search, which under a bound below [C] may
    find the only proof the bound admits, and under one admitting [C] a
    proof at a lower grade.

    Nothing here is trusted: the search decides which rules to apply, and
    the theorem is built afterwards through the kernel. *)

open Kernel
open Syntax
open Conversion
open Logic
open Search

(** {2 Tracing} *)

let report control fmt = Printf.ksprintf (Search_control.report control ~engine:"blast") fmt

let show tm = Trace_printing.term tm

(** {2 Branches}

    A branch is a list of formulae taken to hold together.  Refuting it is a
    theorem concluding [⊥], under the final substitution, whose hypotheses
    are among them. *)

type step = term list Search.step

(** {2 The rules that decompose a formula in place}

    None of them splits the branch or chooses anything, so the search
    applies them before the others and never reconsiders them. *)

(** An equation [x = t] on the branch that {!Search.eliminable} accepts is
    used up by substitution: [x] is replaced by [t] in every other formula
    on the branch.  The equation stays, so the branch means what it did, and
    the rule applies again only once an instance has brought [x] back.
    Without it, [x = c, P c, ¬P x] would close on no pair of formulae, and
    the search would spend its budget instantiating rules that cannot help.
    Each rewritten formula is recovered from its original through the
    equation. *)
let substitute_equation env a l r rest : (env * step) option =
  match eliminable env l r with
  | None -> None
  | Some (x, t, flipped) ->
      (* A formula without [x] stays as it is: the search tells the theorems
         it was handed from the rest of the branch by identity. *)
      let mentions f = let f = instantiate env f in if is_free_in x f then Some f else None in
      let found = List.map mentions rest in
      if List.for_all Option.is_none found then None
      else
        let env, z = new_param env (type_of x) in
        let templates = List.map (Option.map (fun f -> (f, template x z f))) found in
        let br = a :: List.map2 (fun f p -> match p with Some (_, p) -> substitute [ (t, to_variable z) ] p | None -> f) rest templates in
        Some
          ( env,
            { premises = [ br ];
              build = fun e ths ->
                let equation = assumption (instantiate e a) in
                let equation = if flipped then sym equation else equation in
                List.fold_left
                  (fun th -> function
                    | None -> th
                    | Some (f, p) -> cut_hypothesis (equality_modus_ponens (rewriting e z p equation) (assumption (instantiate e f))) th)
                  (one ths) templates } )

(** Whether [∀t. b] states what an [obtain] does, as
    [∀t. (∀xs. distinct xs ⇒ s = of_list xs ⇒ t) ⇒ t] does: [t] a
    proposition that [b] and each of its premises conclude, and that
    nothing else in them mentions.  Such a universal holds exactly when its
    instance at [⊥] does, [∃xs. distinct xs ∧ s = of_list xs] here: where
    [t] fails, each premise at [t] is the premise at [⊥]. *)
let thesis_shaped v b =
  let rec premise tm =
    (* Anything else must be the variable itself. *)
    match[@warning "-4"] connective tm with
    | Forall (w, body) -> not (alpha_equal w v) && premise body
    | Imp (p, c) -> not (is_free_in v p) && premise c
    | _ -> alpha_equal tm v
  in
  let rec spine tm = match as_implication tm with Some (p, c) -> premise p && spine c | None -> alpha_equal tm v in
  type_equal (type_of v) prop_type && spine b

let scan = Instances.scan

let decompose control env br : (env * step) option =
  first_split ~step:(fun () -> scan control)
    (fun a rest ->
      let use e = assumption (instantiate e a) in
      (* A unique existence is its witness and its uniqueness, as
         Isabelle's ex1E takes it apart. *)
      if is_unique_exists (head env a) then
        let unique = assumption (head env a) in
        let witnessed = conclusion (Logic.existence unique) and only = conclusion (Logic.uniqueness unique) in
        Some
          ( env,
            { premises = [ witnessed :: only :: rest () ];
              build = fun e ths ->
                let th = use e in
                cut_hypothesis (Logic.existence th) (cut_hypothesis (Logic.uniqueness th) (one ths)) } )
      else
      (* Every other assumption has no safe rule. *)
      match[@warning "-4"] connective (head env a) with
      | Falsity -> Some (env, { premises = []; build = fun e _ -> use e })
      | Neg t when alpha_equal t truth_term -> Some (env, { premises = []; build = fun e _ -> modus_ponens (not_elim (use e)) truth })
      | Conj (p, q) ->
          Some
            ( env,
              { premises = [ p :: q :: rest () ];
                build = fun e ths ->
                  let th = use e in
                  cut_hypothesis (left_conjunct th) (cut_hypothesis (right_conjunct th) (one ths)) } )
      | Exists (v, b) ->
          let env, c = new_param env (type_of v) in
          Some
            ( env,
              { premises = [ substitute [ (c, to_variable v) ] b :: rest () ];
                build = fun e ths -> choose (instantiate e c) (use e) (one ths) } )
      | Eq (l, r) when not (type_equal (type_of l) prop_type) -> substitute_equation env a l r (rest ())
      (* An [obtain]'s statement is its instance at ⊥, taken once, as
         Isabelle's blast takes an elimination rule's thesis: instantiated
         afresh, its thesis closed against whatever the branch denied,
         binding it to the next instance, whose thesis held the one after,
         so that every step walked terms twice the size of the last. *)
      | Forall (v, b) when thesis_shaped v (instantiate env b) ->
          Some
            ( env,
              { premises = [ substitute [ (falsity_term, to_variable v) ] b :: rest () ];
                build = fun e ths -> cut_hypothesis (specialise falsity_term (use e)) (one ths) } )
      | Neg n -> (
          (* Every other denial has no safe rule. *)
          match[@warning "-4"] connective (head env n) with
          | Disj (p, q) ->
              Some
                ( env,
                  { premises = [ make_negation p :: make_negation q :: rest () ];
                    build = fun e ths ->
                      let th = use e in
                      let x = instantiate e p and y = instantiate e q in
                      let np = not_intro (discharge x (modus_ponens (not_elim th) (left_disjunction (assumption x) y))) in
                      let nq = not_intro (discharge y (modus_ponens (not_elim th) (right_disjunction x (assumption y)))) in
                      cut_hypothesis np (cut_hypothesis nq (one ths)) } )
          | Imp (p, q) ->
              Some
                ( env,
                  { premises = [ p :: make_negation q :: rest () ];
                    build = fun e ths ->
                      let th = use e in
                      let x = instantiate e p and y = instantiate e q in
                      let nq = not_intro (discharge y (modus_ponens (not_elim th) (discharge x (assumption y)))) in
                      let denied = modus_ponens (not_elim (assumption (make_negation x))) (assumption x) in
                      let holds = Schemas.reductio x (modus_ponens (not_elim th) (discharge x (contradiction y denied))) in
                      cut_hypothesis holds (cut_hypothesis nq (one ths)) } )
          | Neg p ->
              Some
                ( env,
                  { premises = [ p :: rest () ];
                    build = fun e ths ->
                      let x = instantiate e p in
                      let holds = Schemas.reductio x (modus_ponens (not_elim (use e)) (assumption (make_negation x))) in
                      cut_hypothesis holds (one ths) } )
          | Forall (v, b) ->
              let env, c = new_param env (type_of v) in
              Some
                ( env,
                  { premises = [ make_negation (substitute [ (c, to_variable v) ] b) :: rest () ];
                    build = fun e ths ->
                      let c' = instantiate e c in
                      let body = instantiate e (substitute [ (c, to_variable v) ] b) in
                      modus_ponens (not_elim (use e)) (generalise c' (Schemas.reductio body (one ths))) } )
          | _ -> None)
      | _ -> None)
    br

(** {2 Closing a branch}

    A branch closes on a formula and the negation of one it unifies with, or
    on a denied reflexivity. *)

let close ?(quantified = false) control env br sk =
  first_split ~step:(fun () -> scan control)
    (fun a rest ->
      (* Only a denial closes a branch. *)
      match[@warning "-4"] connective (head env a) with
      | Neg n when quantified && not (let denied = head env n in is_forall denied || is_exists denied) -> None
      | Neg n -> (
          (* A denied equation closes against an equation read either way
             round. *)
          let flipped = reversed env n in
          let denied =
            List.find_map
              (fun p ->
                scan control;
                let closed env proof =
                  if Search_control.tracing control then report control "close on %s" (show (instantiate env n));
                  sk env (fun e -> modus_ponens (not_elim (assumption (instantiate e a))) (conform (instantiate e n) (proof e)))
                in
                let direct () = Option.bind (unify env p n) (fun env -> closed env (fun e -> assumption (instantiate e p))) in
                let reversed () =
                  Option.bind flipped (fun g ->
                      Option.bind (unify env p g) (fun env -> closed env (fun e -> sym (assumption (instantiate e p)))))
                in
                match direct () with Some th -> Some th | None -> reversed ())
              (rest ())
          in
          match denied with
          | Some th -> Some th
          | None -> (
              match as_equation (head env n) with Some (l, r) -> (
                  match unify env l r with
                  | Some env ->
                      if Search_control.tracing control then report control "close on %s" (show (instantiate env n));
                      sk env (fun e ->
                          modus_ponens (not_elim (assumption (instantiate e a))) (conform (instantiate e n) (reflexive (instantiate e l))))
                  | None -> None)
              | None -> None))
      | _ -> None)
    br

(** {2 The rules that split a branch}

    Every one of them is invertible — the branch is refutable exactly when
    both halves are — so the search takes the first that applies and never
    looks for another, and none of them costs a step. *)

(** Whether [f], a side of a formula about to be split, meets what the
    branch denies, so that the half where it holds closes at once.  A
    quantified formula meets a denial as a closure does, binders and all. *)
let meets_denial env others f =
  (atomic env f || is_exists f || is_forall f)
  && List.exists
       (fun b ->
         match as_negation (head env b) with Some n ->
             Option.is_some (unify env f n)
             || (match reversed env n with Some g -> Option.is_some (unify env f g) | None -> false)
         | None -> false)
       others

(** Whether a formula of the branch states the atom [f], so that the half
    where [f] is denied closes at once. *)
let stated env others f =
  atomic env f
  && (let readings = f :: Option.to_list (reversed env f) in
      List.exists (fun b -> atomic env b && List.exists (fun f -> Option.is_some (unify env f b)) readings) others)

let split control env br : step option =
  first_split ~step:(fun () -> scan control)
    (fun a rest ->
      let use e = assumption (instantiate e a) in
      (* Every other assumption has no splitting rule. *)
      match[@warning "-4"] connective (head env a) with
      | Disj (p, q) ->
          Some
            { premises = [ p :: rest (); q :: rest () ];
              build = fun e ths ->
                let x, y = two ths in
                disj_cases (use e) x y }
      (* Of the two branches of an implication, the one that closes at once
         is refuted first: closing binds the metavariables that the other
         then shares.  The branch that concludes [q] closes at once when the
         goal's denial meets what [q] concludes past its own antecedents, and
         then it is the one to take first, at
         the terms the proof is about: a denied antecedent such as [¬ o ∈ C],
         taken first, closes against every member of [C] in turn, and each
         choice multiplies the cost of every branch after it.  A quantified
         conclusion meets a denial as a closure does, binders and all: the
         existential a fact concludes closes against the one an [obtain]'s
         thesis denies ({!Thesis}), at the instance the denial makes, where
         the fact's antecedent, denied first, had nothing to say which.
         Otherwise the antecedent's denial, which a fact of the branch
         usually settles, is taken first, as it has always been. *)
      | Imp (p, q) ->
          let others = rest () in
          let rec conclusion tm = match as_implication (head env tm) with Some (_, c) -> conclusion c | None -> head env tm in
          if meets_denial env others (conclusion q) then
            Some
              { premises = [ q :: others; make_negation p :: others ];
                build = fun e ths ->
                  let y, x = two ths in
                  cut_hypothesis (modus_ponens (use e) (Schemas.reductio (instantiate e p) x)) y }
          else
            Some
              { premises = [ make_negation p :: others; q :: others ];
                build = fun e ths ->
                  let x, y = two ths in
                  cut_hypothesis (modus_ponens (use e) (Schemas.reductio (instantiate e p) x)) y }
      (* Of the two halves of an equivalence, too, the one that closes at
         once is refuted first.  Where a side meets a denial that is the
         half where both hold; where the branch states a side instead, it
         is the half where both are denied, which closes at the instance
         the statement makes.  [∀f x xs zs. traverse f (x # xs) = Just zs ⇔
         (∃y ys. f x = Just y ∧ …)] beside [traverse g (k # ks) = Just ws],
         followed first where both hold, opened the existential at an
         unknown [f] and [x], whose [f x] matches any application the goal
         mentions, and searched below each before asking which instance the
         branch states.  Otherwise the half where both hold comes first. *)
      | Eq (p, q) when type_equal (type_of p) prop_type ->
          let others = rest () in
          let p' = head env p and q' = head env q in
          let holding = p :: q :: others and denying = make_negation p :: make_negation q :: others in
          let denied_first =
            not (meets_denial env others p' || meets_denial env others q') && (stated env others p' || stated env others q') in
          Some
            { premises = (if denied_first then [ denying; holding ] else [ holding; denying ]);
              build = fun e ths ->
                let first, second = two ths in
                let x, y = if denied_first then (second, first) else (first, second) in
                let th = use e in
                let u = instantiate e p and v = instantiate e q in
                let holds = cut_hypothesis (equality_modus_ponens th (assumption u)) x in
                let denies =
                  not_intro (discharge v (modus_ponens (not_elim (assumption (make_negation u))) (equality_modus_ponens (sym th) (assumption v))))
                in
                disj_cases (Schemas.lem u) holds (cut_hypothesis denies y) }
      (* A denied unique existence is refuted by a witness and by its
         uniqueness, each on a branch of its own, as Isabelle's ex1I proves
         one. *)
      | Neg n when is_unique_exists (head env n) ->
          let unique = assumption (head env n) in
          let witnessed = conclusion (Logic.existence unique) and only = conclusion (Logic.uniqueness unique) in
          Some
            { premises = [ make_negation witnessed :: rest (); make_negation only :: rest () ];
              build = fun e ths ->
                let x, y = two ths in
                let u = instantiate e witnessed and v = instantiate e only in
                modus_ponens (not_elim (use e)) (Logic.uexists_intro (Schemas.reductio u x) (Schemas.reductio v y)) }
      | Neg n -> (
          (* Every other denial has no splitting rule. *)
          match[@warning "-4"] connective (head env n) with
          | Conj (p, q) ->
              Some
                { premises = [ make_negation p :: rest (); make_negation q :: rest () ];
                  build = fun e ths ->
                    let x, y = two ths in
                    let u = instantiate e p and v = instantiate e q in
                    modus_ponens (not_elim (use e)) (conj (Schemas.reductio u x) (Schemas.reductio v y)) }
          | Eq (p, q) when type_equal (type_of p) prop_type ->
              Some
                { premises = [ p :: make_negation q :: rest (); make_negation p :: q :: rest () ];
                  build = fun e ths ->
                    let x, y = two ths in
                    let th = use e in
                    let u = instantiate e p and v = instantiate e q in
                    let both = implication_antisymmetry_rule (discharge u (assumption v)) (discharge v (assumption u)) in
                    let denies = not_intro (discharge v (modus_ponens (not_elim th) both)) in
                    let neither =
                      implication_antisymmetry_rule
                        (discharge u (contradiction v (modus_ponens (not_elim (assumption (make_negation u))) (assumption u))))
                        (discharge v (contradiction u (modus_ponens (not_elim (assumption (make_negation v))) (assumption v))))
                    in
                    let holds = Schemas.reductio v (modus_ponens (not_elim th) neither) in
                    disj_cases (Schemas.lem u) (cut_hypothesis denies x) (cut_hypothesis holds y) }
          | _ -> None)
      | _ -> None)
    br

(** {2 The search}

    Decomposing a formula and splitting a branch both make the formulae on
    it strictly smaller, so they terminate and cost nothing.  Only a fresh
    instance of a universal can go on for ever, and that is what the search
    is allowed a bounded number of along any one branch. *)

(** How a supplied universal is used: as an introduction rule of the
    classical reasoner, only backwards on what the branch denies; as one of
    its elimination or destruction rules, only on a formula its major
    premise matches; or, a fact cited for the proof, wherever it connects. *)
type use = Introduction | Elimination | Cited

(** What a rule of the classical reasoner is matched against the branch
    with, past its quantifier prefix: its major premise, the first
    antecedent, if it has one, and its conclusion, past every antecedent;
    and whether that conclusion mentions every variable of the prefix, so
    that meeting a formula settles the whole instance. *)
type shape = { major : term option; goal : term; determined : bool }

let shape formula =
  let rec prefix bound tm = match as_forall tm with Some (v, b) -> prefix (v :: bound) b | None -> bound, tm in
  let bound, body = prefix [] formula in
  let rec conclusion tm = match as_implication tm with Some (_, c) -> conclusion c | None -> tm in
  let goal = conclusion body in
  { major = Option.map fst (as_implication body); goal; determined = List.for_all (fun v -> is_free_in v goal) bound }

let rec may_meet ?(resolve = Fun.id) pattern formula =
  let formula = resolve formula in
  (* Only two denials are compared inside. *)
  match[@warning "-4"] (connective pattern, connective formula) with
  | Neg p, Neg f -> may_meet ~resolve p f
  | _ -> (
      (* Only two constant heads can be told apart. *)
      match[@warning "-4"] (fst (strip_applications pattern), fst (strip_applications formula)) with
      | Kernel.Constant (a, _), Kernel.Constant (b, _) -> symbol_equal a b
      | _ -> true)

(** What the search was handed besides the goal: the universals among the
    supplied theorems, each with its atoms, the fact it came from, how it
    is used and its shape, and the others, which are on the branch. *)
type rules = { universal : (term * term list * fact * use * shape) list; given : term list; watch : progress }

(** Whether everything a fresh instance has put on a branch, once taken
    apart and once the closures of its other branches have bound its
    metavariables, was on the branch before it: the [parent] the instance
    was taken on.  The branch is then the parent again, with one instance
    less to spend, and every refutation of it is one the search tries from
    the parent with that instance spent elsewhere.  An instance of
    [∀a. m a ⇒ f a = g] beside [m z] puts [f z = g] there again at every
    level, once directly and once on the branch whose denial of [m ?a]
    closed against [m z]; refuting each copy as a branch of its own, the
    search spent the steps of every way of interleaving them, many times
    more than its budget on a goal it could not prove.  The formulae of the
    parent are those still there, and only the others are compared. *)
let redundant env parent br =
  let kept = Term_nodes.create 16 in
  List.iter (fun f -> Term_nodes.replace kept f ()) parent;
  List.for_all (fun f -> Term_nodes.mem kept f || List.exists (equal env f) parent) br

(** A denied conjunction or equivalence that a universal concludes whole,
    its antecedents settled by the branch, closes the branch outright: the
    instance, as {!Instances.close_whole} finds it, is the formula denied.
    Split first, the denial leaves a branch for each part, and the universal
    must be instantiated afresh on every one of them, for a goal that is
    only a hypothesis with its quantifiers bracketed another way, or an
    introduction rule whose conclusion is the goal, an equivalence the
    denial of which would be split before the rule could meet it.  Only the
    facts the search was handed to cite or to introduce with, and the
    branch, are used. *)
let settle control rules env br sk =
  let cited =
    List.filter_map
      (fun (a, xs, f, use, _) ->
        match use with
        | Cited when not (elimination_rule a) -> Some (a, Some xs, f)
        | Introduction -> Some (a, Some xs, f)
        | Cited | Elimination -> None)
      rules.universal
  in
  List.find_map
    (fun a ->
      match as_negation (head env a) with Some n -> (
          match Instances.close_whole control env ~engine:"blast" ~asms:(List.filter (fun b -> b != a) br) ~rules:cited n with
          | Some (env, proof) ->
              if Search_control.tracing control then report control "close on a universal that concludes %s" (show (instantiate env n));
              sk env (fun e -> modus_ponens (not_elim (assumption (instantiate e a))) (proof e))
          | None -> None)
      | None -> None)
    br

let rec refute ~parent ~used control rules lim env br sk =
  Search_control.step control;
  tick control rules.watch;
  match parent with
  | Some parent when redundant env parent br ->
      if Search_control.tracing control then report control "a branch an instance added nothing to";
      None
  | _ ->
  (* A denied quantifier is taken apart below, and what it held is then out
     of reach of a formula that says it outright: [¬(∀x. P x ⇔ Q ?e x)]
     closes against [∀x. P x ⇔ Q c x] by unification, binders and all, as
     its parameter's instance no longer can.  So it is offered as a closure
     first. *)
  match close ~quantified:true control env br sk with
  | Some th -> Some th
  | None ->
  match decompose control env br with
  | Some (env, step) -> continue_all ~parent ~used control rules lim env step sk
  | None -> (
      match close control env br sk with
      | Some th -> Some th
      | None -> (
          match settle control rules env br sk with
          | Some th -> Some th
          | None ->
          match split control env br with
          | Some step ->
              if Search_control.tracing control then report control "split into %d branches" (List.length step.premises);
              continue_all ~parent ~used control rules lim env step sk
          | None -> if lim <= 0 then None else instances ~used control rules (lim - 1) env br sk))

and continue_all ~parent ~used control rules lim env step sk =
  refute_all ~parent ~used control rules lim env step.premises (fun env proofs -> sk env (assembled step proofs))

and refute_all ~parent ~used control rules lim env brs sk =
  match brs with
  | [] -> sk env []
  | br :: rest ->
      (* Branches often close in several ways that bind the metavariables
         they share with the rest alike: the same unifier, reached by another
         choice of instances.  The rest of the problem is the same after each,
         so once it has failed after one it fails after the others, and is not
         tried again; the search of this branch goes on all the same, for a
         way that binds them differently. *)
      let failed = ref [] in
      refute ~parent ~used control rules lim env br (fun env' mk ->
          let reached = imprint env env' in
          if (match reached with Some imprint -> List.exists (equal_imprint imprint) !failed | None -> false) then None
          else
            let before = refused () in
            match refute_all ~parent ~used control rules lim env' rest (fun env mks -> sk env (mk :: mks)) with
            | Some th -> Some th
            | None ->
                if refused () = before then Option.iter (fun imprint -> failed := imprint :: !failed) reached;
                None)

(** A fresh instance of one universal on the branch or among the [rules],
    or of one denied existential, its whole quantifier prefix instantiated
    at once.  Which one is a choice, and the search tries each in turn.
    Taking a round of all of them at once would not be: the facts a search
    is given are mostly implications, and an instance of each splits every
    branch below it in two, so a round would multiply the branches by two
    for every fact, most of them rules that have nothing to do with the
    goal, and the search would not come back.  One instance costs one of
    the steps the search is allowed; the universal stays where it was for
    another.

    The universals among the theorems the search was handed are its
    [rules], kept off the branch, and one is only instantiated while it
    connects ({!Search.connects}) to what the goal has put on the branch:
    its assumptions and denial, and what has been derived from them, but
    not the other theorems the search was handed.  An instance goes on the
    branch like anything else, so a rule that connects only to another's
    instance is taken once that one has been.  Judging relevance against
    the goal alone is the set-of-support strategy: the theorems the search
    was handed are taken to be consistent among themselves. *)
and instances ~used control rules lim env br sk =
  let own = List.filter (fun a -> not (List.memq a rules.given)) br in
  let known = lazy (let env, atoms = atoms env (params env own) own in (env, index env atoms)) in
  let connected xs =
    let env, known = Lazy.force known in
    connects env known xs
  in
  (* An elimination rule is used by elim-resolution, as Isabelle's
     classical reasoner uses one: only on a formula of the branch its major
     premise matches, which closes at once the branch that denies it.  A
     rule concluding its own thesis, whatever the goal, would otherwise
     connect everywhere and be instantiated at every level of the search,
     used or not; and a destruction rule of the reasoner, such as
     [x ∈ f⁻¹[s] ⇒ f x ∈ s], taken wherever its atoms connect, would put
     its conclusion on the branch at variables that close against any
     membership denied there. *)
  (* Each instance of a rule is taken at fresh type variables, so that a
     polymorphic rule may be used at a different type each time. *)
  let rule (a, xs, f, use, shape) =
    let renewed () = renew env f in
    (* A formula the rule could not be resolved with is passed over before an
       instance is taken, at fresh type variables, only to fail: a
       reasoner's rules are many and a branch's formulae few, and nearly
       every pair of them is headed by different constants. *)
    let may_meet = may_meet ~resolve:(head env) in
    let major b = match shape.major with Some m -> may_meet m b | None -> false in
    let meets b =
      (* Only a denial meets its formula. *)
      match[@warning "-4"] (connective shape.goal, connective (head env b)) with
      | Neg _, Neg _ -> false
      | Neg q, _ -> may_meet q b
      | _, Neg n -> may_meet shape.goal n
      | _ -> false
    in
    let on_major () =
      List.find_map (fun b ->
          if major b then let env, a = renewed () in instance ~scheme:true ~major:b ~used control rules lim env br a sk else None) br in
    match use with
    (* An introduction rule is used by resolution with what the branch
       denies, as Isabelle's classical reasoner uses one: only where its
       conclusion meets a denied formula, which closes at once the branch
       that concludes it, leaving its premises denied on the others.  Taken
       wherever its atoms connect, a rule such as [x ∈ t ⇒ x ∈ s ∪ t] would
       be instantiated forwards from every membership on the branch, at
       every level of the search. *)
    (* A rule whose conclusion settles its instance gives the same instance
       each time it meets the same denial, and its premises, taken apart
       afresh, only the same formulae at new parameters, which the branch
       would never see repeat: [subset_intro] met [¬(A ⊆ B)] at every level
       of a search that could not prove it. It meets each denial once on a
       branch. *)
    | Introduction ->
        List.find_map (fun b ->
            if not (meets b) || (shape.determined && List.exists (fun (g, d) -> g == f && equal env d b) used) then None
            else
              let used = if shape.determined then (f, b) :: used else used in
              let env, a = renewed () in instance ~scheme:true ~goal:b ~used control rules lim env br a sk) br
    | Elimination -> on_major ()
    | Cited when elimination_rule a -> on_major ()
    | Cited -> if connected xs then let env, a = renewed () in instance ~scheme:true ~used control rules lim env br a sk else None
  in
  match List.find_map (fun a -> instance ~used control rules lim env br a sk) br with
  | Some th -> Some th
  | None -> List.find_map rule rules.universal

and instance ?(scheme = false) ?major ?goal ~used control rules lim env br a sk =
  let use e = assumption (instantiate e a) in
  (* The binders of a quantifier prefix, each replaced by a metavariable,
     together with the quantified formula each one was taken from. The
     parameters of the branch are read only for a formula that has one. *)
  let ps = lazy (params env br) in
  let prefix dest env tm =
    let rec go env taken tm =
      match dest tm with
      | Some (v, b) ->
          let env, y = new_meta env (Lazy.force ps) (type_of v) in
          go env ((tm, y) :: taken) (substitute [ (y, to_variable v) ] b)
      | None -> (env, List.rev taken, tm)
    in
    go env [] tm
  in
  let add env fresh wrap =
    if Search_control.tracing control then report control "an instance of %s" (show (instantiate env a));
    refute ~parent:(Some br) ~used control rules lim env (fresh :: br) (fun e mk -> sk e (fun e -> wrap e (mk e)))
  in
  let rests e fresh th = List.exists (fun h -> alpha_equal h (instantiate e fresh)) (hypotheses th) in
  let specialised taken body proof e =
    conform (instantiate e body) (List.fold_left (fun th (_, y) -> specialise (instantiate e y) th) (proof e) taken) in
  (* The instance carried on through its atomic antecedents: one that a
     formula of the branch matches is discharged by that formula,
     since the branch denying it would close on it and on nothing else
     there, and a universal consequent is instantiated at its prefix, for
     as long as either applies.  [∀i. i ∈ Y ⇒ ∀x. x ∈ f i ⇒ P x i] beside
     [i ∈ Y] and [x ∈ f i] is then one instance, where it was two, each
     beside every other universal in scope.  A denied atom is matched in the
     same way, by a denial on the branch.  Each way of matching the
     antecedents is a choice, as the closures of the branches denying them
     would be.  Those matching every antecedent come first, found together
     by {!Search.simultaneous}: matched one at a time in order, an
     antecedent fixing variables of its own, such as the first condition of
     an [obtain] beside the dozens of facts of a configuration, would be
     tried at every formula before a later antecedent could say which one
     the proof needs.  Then come the instances carried as far as the
     antecedents in order go, stopping at one that nothing on the branch
     matches, for an antecedent that only a formula derived later settles;
     and the instance as it is comes last. *)
  let candidates env = List.rev (List.fold_left (fun acc b -> if List.exists (equal env b) acc then acc else b :: acc) [] br) in
  let assumed proof m e = modus_ponens (proof e) (assumption (instantiate e m)) in
  (* An atom, or the denial of one, whose head no unification could
     change: a formula of the branch matches it, an atom being matched by
     an atom and a denial by a denial, and nothing else on the branch
     could settle it. *)
  let matchable env m =
    let rigid p = atomic env p && not (is_meta env (fst (strip_applications (head env p)))) in
    rigid m || (match as_negation (head env m) with Some p -> rigid p | None -> false)
  in
  (* Whether an antecedent further along, past quantifiers and implications,
     is one a formula of the branch can match. *)
  let rec matchable_part env m =
    matchable env m
    || (is_conjunction m && (let a, b = destruct_conjunction m in matchable_part env a || matchable_part env b))
  in
  let rec matchable_later env tm =
    (* Nothing else has a later antecedent. *)
    match[@warning "-4"] connective (head env tm) with
    | Forall (_, b) -> matchable_later env b
    | Imp (m, c) -> matchable_part env m || matchable_later env c
    | _ -> false
  in
  (* The antecedents met in order, past the quantifiers between them: those
     a formula of the branch can match are [links], each with the formula it
     was met in, that formula's proof, the antecedents passed over before it
     and whether anything had been carried before it.  An antecedent that is
     a conjunction is met as its conjuncts in turn, and one nothing on the
     branch can match, a disjunction or a quantified formula, is passed over
     and stays an antecedent of what is concluded: the antecedents after it
     are matched all the same, for they fix variables it shares.  [∀a b o.
     a ∈ C ⇒ b ∈ C ⇒ o ∈ C ⇒ (S a ∧ S b) ∧ E a o ∧ E b o ⇒ a = b] beside
     [E i k] and [E j k] fixes [o] from the edges, where the memberships
     alone leave it open to every member, and the cost of the search grows
     with the cube of the members.  The same holds of an antecedent that
     only a formula derived later can match, which {!Instances.chain} also
     passes over. *)
  let rec spine env progressed links deferred fresh proof =
    let fresh = head env fresh in
    (* Every other formula ends the chain. *)
    match[@warning "-4"] connective fresh with
    | Forall _ ->
        let env, taken, body = prefix as_forall env fresh in
        spine env true links deferred body (specialised taken body proof)
    | Imp (m, c) when is_conjunction m ->
        let a1, a2 = destruct_conjunction m in
        spine env progressed links deferred (make_implication (a1, Instances.implies (a2, c))) (fun e ->
            let x = instantiate e a1 and y = instantiate e a2 in
            discharge x (Instances.disch_imp ~consequent:c y (modus_ponens (proof e) (conj (assumption x) (assumption y)))))
    | Imp (m, c) when matchable env m ->
        spine env true ((m, fresh, proof, progressed, deferred) :: links) deferred c (assumed proof m)
    | Imp (m, c) when (not (atomic env m)) && matchable_later env c ->
        spine env progressed links (m :: deferred) c (assumed proof m)
    | _ -> (env, progressed, List.rev links, deferred, fresh, proof)
  in
  (* The instance with the antecedents passed over put back as its own. The
     formula and its proof are written in one form, [¬x] for [x ⇒ ⊥], since
     the kernel compares the two as they are and the search recovers the
     proof of an instance by cutting its formula from the theorem. *)
  let restore deferred fresh proof =
    List.fold_left (fun (f, proof) d ->
        (Instances.implies (d, f), fun e -> Instances.disch_imp ~consequent:f (instantiate e d) (proof e))) (fresh, proof) deferred
  in
  let stop progressed env deferred fresh proof k =
    if progressed then (
      let fresh, proof = restore deferred fresh proof in
      k (env, fresh, proof))
    else None
  in
  let rec chain progressed env deferred fresh proof k =
    let env, progressed, links, deferred, tail, tail_proof = spine env progressed [] deferred fresh proof in
    let known = candidates env in
    (* An antecedent that no formula of the branch matches yet is passed
       over, as one that is not an atom is, and stays an antecedent of what
       is concluded: those that some formula matches are matched together. *)
    let settled, unsettled =
      List.partition (fun (m, _, _, _, _) -> List.exists (fun b -> Option.is_some (unify env m b)) known) links in
    let passed = List.fold_left (fun passed (m, _, _, _, _) -> m :: passed) deferred unsettled in
    (* The instances carried as far as the antecedents in order go. *)
    let partial () =
      let rec go env = function
        | [] -> None
        | (m, fresh, proof, progressed, deferred) :: rest -> (
            Search_control.poll control;
            match List.filter_map (fun b -> unify env m b) known with
            | [] -> stop progressed env deferred fresh proof k
            | found ->
                List.find_map (fun env ->
                    Search_control.step control;
                    go env rest) found)
      in
      go env links
    in
    match settled with
    | [] when not (List.is_empty links) -> partial ()
    | [] -> (
        (* An antecedent whose head is a metavariable unifies with nearly
           anything, so each formula it matches is followed on its own. *)
        (* Only an implication can be followed further. *)
        match[@warning "-4"] connective tail with
        | Imp (m, c) when atomic env m -> (
            match List.filter_map (fun b -> unify env m b) known with
            | [] -> stop progressed env deferred tail tail_proof k
            | found ->
                List.find_map (fun env ->
                    Search_control.step control;
                    chain true env deferred c (assumed tail_proof m) k) found)
        | _ -> stop progressed env deferred tail tail_proof k)
    | _ -> (
        let matchers (m, _, _, _, _) = List.map (fun b env -> Option.map (fun env -> (env, ())) (unify env m b)) known in
        match Search.simultaneous control env (List.map matchers settled) (fun env _ -> chain true env passed tail tail_proof k) with
        | Some th -> Some th
        | None -> if List.is_empty unsettled then partial () else None)
  in
  let take (env, fresh, proof) = add env fresh (fun e th -> if rests e fresh th then cut_hypothesis (proof e) th else th) in
  (* A supplied polymorphic scheme also needs a fresh instance without a
     term quantifier. Introduction rules without either are used only where
     they meet a denial. *)
  let rule = scheme || is_forall (head env a) || Option.is_some goal in
  (* An assumption that is not a rule is split by its own shape or not at all. *)
  match[@warning "-4"] connective (head env a) with
  | _ when rule -> (
      note_instance rules.watch;
      let env, taken, fresh = prefix as_forall env (head env a) in
      let plain = (env, fresh, specialised taken fresh use) in
      match major, goal with
      | None, None -> (
          match chain false env [] fresh (specialised taken fresh use) take with
          | Some th -> Some th
          | None -> take plain)
      (* A denial on the branch is a major premise only for a rule whose
         major premise is itself a denial, as [¬x ≤ y ⇒ y < x] is: one whose
         major premise is a metavariable would otherwise match every denial
         there. *)
      | Some b, _ -> (
          (* Only an implication has a premise to cut against. *)
          match[@warning "-4"] connective (head env fresh) with
          | Imp (m, _) ->
              let denial tm = is_negation (head env tm) in
              (* A rule concluding a thesis of its own, as
                 [x ∈ span_over F v n ⇒ (∀c. … ⇒ thesis) ⇒ thesis] does, is
                 used with ⊥ for the thesis, as Isabelle's blast uses one:
                 the branch it concludes on closes at once, and the one
                 denying its minor premise carries the refutation on.  Left
                 open, the thesis closes against whatever the branch denies,
                 binding it to formulae that hold the next instance's thesis,
                 and the terms the search walks at every step grow without
                 bound. *)
              let rec conclusion tm = match as_implication (head env tm) with Some (_, c) -> conclusion c | None -> head env tm in
              let thesis env =
                match conclusion fresh with
                | Kernel.Variable _ as v when is_meta env v && List.exists (fun (_, y) -> alpha_equal y v) taken ->
                    Option.value (unify env v falsity_term) ~default:env
                | Variable _ | Constant _ | Application _ | Abstraction _ -> env
              in
              if denial b && not (denial m) then None
              else Option.bind (unify env m b) (fun env -> take (thesis env, fresh, specialised taken fresh use))
          | _ -> None)
      | None, Some b -> (
          (* The conclusion past the premises meets a denial on the branch,
             or, a denial itself, the formula it denies. *)
          let rec conclusion tm = match as_implication (head env tm) with Some (_, c) -> conclusion c | None -> head env tm in
          let c = conclusion fresh in
          (* Only a denial meets its formula. *)
          let met = match[@warning "-4"] connective c, connective (head env b) with
            | Neg _, Neg _ -> None
            | Neg q, _ -> unify env q b
            | _, Neg n -> unify env c n
            | _ -> None in
          Option.bind met (fun env -> take (env, fresh, specialised taken fresh use))))
  | Neg n -> (
      if is_exists (head env n) then
          let () = note_instance rules.watch in
          let env, taken, body =
            prefix as_exists env (head env n)
          in
          let fresh = make_negation body in
          add env fresh (fun e th ->
              if rests e fresh th then
                let holds = Schemas.reductio (instantiate e body) th in
                let existence =
                  List.fold_right (fun (ex, y) th -> witnessed (instantiate e ex) (instantiate e y) th) taken holds
                in
                modus_ponens (not_elim (use e)) existence
              else th)
      else None)
  | _ -> None

(** {2 The tactic} *)

open Tactics

(** An introduction rule is met by its conclusion past its antecedents,
    which the goal's denial must deny.  The goal's universals and
    implications are taken apart before it is denied, so a rule whose
    conclusion is itself a universal or an implication, as the step of an
    induction [∀m. P m ⇒ ∀x. lo m x ⇒ ∃s. Q x s] is, could never meet it,
    and the search would go through every other rule to the full depth
    before failing.  Such a rule is used in the form
    [∀m x. P m ⇒ lo m x ⇒ ∃s. Q x s], derived from it, whose conclusion
    meets the denial the goal leaves. *)
let flattened th =
  let rec nested tm =
    (* Only a universal or an implication can nest one. *)
    match[@warning "-4"] connective tm with
    | Forall (_, b) -> nested b
    | Imp (_, c) -> is_forall c || nested c
    | _ -> false
  in
  if not (nested (conclusion th)) then th
  else
    let rec open_up th variables antecedents =
      (* Anything else is the fully opened conclusion. *)
      match[@warning "-4"] connective (conclusion th) with
      | Forall _ ->
          let fresh, th = specialise_all_variables [] th in
          open_up th (variables @ fresh) antecedents
      | Imp (a, _) -> open_up (undischarge th) variables (a :: antecedents)
      | _ -> (th, variables, antecedents)
    in
    let th, variables, antecedents = open_up th [] [] in
    List.fold_right generalise variables (List.fold_left (fun th a -> discharge a th) th antecedents)

(** The refutation of the goal's denial, if one is found with at most
    [depth] instances along any one branch, together with those of the
    supplied theorems it rests on; the search works up to this, an instance
    at a time.  Otherwise the reason there is none. *)
let refutation ~depth ~inhabitant control tagged gl =
  let ths = List.map fst tagged in
  let available = List.map snd gl.asl @ ths in
  let env = new_env ((gl.w :: gl.ctx) @ List.map conclusion available) in
  let env, facts =
    List.fold_left
      (fun (env, acc) th ->
        let env, f = fact env th in
        (env, f :: acc))
      (env, []) available
  in
  let facts = List.rev facts in
  (* The universals among the supplied theorems are the rules, kept off the
     branch; the goal's own assumptions, universal or not, are on it.  So
     are the introduction rules of the reasoner without a universal, such
     as [permutation [] []]: on the branch, a fact of a theory the goal
     never mentions, it met the elimination rules of that theory, whose
     instances, taken from it and from one another, filled the search with
     permutations of empty lists.  Used backwards as the other introduction
     rules are, it closes a branch only where it meets a denial there. *)
  let own = List.take (List.length gl.asl) facts in
  let supplied = List.combine (List.filteri (fun i _ -> i >= List.length gl.asl) facts) (List.map snd tagged) in
  let rules, others =
    List.partition (fun (f, use) ->
        not (List.is_empty f.flexible) || is_forall f.formula || use = Introduction) supplied in
  let others = List.map fst others in
  let given = List.map (fun f -> f.formula) (own @ others) in
  (* The goal's universal, implicational and negative structure is taken
     apart by the intuitionistic right rules before anything is denied, so a
     goal that ends in a denial asks for nothing classical and the result
     stands at [I].  Only what is left over is denied, at [C].  What is
     left of the goal of an [obtain] is its thesis, which only its
     continuation concludes: that is denied as the disjunction of the
     continuation's existentials ({!Thesis}), and the continuation leaves
     the branch.  Denied as it was, the thesis was met by an instance of
     the continuation whatever its variables, taken before anything said at
     which instance, and a fact concluding the existential the
     continuation's antecedent needed had its own antecedent denied first:
     the search ran to its full depth without a proof.  A fact concluding
     the denied existential now closes it at the instance the denial
     makes.  [above] is what the goal's implications have assumed so far,
     innermost first. *)
  let rec strip env above w =
    (* Any other conclusion is proved by refuting its negation. *)
    match[@warning "-4"] connective w with
    | Imp (p, q) ->
        let env, extra, dropped, restore = strip env (p :: above) q in
        (env, p :: extra, dropped, fun e th -> discharge p (restore e th))
    | Forall (v, b) ->
        let env, c = new_param env (type_of v) in
        let env, extra, dropped, restore = strip env above (substitute [ (c, to_variable v) ] b) in
        (env, extra, dropped, fun e th -> generalise c (restore e th))
    | Neg p -> (env, [ p ], [], fun _ th -> not_intro (discharge p th))
    | Falsity -> (env, [], [], fun _ th -> th)
    | _ -> (
        match Thesis.clauses env w ~rules:(List.map (fun (f, _) -> f.formula) rules) (given @ List.rev above) with
        | Some (clauses, _) ->
            let env, extra, dropped, restore = strip env above (Thesis.disjunction w clauses) in
            (env, extra, clauses @ dropped, fun e th -> Thesis.prove w (List.map (instantiate e) clauses) (restore e th))
        | None -> (env, [ make_negation w ], [], fun _ th -> Schemas.reductio w th))
  in
  let env, denial, dropped, restore = strip env [] gl.w in
  let br = List.filter (fun f -> not (List.exists (alpha_equal f) dropped)) (given @ denial) in
  (* A rule's atoms are the same at every step, so they are read once, with
     metavariables no step of the search will make again. *)
  let env, universal =
    List.fold_left
      (fun (env, acc) (f, use) ->
        let env, xs = atoms env [] [ f.formula ] in
        (env, (f.formula, xs, f, use, shape f.formula) :: acc))
      (env, []) rules
  in
  let watch = progress control ~engine:"blast" in
  let rules = { universal = List.rev universal; given = List.map (fun f -> f.formula) others; watch } in
  (* A witness the search never fixed would be a free variable of its own,
     which is exactly what a type with no elements may not supply.  It is
     given an inhabitant of its type where one is known, a variable of the
     goal's context or a constructor without arguments: [∀n. ∃x. … x ∉ n]
     instantiated to give a fresh name leaves [n] free, and the list [[]]
     serves.  Otherwise the proof is rejected and the search goes on
     looking.  Any other refusal while the theorem is built is a bug, and is
     not taken for a failed branch. *)
  let undetermined = ref false in
  let ours v = List.exists (fun w -> alpha_equal v w) gl.ctx in
  let finish e mk =
    let pre = reconstruct "blast" (fun () -> restore e (mk e)) in
    let th = reconstruct "blast" (fun () -> inhabit e ~inhabitant ~ours (discharge_by_facts facts pre)) in
    if List.for_all ours (context th) then
      let rests (theorem, f) = if rests_on f pre then Some theorem else None in
      let pairs = List.combine available facts and assumed = List.length gl.asl in
      let used = List.filter_map rests (List.drop assumed pairs) in
      (* The least grade the proof could have: the support of the goal and
         of what the proof rests on, the goal's assumptions it uses and the
         supplied theorems it uses. *)
      let premised = lazy (List.fold_left (fun world theorem -> World.join world (Tactics.support theorem))
                             (term_support gl.w) (List.filter_map rests (List.take assumed pairs) @ used)) in
      Some (th, used, premised)
    else (
      undetermined := true;
      refuse ();
      None)
  in
  let round d = begin_round watch ~round:d ~bound:depth; refute ~parent:None ~used:[] control rules d env br finish in
  match (try deepen ~depth round with Search_control.Resource_limit limit -> exhausted control watch limit) with
  | None ->
      Error
        (long_search control watch
           (if !undetermined then
              "blast: no proof found; an existential goal was left without a witness, which an empty type cannot supply"
            else "blast: no proof found"))
  | Some found -> Ok found

(** A refutation is a classical proof, and it stands under a constructive
    bound only where it happens to reach no classical rule.  A goal with an
    intuitionistic proof need not have such a refutation, so under that
    bound a refutation the bound refuses is taken for what it also is: a
    choice of the facts a proof needs.  The intuitionistic search, whose
    sequents have a single formula on the right — {!Iprover.iprover}'s —
    then looks for a proof from the goal's assumptions and those of the
    supplied theorems alone, at the same depth.  Where it finds none, the
    refutation says why: a classical proof the bound refuses.  A goal with
    no refutation at all has no intuitionistic proof within the depth
    either, and fails as it would classically.  Under a bound that admits
    the refutation, one whose support exceeds that of the goal and of the
    facts it rests on reached a classical rule, and the same search, given
    steps of its own, may lower it ({!Iprover.lower}), so that the grade
    records only what the proof needs. *)
let blast ?(depth = 8) ?control ?(dictionaries = Dictionary_matching.no_dictionaries) ?(introductions = [])
    ?(eliminations = []) ?inhabitant ths : tactic =
 fun original ->
  Mechanism_usage.(note_engine Tableau);
  Proof_trace.span Proof_trace.Engine "blast" ~detail:(fun () -> show original.w) @@ fun () ->
  if depth < 0 then invalid_arg "search depth must be nonnegative";
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let use th = if List.memq th introductions then Introduction else if List.memq th eliminations then Elimination else Cited in
  let tagged = List.map (fun th -> (th, use th)) ths in
  let tagged, gl, restore = canonical_forms_tagged ~control dictionaries ~assumed:Cited tagged original in
  let tagged = List.map (fun (th, use) -> ((match use with Introduction -> flattened th | Elimination | Cited -> th), use)) tagged in
  let kept, beyond = within_bound gl (List.map fst tagged) in
  let tagged = List.filter (fun (th, _) -> List.memq th kept) tagged in
  let inhabitant = Option.value inhabitant ~default:(context_inhabitant gl) in
  match refutation ~depth ~inhabitant control tagged gl with
  | Error reason -> no_proof "blast" gl ~beyond reason
  | Ok (th, used, premised) ->
      let th = restore th in
      if World.leq (grade th) gl.bound then
        if World.leq (Tactics.support th) (Lazy.force premised) then conclude "blast" original th
        else conclude "blast" original (Iprover.lower ~depth ~control ~dictionaries ~inhabitant used original th)
      else if World.leq (World.classical) gl.bound then conclude "blast" original th
      else (
        match Iprover.iprover ~depth ~control ~dictionaries ~inhabitant used original with
        | state -> state
        | exception Refusal.Refused {reason; _} ->
            (* The refusal is for grade, the classical proof's; why the
               intuitionistic search failed goes to the trace. *)
            if Search_control.tracing control then
              Search_control.report control ~engine:"blast"
                ("intuitionistic search with the facts of the classical proof failed: " ^ reason);
            conclude "blast" original th)
