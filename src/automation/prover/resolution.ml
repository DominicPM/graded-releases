[@@@warning "+4"]

(** A saturation prover over the superposition calculus of {!Clause}.

    The goal is taken apart as {!Blast} takes it apart, its remainder is
    denied, and the formulae it rests on are turned into clauses.  A
    given-clause loop then saturates the clause set until the empty clause
    appears, and its theorem, a refutation, is turned back into a proof of
    the goal.

    Nothing here is trusted: the clausifier and the loop decide which
    theorems to combine, and every one of them is built through the
    kernel. *)

open Kernel
open Syntax
open Conversion
open Logic

(** {2 Tracing and limits} *)

type limits = { given : int; retained : int }

let default_limits = { given = 300; retained = 5000 }

let report control fmt = Printf.ksprintf (Search_control.report control ~engine:"resolution") fmt

let show tm = Trace_printing.term tm

(** {2 Names}

    The variables a clause may instantiate are named [?0], [?1], ..., and
    renaming them apart only ever primes them, so they can never be taken
    for a variable the problem holds fixed: those come from the goal, whose
    names the parser never begins with [?], or are chosen here by
    {!Kernel.variant} from the problem's own names. *)

let flexible_name name = String.length name > 0 && name.[0] = '?'

let is_flexible = function Variable { var_name = name; _ } -> flexible_name name | Constant _ | Application _ | Abstraction _ -> false

(** {2 Formulae}

    The connectives are recognised by {!Syntax.connective}, which knows the
    logic's own constants by their declarations, so a constant of a theory
    that happens to share a connective's spelling is an atom like any
    other.  Unique existence is not taken apart, and is an atom too. *)

(** A biconditional: an equation between propositions. *)
let is_iff a = type_equal (type_of a) prop_type

(** Whether a term is an atom: a formula no rule here takes apart. *)
let atomic tm =
  match connective tm with
  | Truth | Falsity | Conj _ | Disj _ | Imp _ | Neg _ | Forall _ | Exists _ -> false
  | Eq (a, _) -> not (is_iff a)
  | Uexists _ | Other -> true

let is_literal ~propositional tm =
  (* Every formula but a quantifier is judged by the ordinary test. *)
  let atomic tm = if propositional then match[@warning "-4"] connective tm with
    | Forall _ | Exists _ -> true
    | _ -> atomic tm
    else atomic tm in
  match as_negation tm with Some a -> atomic a | None -> atomic tm

(** The atom of a literal. *)
let atom_of tm = match as_negation tm with Some a -> a | None -> tm

(** Whether an atom is in the fragment the term order and the unifier are
    over: no λ-abstraction anywhere, and every application headed by a
    constant or a variable no substitution will replace. *)
let rec first_order fixed tm =
  match tm with
  | Variable _ | Constant _ -> true
  | Abstraction _ -> false
  | Application _ ->
      let head, args = strip_applications tm in
      (match head with Constant _ -> true | Variable _ -> List.exists (fun v -> alpha_equal v head) fixed | Application _ | Abstraction _ -> false)
      && List.for_all (first_order fixed) args

(** {2 Clausification}

    A formula is turned into clauses by working on theorems
    [Γ ⊢ d1 ∨ ... ∨ dn], each disjunct taken apart in turn until all of
    them are literals.  The steps are the usual ones for a conjunctive
    normal form, each derived through the kernel; several of them, such as
    reading [a ⇒ b] as [¬a ∨ b], use the excluded middle.

    A universal becomes a variable the clause may instantiate.  An
    existential is where the logic's possibly empty types matter:

    - standing alone, and under no universal, it is eliminated by a fresh
      eigenvariable, which is discharged by [choose] once the refutation is
      found;
    - standing alone under universals, it needs a Skolem function, which is
      {!Schemas.skolem} and so choice at [Ch]: that is taken only where the
      goal's bound admits [Ch], and otherwise the clause is left out;
    - standing beside other disjuncts, it is first moved out over them,
      which needs an element of the bound variable's type to stand in when
      another disjunct holds.  One is looked for among the fixed variables
      and constants of the problem, and a proposition or a function into an
      inhabited type always has one; where none is found the clause is left
      out.

    A clause whose atoms leave the first-order fragment — holding a
    λ-abstraction, such as a quantifier the clausifier could not reach, or
    an application of a variable the clause may instantiate — is left out
    as well rather than abstracted: the calculus would have to treat such a
    term as an opaque constant, which gains nothing a first-order
    unification could use.  Leaving out a clause only ever weakens the
    problem, so the prover stays sound, and says in its trace what it left
    out and why.

    Distributing a conjunction over the disjuncts beside it copies them
    into each conjunct's clause, and where those disjuncts are split in
    turn the clauses multiply: [(a1 ∧ b1) ∨ ... ∨ (an ∧ bn)] has [2ⁿ] of
    them.  Where that would make many clauses, the disjunct being split is
    named instead, as Tseitin's transformation names subformulae: a fresh
    predicate [p] over the variables the disjunct mentions is defined by the
    hypothesis [∀xs. p xs ⇔ d], the clause keeps the literal [p xs] in
    place of [d], and [¬p xs ∨ d] is clausified on its own.  The copies are
    then of one literal, and the clauses add up rather than multiply.  The
    definition is discharged once the refutation is found, by instantiating
    [p] at [λxs. d], when it becomes a matter of β-reduction. *)

type item = {
  vars : term list;  (** the variables the clause may instantiate *)
  type_variables : simple_type list;  (** and the type variables *)
  ds : term list;  (** the disjuncts, [conclusion th] being their right-nested disjunction *)
  th : thm;
}

(** What the refutation may come to rest on beyond the problem's formulae,
    and is discharged from it once found. *)
type discharge =
  | Eigenvariable of term * thm  (** an eigenvariable, with the existence that discharges it *)
  | Definition of term * term * term
      (** a named disjunct: the predicate, what it names as an abstraction
          over the disjunct's variables, and the defining hypothesis *)
  | Binding of term * term
      (** a local definition: the fresh variable and the value it is
          defined as by the hypothesis [x = v] *)

type problem = {
  control : Search_control.t;
  bound : World.t;
  propositional : bool;
  decision : term -> thm;
  custom_decision : bool;
  decisions : thm Term_nodes.t;
  mutable counter : int;
  mutable used : term list;  (** every variable a fresh name must avoid *)
  mutable fixed : term list;  (** the variables no substitution will replace *)
  mutable witnesses : term list;  (** the fixed variables a proof may leave in its context *)
  mutable discharges : discharge list;  (** eigenvariables and definitions, latest first *)
  mutable constants : term list;  (** closed constants of the problem, for inhabitants *)
  mutable left_out : int;
  circuits : Circuit_clauses.t option;  (** local definitions and gates, when propositional *)
  mutable pending : item list;  (** definitions of propositions, still to clausify *)
}

let fresh_flexible pb ty =
  let rec go () =
    let v = make_variable (Printf.sprintf "?%d" pb.counter, ty) in
    pb.counter <- pb.counter + 1;
    if List.exists (fun w -> fst (destruct_variable w) = fst (destruct_variable v)) pb.used then go () else v
  in
  go ()

(** A fresh variable no substitution will replace, named after [v]. *)
let fresh_fixed ?(witness = false) pb v =
  let base = match v with Variable { var_name = name; _ } when flexible_name name -> make_variable ("c", type_of v) | Variable _ | Constant _ | Application _ | Abstraction _ -> v in
  let c = variant pb.used base in
  pb.used <- c :: pb.used;
  pb.fixed <- c :: pb.fixed;
  if witness then pb.witnesses <- c :: pb.witnesses;
  c

let leave_out pb why ds =
  pb.left_out <- pb.left_out + 1;
  if Search_control.tracing pb.control then
    report pb.control "leaving out %s: %s" (show (if List.is_empty ds then falsity_term else make_disjunctions ds)) why

(** An element of a type, if one is to be had without assuming the type
    inhabited: a variable of the goal's context or one of its parameters, a
    constant of the problem at that type, [⊤] for a proposition, or a
    constant function into an inhabited type.  An eigenvariable is never
    one, since the refutation might not rest on the formula that
    discharges it.  A type holding a variable the clause may instantiate
    has none, since it is not yet known which type it is. *)
let rec inhabitant pb flexible ty =
  if List.exists (fun tv -> List.exists (type_equal tv) flexible) (type_variables ty) then None
  else if type_equal ty prop_type then Some truth_term
  else
    match List.find_opt (fun v -> type_equal (type_of v) ty) (pb.witnesses @ pb.constants) with
    | Some t -> Some t
    | None -> (
        match (as_function_type ty) with
        | Some (dom, cod) -> (
            match inhabitant pb flexible cod with
            | Some body -> Some (make_abstraction (variant (free_variables body) (make_variable ("x", dom)), body))
            | None -> None)
        | None -> None)

(** [replace item i f es] replaces the [i]th disjunct by the disjuncts [es],
    given [f] deriving their disjunction from it ([⊢ ⊥] where [es] is
    empty). The proof takes a number of rules linear in the disjuncts:
    each level of the disjunction is split once, and the disjunctions the
    cases are injected into are built once, from the right. *)
let replace item i f es =
  let after = List.filteri (fun j _ -> j > i) item.ds in
  let ds' = List.filteri (fun j _ -> j < i) item.ds @ es @ after in
  let th =
    if List.is_empty ds' then f item.th
    else
      (* [goal.(p)] is the disjunction of [ds'] from its [p]th disjunct. *)
      let goal = Array.of_list ds' in
      for p = Array.length goal - 2 downto 0 do goal.(p) <- make_disjunction (goal.(p), goal.(p + 1)) done;
      let last p = p = Array.length goal - 1 in
      let rest th = snd (destruct_disjunction (conclusion th)) in
      (* [⊢ e ∨ …] of the disjuncts [es] from position [p] of [ds'], to
         [⊢ goal.(p)]. *)
      let rec append es th p = match es with
        | [] | [ _ ] -> if last p then th else left_disjunction th goal.(p + 1)
        | e :: es ->
            disj_cases th
              (left_disjunction (assumption e) goal.(p + 1))
              (right_disjunction e (append es (assumption (rest th)) (p + 1))) in
      let replaced th p = match es with
        | [] -> contradiction goal.(p) (f th)
        | _ -> append es (f th) p in
      let shifted th = List.fold_right right_disjunction es th in
      (* [⊢ dⱼ ∨ …] of the disjuncts of [item] from the [j]th, at position
         [p] of [ds'], to [⊢ goal.(p)]. *)
      let rec rebuild ds th j p = match ds with
        | [] -> Internal_error.violated "resolution: the replaced disjunct is beyond the clause"
        | [ _ ] when j = i -> replaced th p
        | d :: _ when j = i -> disj_cases th (replaced (assumption d) p) (shifted (assumption (rest th)))
        | d :: rest_ds when last p ->
            (* The disjuncts after this one are the [i]th alone, replaced
               by none. *)
            disj_cases th (assumption d) (contradiction d (f (assumption (List.hd rest_ds))))
        | d :: rest_ds ->
            disj_cases th
              (left_disjunction (assumption d) goal.(p + 1))
              (right_disjunction d (rebuild rest_ds (assumption (rest th)) (j + 1) (p + 1))) in
      rebuild item.ds item.th 0 0
  in
  { item with ds = ds'; th }

(** Excluded middle is either the caller's checked decision or the
    classical schema. Named formulae retain their decisions locally. *)
let decide pb a =
  Search_control.step pb.control;
  match Term_nodes.find_opt pb.decisions a with
  | Some th -> th
  | None ->
      (* A reflected atom is decided by the cases of its argument alone,
         however large that argument is. *)
      let read = match pb.circuits with
        | Some reader -> Circuit_clauses.decision reader a
        | None -> None in
      let th = match read with Some th -> th | None -> pb.decision a in
      if not (alpha_equal (conclusion th) (make_disjunction (a, make_negation a))) then
        invalid_arg "resolution: a decision theorem has another conclusion";
      Term_nodes.add pb.decisions a th;
      th

let reductio pb a th =
  disj_cases (decide pb a) (assumption a) (contradiction a th)

(** From [⊢ a ⇒ b], [⊢ ¬a ∨ b]. *)
let imp_disj pb a b th =
  disj_cases (decide pb a) (right_disjunction (make_negation a) (modus_ponens th (assumption a))) (left_disjunction (assumption (make_negation a)) b)

(** From [⊢ ¬a] and [⊢ a], [⊢ ⊥]. *)
let absurd na a = modus_ponens (not_elim na) a

(** {3 Local definitions}

    A propositional problem may bind a value once and use it many times, as
    [let x = v in b] does. Substituting the value would copy it into every
    use; the clausifier instead introduces a fresh fixed variable [x'] with
    the defining hypothesis [x' = v] and clausifies the body at [x'].
    {!Circuit_clauses} recognises the binders by their equations. A
    proposition so defined is clausified as the equivalence its hypothesis
    states. The definition is discharged once the refutation is found, latest
    first, by instantiating [x'] at [v], which makes the hypothesis [v = v]. *)

let bind pb ~like value =
  Search_control.step pb.control;
  let variable = fresh_fixed pb (make_variable (fst (destruct_variable like), type_of value)) in
  pb.discharges <- Binding (variable, value) :: pb.discharges;
  if type_equal (type_of value) prop_type then begin
    let definition = make_equation (variable, value) in
    pb.pending <- { vars = []; type_variables = []; ds = [ definition ]; th = assumption definition } :: pb.pending
  end;
  variable

(** A disjunct that is a local definition, or its denial, read at its fresh
    variable: how to derive the reading from the disjunct, and the reading. *)
let local_definition pb d =
  match pb.circuits with
  | Some reader when pb.propositional ->
      let read atom wrap =
        Option.map (fun equation ->
            let equation = wrap equation in
            (fun th -> equality_modus_ponens equation th), right_side (conclusion equation))
          (Circuit_clauses.definition reader ~bind:(bind pb) atom) in
      (match as_negation d with
       | Some atom when Circuit_clauses.binds reader atom ->
           read atom (apply_to_term (fst (destruct_application d)))
       | Some _ -> None
       | None when Circuit_clauses.binds reader d -> read d Fun.id
       | None -> None)
  | Some _ | None -> None

(** {3 Naming a disjunct} *)

(** The bound at which predicted clause counts saturate. It bounds the
    naming heuristic, not proof search or certificate reconstruction. *)
let clause_count_cap = 1_048_576

let capped count = min count clause_count_cap

(** The numbers of clauses that asserting and denying a formula make when it
    is split as it stands, each capped at {!clause_count_cap}: a conjunction
    adds its conjuncts' asserted counts and multiplies their denied ones, a
    disjunction the reverse, and every formula that is not a connective or a
    quantifier counts as an atom. Shared nodes are counted once, and every
    visit charges [step]. *)
let clause_counts ~step tm =
  let memo = Term_nodes.create 32 in
  let rec count tm =
    step ();
    match Term_nodes.find_opt memo tm with
    | Some result -> result
    | None ->
        let result = match[@warning "-4"] connective tm with
          | Truth -> 0, 1
          | Falsity -> 1, 0
          | Conj (a, b) ->
              let (pa, na), (pb, nb) = count a, count b in
              capped (pa + pb), capped (na * nb)
          | Disj (a, b) ->
              let (pa, na), (pb, nb) = count a, count b in
              capped (pa * pb), capped (na + nb)
          | Imp (a, b) ->
              let (pa, na), (pb, nb) = count a, count b in
              capped (na * pb), capped (pa + nb)
          | Eq (a, b) when is_iff a ->
              let (pa, na), (pb, nb) = count a, count b in
              capped (na * pb + nb * pa), capped (pa * pb + na * nb)
          | Neg a -> let pa, na = count a in na, pa
          | Forall (_, b) | Exists (_, b) -> count b
          | _ -> 1, 1 in
        Term_nodes.add memo tm result;
        result in
  count tm

(** Name the [i]th disjunct [d] of an item when splitting it as it stands
    would make more than 32 clauses and more than naming it would: it comes
    to [k] clauses and the disjuncts beside it to [m], so splitting makes
    [k * m] clauses and naming [k + m]. A disjunct mentioning a type variable
    an instance may yet fix is not named, since its predicate would be needed
    at every instance. *)
let name_disjunct pb item i d =
  let count tm = fst (clause_counts ~step:(fun () -> Search_control.step pb.control) tm) in
  let k = count d in
  let m = List.fold_left (fun m (j, dj) -> if j = i then m else capped (m * count dj)) 1
      (List.mapi (fun j dj -> (j, dj)) item.ds) in
  let flexible_types = List.exists (fun tv ->
      List.exists (type_equal tv) item.type_variables) (term_type_variables d) in
  let split = k * m in
  if flexible_types || split <= 32 || split <= k + m then None
  else begin
    let xs = List.filter (fun v -> is_free_in v d) item.vars in
    let p = fresh_fixed pb (make_variable ("p", List.fold_right (fun x ty -> make_function_type (type_of x, ty)) xs prop_type)) in
    let named = make_applications (p, xs) in
    let definition = make_iterated_forall (xs, make_iff (named, d)) in
    pb.discharges <- Definition (p, make_abstractions (xs, d), definition) :: pb.discharges;
    if Search_control.tracing pb.control then
      report pb.control "naming %s, which would make %d clauses" (show d) split;
    let defined = specialise_list xs (assumption definition) in
    if pb.custom_decision then begin
      let decision = disj_cases (decide pb d)
          (left_disjunction (equality_modus_ponens (sym defined) (assumption d)) (make_negation named))
          (right_disjunction named (not_intro (discharge named
               (absurd (assumption (make_negation d)) (equality_modus_ponens defined (assumption named)))))) in
      Term_nodes.add pb.decisions named decision
    end;
    Some
      [ replace item i (fun th -> equality_modus_ponens (sym defined) th) [ named ];
        { vars = xs; type_variables = []; ds = [ make_negation named; d ];
          th = imp_disj pb named d (fst (equality_implication_rule defined)) } ]
  end

(** One step on the first disjunct that is not a literal: the items that
    replace this one, or [None] if every disjunct already is one. *)
let rec step pb item =
  let local d = match pb.circuits with
    | Some reader when pb.propositional ->
        Circuit_clauses.binds reader (atom_of d)
    | Some _ | None -> false in
  let rec find i = function [] -> None | d :: rest ->
    if is_literal ~propositional:pb.propositional d && not (local d) then find (i + 1) rest else Some (i, d) in
  match find 0 item.ds with
  | None -> None
  | Some (i, d) ->
      match local_definition pb d with
      | Some (read, reading) -> Some [ replace item i read [ reading ] ]
      | None -> decompose pb item i d

(** Take apart the disjunct [d], the [i]th of [item], by its connective. *)
and decompose pb item i d =
  let one f es = Some [ replace item i f es ] in
  (* A split copies the other disjuncts into both halves, unless the
     disjunct is named instead. *)
  let two (f1, es1) (f2, es2) =
    match name_disjunct pb item i d with
    | Some items -> Some items
    | None -> Some [ replace item i f1 es1; replace item i f2 es2 ]
  in
  let fresh_bound x a = let x' = variant (item.ds @ pb.used) x in (x', substitute [ (x', to_variable x) ] a) in
  match connective d with
  | Truth -> Some []
  | Falsity -> one (fun th -> th) []
  | Conj (a, b) -> two (left_conjunct, [ a ]) (right_conjunct, [ b ])
  | Disj _ ->
      (* Every disjunct of a right-nested disjunction at once: splitting
         one at a time would rebuild the clause's proof once for each. *)
      one (fun th -> th) (strip_disjunctions d)
  | Imp (a, b) -> one (imp_disj pb a b) [ make_negation a; b ]
  | Eq (a, b) when is_iff a ->
      two
        ((fun th -> imp_disj pb a b (fst (equality_implication_rule th))), [ make_negation a; b ])
        ((fun th -> imp_disj pb b a (snd (equality_implication_rule th))), [ make_negation b; a ])
  | Forall (x, a) ->
      let x' = fresh_flexible pb (type_of x) in
      Some [ { (replace item i (specialise x') [ substitute [ (x', to_variable x) ] a ]) with vars = x' :: item.vars } ]
  | Exists (x, a) -> existential pb item i d x a
  | Neg n -> negated pb item i n one two fresh_bound
  | Eq _ | Uexists _ | Other -> None

and negated pb item i n one two fresh_bound =
  match connective n with
  | Truth -> one (fun th -> absurd th truth) []
  | Falsity -> Some []
  | Neg a -> one (fun th -> reductio pb a (absurd th (assumption (make_negation a)))) [ a ]
  | Conj (a, b) ->
      one
        (fun th ->
          disj_cases (decide pb a)
            (right_disjunction (make_negation a) (not_intro (discharge b (absurd th (conj (assumption a) (assumption b))))))
            (left_disjunction (assumption (make_negation a)) (make_negation b)))
        [ make_negation a; make_negation b ]
  | Disj (a, b) ->
      two
        ((fun th -> not_intro (discharge a (absurd th (left_disjunction (assumption a) b)))), [ make_negation a ])
        ((fun th -> not_intro (discharge b (absurd th (right_disjunction a (assumption b))))), [ make_negation b ])
  | Imp (a, b) ->
      two
        ( (fun th ->
            reductio pb a (absurd th (discharge a (contradiction b (absurd (assumption (make_negation a)) (assumption a)))))),
          [ a ] )
        ((fun th -> not_intro (discharge b (absurd th (discharge a (assumption b))))), [ make_negation b ])
  | Eq (a, b) when is_iff a ->
      let neither th =
        reductio pb b
          (absurd th
             (implication_antisymmetry_rule
                (discharge a (contradiction b (absurd (assumption (make_negation a)) (assumption a))))
                (discharge b (contradiction a (absurd (assumption (make_negation b)) (assumption b))))))
      in
      let both th = not_intro (discharge b (absurd th (implication_antisymmetry_rule (discharge a (assumption b)) (discharge b (assumption a))))) in
      two
        ((fun th -> disj_cases (decide pb a) (left_disjunction (assumption a) b) (right_disjunction a (neither th))), [ a; b ])
        ( (fun th -> disj_cases (decide pb a) (right_disjunction (make_negation a) (both th)) (left_disjunction (assumption (make_negation a)) (make_negation b))),
          [ make_negation a; make_negation b ] )
  | Forall (x, a) ->
      (* [¬∀x. a] is [∃x. ¬a], classically, and is then an
         existential like any other. *)
      let x', a' = fresh_bound x a in
      let e = make_exists (x', make_negation a') in
      let f th =
        reductio pb e
          (absurd th
             (generalise x' (reductio pb a' (absurd (assumption (make_negation e)) (exists e x' (assumption (make_negation a')))))))
      in
      one f [ e ]
  | Exists (x, a) ->
      let x' = fresh_flexible pb (type_of x) in
      let a' = substitute [ (x', to_variable x) ] a in
      let f th = not_intro (discharge a' (absurd th (exists n x' (assumption a')))) in
      Some [ { (replace item i f [ make_negation a' ]) with vars = x' :: item.vars } ]
  | Eq _ | Uexists _ | Other -> None

and existential pb item i d x a =
  let flexible = List.filter (fun v -> is_free_in v d) item.vars in
  match item.ds with
  | [ _ ] ->
      if List.is_empty flexible then eliminate pb item.th
      else if World.leq (World.choice) pb.bound then begin
        (* The universals the existential stands under are generalised
           again, which is sound since no hypothesis mentions a variable the
           clause may instantiate, and a Skolem function is chosen for it. *)
        if Search_control.tracing pb.control then report pb.control "a Skolem function for %s" (show d);
        eliminate pb (Schemas.skolem flexible (generalise_list flexible item.th))
      end
      else (
        leave_out pb "it needs a Skolem function, which is choice at Ch and beyond the goal's bound" item.ds;
        Some [])
  | ds -> (
      match inhabitant pb item.type_variables (type_of x) with
      | None ->
          leave_out pb "an existential beside other disjuncts needs an element of its type" ds;
          Some []
      | Some t ->
          (* [d1 ∨ ... ∨ (∃x. a) ∨ ... ∨ dn] becomes [∃x. d1 ∨ ... ∨ a ∨ ...
             ∨ dn], with [t] the witness where another disjunct holds. *)
          let x' = variant (ds @ pb.used) x in
          let at w = List.mapi (fun j dj -> if j = i then substitute [ (w, to_variable x) ] a else dj) ds in
          let e = make_exists (x', make_disjunctions (at x')) in
          let th =
            disj_elim ds item.th
              (fun j dj ->
                if j = i then
                  let v = variant (e :: t :: hypotheses item.th @ ds @ pb.used) x in
                  choose v dj (exists e v (disj_inject (at v) i (assumption (substitute [ (v, to_variable x) ] a))))
                else exists e t (disj_inject (at t) j dj))
              0
          in
          Some [ { item with ds = [ e ]; th } ])

(** Eliminate the existential [th] concludes by a fresh eigenvariable: its
    body at the eigenvariable becomes a formula to clausify, assumed, and
    the existence is kept to discharge it with once the refutation is
    found. *)
and eliminate pb th =
  let x, body = destruct_exists (conclusion th) in
  let c = fresh_fixed pb x in
  pb.discharges <- Eigenvariable (c, th) :: pb.discharges;
  let assumed = substitute [ (c, to_variable x) ] body in
  Some [ { vars = []; type_variables = []; ds = [ assumed ]; th = assumption assumed } ]

(** Clausify an item completely, charging the step budget as it goes.  The
    clauses made are counted as they are made, and more of them than the
    search may keep, when [retained] bounds it, is a failure of its own: the
    formula is too big to clausify, which is not the search running out. *)
let clausify pb retained item =
  let made = ref 0 in
  let rec go acc = function
    | [] -> List.rev acc
    | item :: rest -> (
        Search_control.step pb.control;
        match step pb item with
        | Some items -> go acc (items @ rest)
        | None ->
            let atoms = List.map atom_of item.ds in
            if not pb.propositional && not (List.for_all (first_order pb.fixed) atoms) then (
              leave_out pb "it is not first-order" item.ds;
              go acc rest)
            else
              let vars = List.filter (fun v -> List.exists (is_free_in v) item.ds) item.vars in
              let type_variables = List.filter (fun tv -> List.exists (fun d -> List.exists (type_equal tv) (term_type_variables d)) item.ds) item.type_variables in
              let clause =
                if List.is_empty item.ds then Clause.make [] [] [] (Lazy.from_val item.th)
                else Clause.of_thm vars type_variables item.th
              in
              incr made;
              (match retained with
               | Some retained when !made > retained ->
                   Refusal.refuse
                     (Printf.sprintf "resolution: clausification made more than the %d clauses the search may keep"
                        retained)
               | Some _ | None -> ());
              go (clause :: acc) rest)
  in
  go [] [ item ]

(** {2 The given-clause loop}

    Clauses wait in a passive set until selected, and each selected
    clause, the given clause, is made active and has every inference drawn
    between it and the active clauses.  Selection alternates between the
    lightest passive clause and the oldest, four to one, which is fair: every
    clause is selected in the end, so the search misses no refutation it is
    given the budget for.  A clause is dropped as it is made if it is a
    tautology or an active clause subsumes it, and again when selected, when
    it also removes the active clauses it subsumes.  The active clauses are
    indexed by the heads of their literals, so that subsumption is asked
    only of those whose heads could match ({!Clause.Index}).

    Two budgets bound the loop, besides the control's shared step budget and
    cancellation, which it charges and polls at every selection and every
    inference: the number of given clauses, and the number of clauses kept.
    Running out of either is an ordinary failure, so another method may
    still be tried. *)

module Queue_set = Stdlib.Set.Make (struct
  type t = int * int

  let compare = compare
end)

exception Refuted of Clause.t

(** The result of a saturation that ends only by raising. *)
type never = |

let saturate control limits order fixed clauses =
  let passive = Hashtbl.create 64 in
  let by_weight = ref Queue_set.empty and by_age = ref Queue_set.empty in
  let active = Clause.Index.create () in
  let serial = ref 0 in
  let kept = ref 0 in
  let subsumes c d = Clause.subsumes ~step:(fun () -> Search_control.step control) c d in
  let redundant c = Clause.tautology c || Clause.Index.subsumed active ~subsumes c in
  let add c =
    Search_control.poll control;
    if Clause.is_empty c then raise (Refuted c);
    if not (redundant c) then begin
      incr kept;
      if !kept > limits.retained then
        Refusal.refuse (Printf.sprintf "resolution: no proof found within the budget of %d kept clauses" limits.retained);
      incr serial;
      Hashtbl.replace passive !serial c;
      by_weight := Queue_set.add (Clause.weight c, !serial) !by_weight;
      by_age := Queue_set.add (!serial, !serial) !by_age
    end
  in
  let take n =
    let pick set = snd (Queue_set.min_elt set) in
    let id = if n mod 5 = 4 then pick !by_age else pick !by_weight in
    let c = Hashtbl.find passive id in
    Hashtbl.remove passive id;
    by_weight := Queue_set.remove (Clause.weight c, id) !by_weight;
    by_age := Queue_set.remove (id, id) !by_age;
    c
  in
  let infer given =
    let step () = Search_control.step control in
    let lits = Clause.literals given in
    List.iteri
      (fun i l ->
        List.iteri
          (fun j k ->
            if i < j then begin
              step ();
              if l.Clause.sign = k.Clause.sign then Option.iter add (Clause.factor given l k);
              List.iter add (Clause.eq_factor given l k);
              List.iter add (Clause.eq_factor given k l)
            end)
          lits;
        step ();
        Option.iter add (Clause.eq_resolve given l))
      lits;
    List.iter (fun other -> List.iter add (Clause.inferences order ~step ~fixed given other)) (Clause.Index.clauses active)
  in
  let rec loop n =
    if Queue_set.is_empty !by_weight then Refusal.refuse "resolution: no proof found; the clause set is saturated"
    else if n >= limits.given then
      Refusal.refuse (Printf.sprintf "resolution: no proof found within the budget of %d given clauses" limits.given)
    else begin
      Search_control.step control;
      Proof_trace.work 1;
      let given = take n in
      if not (redundant given) then begin
        if Search_control.tracing control then
          report control "given: %s"
            (String.concat " ∨ " (List.map (fun l -> show (Clause.term_of_literal l)) (Clause.literals given)));
        Clause.Index.remove_subsumed active ~subsumes given;
        Clause.Index.add active given;
        infer given
      end;
      loop (n + 1)
    end
  in
  match
    List.iter add clauses;
    (loop 0 : never)
  with
  | _ -> .
  | exception Refuted c -> c

(** {2 The tactic} *)

open Tactics

let refute_goal ~name ~propositional ~retained ?control ?decision ?circuits refute ths : tactic =
 fun g -> Proof_trace.span Proof_trace.Engine name ~detail:(fun () -> show g.w) @@ fun () ->
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  if Option.is_none decision && not (World.leq (World.classical) g.bound) then
    Refusal.refuse_as Grade_exceeded
      (Printf.sprintf "%s: grade %s exceeds the goal's grade %s" name
         (World_name.name (World.classical))
         (World_name.name g.bound));
  (* Chaining an existing premise must not clausify it again. Identity is
     physical: equal statements may have different grades or provenance.
     Charge collision comparisons too, since many distinct proofs can have
     the same conclusion and therefore the same inexpensive hash. *)
  let module Offered = Hashtbl.Make (struct
    type t = thm
    let hash theorem = term_hash (conclusion theorem)
    let equal left right = Search_control.step control; left == right
  end) in
  let unique seen theorem =
    Search_control.step control;
    if Offered.mem seen theorem then false
    else (Offered.add seen theorem (); true) in
  let premises = Offered.create 32 and supplied = Offered.create 32 in
  let sources = List.filter (unique premises) (List.map snd g.asl) in
  let ths = List.filter (fun theorem ->
      unique supplied theorem &&
      (* A closed supplied fact receives fresh schematic type variables;
         the same theorem in the premise role is fixed. Preserve both roles
         where they have deliberately different instantiation policies. *)
      ((hypotheses theorem = [] && context theorem = []) || not (Offered.mem premises theorem))) ths in
  let all = g.w :: g.ctx @ List.concat_map (fun th -> conclusion th :: hypotheses th) (sources @ ths) in
  let pb =
    { control; bound = g.bound; propositional; decision = Option.value decision ~default:Schemas.lem;
      custom_decision = Option.is_some decision; decisions = Term_nodes.create 32; counter = 0;
      used = free_variables_of_list all; fixed = g.ctx @ free_variables_of_list all;
      witnesses = g.ctx; discharges = []; constants = []; left_out = 0;
      circuits = (if propositional then Option.map (fun create -> create g) circuits else None);
      pending = [] }
  in
  let visited = Term_nodes.create 32 in
  let rec constants tm acc =
    Search_control.step control;
    if Term_nodes.mem visited tm then acc
    else begin
      Term_nodes.add visited tm ();
      match tm with
      | Constant (_, ty) when List.is_empty (type_variables ty) && not (List.exists (alpha_equal tm) acc) -> tm :: acc
      | Application (f, x, _) -> constants f (constants x acc)
      | Abstraction (_, b, _) -> constants b acc
      | Variable _ | Constant _ -> acc
    end
  in
  pb.constants <- List.fold_right constants all [];
  (* A closed theorem holds at every instance of its type variables, which
     are renamed apart from the goal's and made flexible; any other theorem
     is used as it stands, as {!Search.fact} uses it. *)
  let taken_types = ref (List.concat_map term_type_variables all) in
  let fresh_type () =
    let rec go n =
      let ty = make_type_variable (Printf.sprintf "?%d" n) in
      if List.exists (type_equal ty) !taken_types then go (n + 1) else (taken_types := ty :: !taken_types; ty)
    in
    go 0
  in
  let supplied th =
    if not (List.is_empty (hypotheses th)) || not (List.is_empty (context th)) then (th, [])
    else
      let subs = List.map (fun tv -> (fresh_type (), to_type_variable tv)) (term_type_variables (conclusion th)) in
      ((if List.is_empty subs then th else instantiate_type_variables subs th), List.map fst subs)
  in
  (* The goal's universal, implicational and negative structure is taken
     apart first, as {!Blast} takes it apart, and only what is left is
     denied. *)
  let rec strip w =
    (* Any other conclusion is proved by refuting its negation. *)
    match[@warning "-4"] connective w with
    | Imp (p, q) ->
        let extra, restore = strip q in
        (p :: extra, fun th -> discharge p (restore th))
    | Forall (v, b) ->
        let c = fresh_fixed ~witness:true pb v in
        let extra, restore = strip (substitute [ (c, to_variable v) ] b) in
        (extra, fun th -> generalise c (restore th))
    | Neg p -> ([ p ], fun th -> not_intro (discharge p th))
    | Falsity -> ([], fun th -> th)
    | _ ->
        (* Establish the decision before search, so an unsupported constructive
           formula is a search refusal rather than a reconstruction error. *)
        let decision = decide pb w in
        ([ make_negation w ], fun th -> disj_cases decision (assumption w) (contradiction w th))
  in
  let assumed, restore = strip g.w in
  let items =
    List.map (fun th -> { vars = []; type_variables = []; ds = [ conclusion th ]; th }) sources
    @ List.map (fun th -> let th, type_variables = supplied th in { vars = []; type_variables; ds = [ conclusion th ]; th }) ths
    @ List.map (fun p -> { vars = []; type_variables = []; ds = [ p ]; th = assumption p }) assumed
  in
  let count = ref 0 and made = ref [] and unread = ref [] in
  let record clauses =
    made := List.rev_append clauses !made;
    unread := List.rev_append clauses !unread in
  let clausify_item item =
    Search_control.step control;
    let clauses = clausify pb (Option.map (fun retained -> retained - !count) retained) item in
    count := !count + List.length clauses;
    record clauses in
  (* Definitions of propositions met while clausifying are clausified in
     turn, as the equivalences their hypotheses state. *)
  let rec drain () =
    match pb.pending with
    | [] -> ()
    | pending ->
        pb.pending <- [];
        List.iter clausify_item (List.rev pending);
        drain () in
  List.iter (fun item -> clausify_item item; drain ()) items;
  (* Each atom of a local definition or a circuit is then defined by its
     own clauses, once, until no atom is left to read. *)
  Option.iter (fun reader ->
      let atoms = Queue.create () and seen = Term_nodes.create 64 in
      let read () =
        let clauses = !unread in
        unread := [];
        List.iter (fun clause -> List.iter (fun atom ->
            Search_control.step control;
            if not (Term_nodes.mem seen atom) then begin
              Term_nodes.add seen atom ();
              Queue.add atom atoms
            end) (Clause.terms clause)) clauses in
      read ();
      while not (Queue.is_empty atoms) do
        record (Circuit_clauses.expand reader ~bind:(bind pb) (Queue.pop atoms));
        drain ();
        read ()
      done) pb.circuits;
  let clauses = List.rev !made in
  if Search_control.tracing control then
    report control "%d clauses, %d left out" (List.length clauses) pb.left_out;
  let refutation =
    try refute control pb.fixed clauses
    with Refusal.Refused {reason = message; _} when pb.left_out > 0 ->
      Refusal.refuse (Printf.sprintf "%s (%d clauses were left out)" message pb.left_out)
  in
  (* Building the theorem, unlike finding the refutation, cannot fail but
     by a bug, which is not reported as a failed search. *)
  let build f = Search.reconstruct name f in
  (* A variable the clauses instantiated nowhere is still in the context,
     since it stood for an element of its type.  It is given one, where one
     is to be had, rather than the type assumed inhabited. *)
  let rec witness eigen th =
    let allowed v = List.exists (fun w -> alpha_equal v w) (pb.witnesses @ eigen) in
    match List.find_opt (fun v -> not (allowed v)) (context th) with
    | None -> th
    | Some v ->
        (* A type variable of its type that nothing else mentions may be
           read at any type, and [prop] has an element. *)
        let hidden = List.concat_map term_type_variables (g.w :: hypotheses th @ List.filter allowed (context th)) in
        let loose = List.filter (fun tv -> not (List.exists (type_equal tv) hidden)) (type_variables (type_of v)) in
        let th, v =
          if List.is_empty loose then (th, v)
          else
            let theta = List.map (fun tv -> (prop_type, to_type_variable tv)) loose in
            (build (fun () -> instantiate_type_variables theta th), instantiate theta v)
        in
        match inhabitant pb [] (type_of v) with
        | Some t -> witness eigen (build (fun () -> instantiate_theorem [ (t, to_variable v) ] th))
        | None ->
            Refusal.refuse
              (Printf.sprintf "resolution: the refutation needs an element of type %s, which may be empty"
                 (Printer.string_of_type (Printer.options Logical_syntax.initial) (type_of v)))
  in
  let introduced = List.map (function
      | Eigenvariable (c, _) | Definition (c, _, _) | Binding (c, _) -> c) pb.discharges in
  let refutation = witness introduced refutation in
  (* The eigenvariables and definitions are discharged latest first, since
     a later one's formula may mention an earlier one, and only where the
     refutation used them, so that an unused Skolem function costs nothing.
     A definition is discharged by instantiating its predicate at what it
     names, which makes the definition [∀xs. (λxs. d) xs ⇔ d], true by
     β-reduction. *)
  let discharge th = function
    | Eigenvariable (c, existence) ->
        let x, body = destruct_exists (conclusion existence) in
        let pattern = substitute [ (c, to_variable x) ] body in
        if List.exists (alpha_equal pattern) (hypotheses th) then build (fun () -> choose c existence th) else th
    | Definition (p, named, definition) ->
        if not (List.exists (alpha_equal definition) (hypotheses th)) then th
        else
          build (fun () ->
              let xs, d = strip_abstractions named in
              let reduced = if List.is_empty xs then reflexive d else list_beta_conversion (make_applications (named, xs)) in
              cut_hypothesis (generalise_list xs reduced) (instantiate_theorem [ (named, to_variable p) ] th))
    | Binding (variable, value) ->
        if not (List.exists (alpha_equal variable) (context th)) then th
        else
          build (fun () ->
              cut_hypothesis (reflexive value) (instantiate_theorem [ (value, to_variable variable) ] th))
  in
  let refutation = List.fold_left discharge refutation pb.discharges in
  (* An eigenvariable whose formula the refutation never used was not
     discharged, and is as loose as any other variable. *)
  let refutation = witness [] refutation in
  Search.conclude name g (build (fun () -> restore refutation))

let resolution ?(limits = default_limits) ?control ths =
  let refute control fixed clauses =
    let atoms = List.concat_map Clause.terms clauses in
    let fixed = List.filter (fun v -> not (is_flexible v)) (free_variables_of_list atoms) @ fixed in
    let order = Order.make ~step:(fun () -> Search_control.step control) ~fixed atoms in
    let empty = saturate control limits order fixed clauses in
    Search.reconstruct "resolution" (fun () -> Clause.theorem empty) in
  let tactic = refute_goal ~name:"resolution" ~propositional:false ~retained:(Some limits.retained)
      ?control refute ths in
  fun goal ->
    Mechanism_usage.(note_engine Superposition);
    if limits.given < 1 || limits.retained < 1 then invalid_arg "resolution limits must be positive";
    match tactic goal with
    | [], justify ->
        (* A refutation's clauses are derived from the facts themselves, so
           its theorem does not say which it rests on: one above the support
           of the goal's statement may rest on a classical step, or on a
           classical fact, that an intuitionistic proof from the same facts
           does without, and an offered fact it never used must not stop the
           attempt to find one, which is small beside the refutation. *)
        let th = justify [] in
        if World.leq (support th) (term_support goal.w) then ([], fun _ -> th)
        else Search.conclude "resolution" goal (Iprover.lower ?control ths goal th)
    | state -> state

let propositional ?control ?decision ?circuits ~refute ths =
  refute_goal ~name:"sat" ~propositional:true ~retained:None ?control ?decision ?circuits
    (fun _ _ clauses -> refute clauses) ths
