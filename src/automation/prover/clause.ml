[@@@warning "+4"]

(** Clauses, and the kernel derivations behind them.

    A clause [l1 ∨ ... ∨ ln] is held as the theorem
    [{l1', ..., ln'} ⊢ ⊥], where [l'] is [¬a] for a positive literal [a] and
    [a] for a negative one.  Every rule of the calculus is then a small
    rearrangement of hypotheses, and every one of them is intuitionistic.

    Nothing here is trusted: unification computes substitutions, the
    inferences say which theorems to combine, and the kernel builds them. *)

open Kernel
open Syntax

(** {2 Literals} *)

type literal = { sign : bool; atom : term }

(** The hypothesis a literal contributes.  A positive literal is denied; a
    negative one is asserted, which is where the double negation that would
    otherwise cost [C] is avoided. *)
let hypothesis l = if l.sign then make_negation l.atom else l.atom

let negate l = { l with sign = not l.sign }

(** Literals are compared so that alpha-variants are one literal, which is
    what makes a clause a set and factoring free. *)
let literal_order l1 l2 =
  let c = Stdlib.compare l1.sign l2.sign in
  if c <> 0 then c else alpha_compare l1.atom l2.atom

let same_literal l1 l2 = literal_order l1 l2 = 0

(** The literal a term denotes, reading a negation as a sign. *)
let literal_of_term tm =
  match as_negation tm with Some a -> { sign = false; atom = a }
  | None -> { sign = true; atom = tm }

let term_of_literal l = if l.sign then l.atom else make_negation l.atom

(** Whether a literal is an equation, and its two sides. *)
let dest_equation l = if is_equation l.atom then Some (left_side l.atom, right_side l.atom) else None

(** {2 Clauses} *)

type t = {
  lits : literal list;  (** sorted, without repetition *)
  proof : thm Lazy.t;
  vars : term list;  (** the variables an inference may instantiate *)
  type_variables : simple_type list;  (** and the type variables *)
  weight : int;
  derivation_frees : term list Lazy.t;  (** the free variables of the derivation's hypotheses and context *)
}

(** A clause weighs one for each literal and {!Syntax.term_size} for each
    atom: the given-clause loop prefers light clauses. *)
let clause_weight lits =
  let add a b = if a > max_int - b then max_int else a + b in
  List.fold_left (fun acc l -> add acc (add 1 (term_size l.atom))) 0 lits

(** Every literal a clause claims must be among its theorem's hypotheses.
    The converse is not checked, since the theorem also rests on the
    formulae the problem was stated in; and it does not need to be, because
    a hypothesis left undischarged is refused when the proof is finished,
    whereas a literal quietly discharged would not be noticed at all. *)
let verify c =
  let hypotheses = hypotheses (Lazy.force c.proof) in
  List.iter
    (fun l ->
      let h = hypothesis l in
      if not (List.exists (fun k -> alpha_equal k h) hypotheses) then
        invalid_arg "clause: a literal is not among the theorem's hypotheses")
    c.lits

let make vars type_variables lits proof =
  let lits = List.sort_uniq literal_order lits in
  let derivation_frees =
    lazy
      (let th = Lazy.force proof in
       free_variables_of_list (context th @ hypotheses th))
  in
  let c = { lits; proof; vars; type_variables; weight = clause_weight lits; derivation_frees } in
  c

let theorem c = Lazy.force c.proof

let literals c = c.lits

let is_empty c = List.is_empty c.lits

let weight c = c.weight

let variables c = c.vars

(** A clause from [Γ ⊢ l1 ∨ ... ∨ ln].  Each disjunct is taken in turn and
    contradicted against its own denial, which is what puts the literals
    into the hypotheses where the calculus wants them.  The operands of the
    right-nested disjunction are the literals, so a disjunction standing as
    a literal in its own right cannot be told apart from the clause it would
    make; nothing produces one. *)
let of_thm vars type_variables th =
  let ds = strip_disjunctions (conclusion th) in
  let lits = List.map literal_of_term ds in
  let proof =
    lazy
      (Logic.disj_elim ds th
         (fun i d ->
           let l = List.nth lits i in
           if l.sign then Logic.modus_ponens (Logic.not_elim (Conversion.assumption (make_negation l.atom))) d
           else Logic.modus_ponens (Logic.not_elim d) (Conversion.assumption l.atom))
         0)
  in
  make vars type_variables lits proof

(** {2 Substitutions and unification}

    {!Search} unifies too, but it binds only the metavariables it generated
    itself and carries the scope discipline a tableau needs to keep [generalise]
    and [choose] legal.  A saturated clause set has no eigenvariables left
    to protect and needs a substitution it can hand to the kernel, so the
    unifier is written out here instead.  Its shape is {!Search}'s. *)

type subst = {
  tms : (term * var) list;
  tys : (simple_type * type_variable) list;
  rigid : term list;  (** free variables which the unification must not bind *)
}

let identity = { tms = []; tys = []; rigid = [] }

let is_identity s = List.is_empty s.tms && List.is_empty s.tys

let bound_term s v =
  let rec go = function
    | [] -> None
    | (t, w) :: rest -> if alpha_equal (var_term w) v then Some t else go rest
  in
  go s.tms

(** Type substitutions are idempotent: binding a variable also substitutes it
    through every earlier range. Kernel substitutions are simultaneous, so a
    chain of unresolved bindings must never be passed to [instantiate]/[instantiate_type_variables]. *)
let types s tm = if List.is_empty s.tys then tm else instantiate s.tys tm

let rec walk s tm = match tm with Variable _ -> ( match bound_term s tm with Some t -> walk s t | None -> tm) | Constant _ | Application _ | Abstraction _ -> tm

let rec unify_type flex s ty1 ty2 =
  let a = substitute_types s.tys ty1 and b = substitute_types s.tys ty2 in
  let bind variable replacement =
    if List.exists (type_equal variable) (type_variables replacement) then None
    else
      let variable = to_type_variable variable in
      Some
        { s with
          tys = (replacement, variable)
                :: List.map (fun (ty, v) -> (substitute_types [ (replacement, variable) ] ty, v)) s.tys }
  in
  if type_equal a b then Some s
  else
    (* Types of any other pair of shapes do not unify. *)
    match[@warning "-4"] (a, b) with
    | Type_variable _, _ when List.exists (type_equal a) flex -> bind a b
    | _, Type_variable _ when List.exists (type_equal b) flex -> bind b a
    | Type_application (c, xs, _), Type_application (d, ys, _) when symbol_equal c d && List.length xs = List.length ys ->
        List.fold_left2
          (fun acc x y -> match acc with None -> None | Some s -> unify_type flex s x y)
          (Some s) xs ys
    | _ -> None

let pairs_of s =
  List.map (fun (t, v) -> (types s t, to_variable (types s (var_term v)))) s.tms

let apply s tm =
  if is_identity s then tm
  else
    let pairs = pairs_of s in
    let rec go tm =
      match List.filter (fun (_, v) -> is_free_in (var_term v) tm) pairs with [] -> tm | active -> go (substitute active tm)
    in
    go (types s tm)

(* The substitution is capture-avoiding, so a variable bound inside the
   candidate is not a free occurrence of the variable being solved for. *)
let occurs s v tm = is_free_in v (apply s tm)

let unifiable vars v = List.exists (fun w -> alpha_equal w v) vars

(** First-order unification with both sorts of substitution kept consistent.
    A type binding may identify previously distinct name/type variable pairs.
    Replay the existing term equations in that case: merely retyping a map
    could leave duplicate domains, self-bindings, or cycles. Each replay binds
    at least one previously unbound type variable. *)
let rec solve vars flex s = function
  | [] -> Some s
  | (t, u) :: rest as equations -> (
      let a = walk s (types s t) and b = walk s (types s u) in
      match unify_type flex s (type_of a) (type_of b) with
      | None -> None
      | Some typed when typed.tys != s.tys ->
          solve vars flex { typed with tms = [] } (List.map (fun (t, v) -> (t, var_term v)) s.tms @ equations)
      | Some _ ->
          if alpha_equal a b then solve vars flex s rest
          else
            let flexible v =
              unifiable (List.map (types s) vars) v
              && not (unifiable (List.map (types s) s.rigid) v)
            in
            let bind v term =
              if occurs s v term then None
              else solve vars flex { s with tms = (term, to_variable v) :: s.tms } rest
            in
            (* Terms of any other pair of shapes do not unify. *)
            match[@warning "-4"] (a, b) with
            | Variable _, _ when flexible a -> bind a b
            | _, Variable _ when flexible b -> bind b a
            | Application (f, x, _), Application (g, y, _) -> solve vars flex s ((f, g) :: (x, y) :: rest)
            | _ -> None)

(** Continue a single substitution while matching a whole clause. *)
let unify_from s vars flex t u =
  let rigid = List.filter (fun v -> not (unifiable vars v)) (free_variables_of_list [ t; u ]) in
  let rigid = List.sort_uniq alpha_compare (rigid @ s.rigid) in
  (* A later literal can reveal a rigid variable which an earlier type
     instantiation identified with a flexible one. Recheck those bindings. *)
  let typed_rigid = List.map (types s) rigid in
  if List.exists (fun (_, v) -> unifiable typed_rigid (var_term v)) s.tms then
    solve vars flex { s with tms = []; rigid } (List.map (fun (t, v) -> (t, var_term v)) s.tms @ [ (t, u) ])
  else solve vars flex { s with rigid } [ (t, u) ]

let unify vars flex t u = unify_from identity vars flex t u

(** Applying a substitution goes through the kernel's own substitutions, so
    that a replacement whose variables a binder would capture is renamed
    apart.  A replacement may mention a variable the substitution also binds,
    so it is repeated until nothing is left to do, which terminates because
    the occurs check refused every cycle. *)
let apply_literal s l = { l with atom = apply s l.atom }

let apply_thm s th =
  if is_identity s then th
  else
    let th = if List.is_empty s.tys then th else instantiate_type_variables s.tys th in
    let pairs = pairs_of s in
    let rec go th =
      let live v =
        is_free_in v (conclusion th)
        || List.exists (is_free_in v) (hypotheses th)
        || List.exists (fun w -> alpha_equal w v) (context th)
      in
      match List.filter (fun (_, v) -> live (var_term v)) pairs with [] -> th | active -> go (Conversion.instantiate_theorem active th)
    in
    go th

(** Which of a clause's variables a substitution leaves standing.  Only
    variables that were already open to instantiation are kept: a variable
    of the goal's own context may well appear in a replacement, and it must
    stay rigid, since the goal fixed it. *)
let surviving s vars =
  let images = List.map (apply s) vars in
  let rigid = List.map (types s) s.rigid in
  List.map (types s) vars |> List.sort_uniq alpha_compare
  |> List.filter (fun v -> not (unifiable rigid v) && List.exists (is_free_in v) images)

let remaining s type_variables = List.filter (fun ty -> type_equal (substitute_types s.tys ty) ty) type_variables

let with_vars vars type_variables s c =
  make vars type_variables (List.map (apply_literal s) c.lits) (lazy (apply_thm s (Lazy.force c.proof)))

let instantiate s c = if is_identity s then c else with_vars (surviving s c.vars) (remaining s c.type_variables) s c

(** {2 Renaming apart}

    Flexible term and type variables belong to their own clause.  Fresh
    names must avoid rigid variables too, including those hidden in the
    hypotheses and context of either derivation an inference will
    instantiate: a substitution applied to a theorem reaches every free
    occurrence of the variables it binds, so a fresh name that a source
    formula already used would be substituted into that formula.  Renaming
    for an inference therefore forces both derivations.  Subsumption applies
    no substitution to any theorem, so it renames against the literals
    alone and leaves both derivations lazy. *)

let terms c = List.map (fun l -> l.atom) c.lits

let proof_terms c =
  let th = Lazy.force c.proof in
  conclusion th :: context th @ hypotheses th

let type_variables_of_terms terms = List.concat_map term_type_variables terms |> List.sort_uniq type_compare

(** The renaming is returned as well as applied, so that a literal the
    caller chose out of the old clause can be carried across to the new
    one.  Sorting a clause's literals depends on their terms, so a position
    in the old clause means nothing in the renamed one.  With [derivation]
    the fresh names also avoid everything the clause's own derivation
    mentions; without it the derivation is left unforced. *)
let rename_with ~derivation ?(avoid_types = []) avoid c =
  if List.is_empty c.vars && List.is_empty c.type_variables then (c, identity)
  else
    let own = c.vars @ terms c @ if derivation then Lazy.force c.derivation_frees else [] in
    let own_types = if derivation && not (List.is_empty c.type_variables) then type_variables_of_terms (proof_terms c) else [] in
    let tys =
      rename_type_variables_apart ~avoid:(avoid_types @ c.type_variables @ own_types @ type_variables_of_terms (avoid @ own)) c.type_variables
    in
    (* Avoid names at every type, since later type instantiation can identify
       variables that currently have the same name at different types. *)
    let taken = ref (List.map (fun v -> fst (destruct_variable v)) (free_variables_of_list (avoid @ own))) in
    let subst =
      List.map
        (fun v ->
          let typed = Kernel.instantiate tys v in
          let v' = variant (List.map (fun name -> make_variable (name, type_of typed)) !taken) typed in
          taken := fst (destruct_variable v') :: !taken;
          (v', to_variable v))
        c.vars
    in
    let s = { tms = subst; tys; rigid = [] } in
    (* The renamed variables are the images of the old ones, so they cannot
       be found by asking which of the old ones survived. *)
    (with_vars (List.map (apply s) c.vars) (List.map (substitute_types tys) c.type_variables) s c, s)

let rename ?avoid_types avoid c = rename_with ~derivation:true ?avoid_types avoid c

(** What a clause's renaming must stay apart from: every variable and type
    variable of the other clause, in its literals and, for an inference, in
    its derivation, where a type variable may occur only in a constant or
    in the erased syntax of a hypothesis. *)
let apart ~derivation other c =
  let avoid = other.vars @ terms other @ if derivation then Lazy.force other.derivation_frees else [] in
  let avoid_types =
    if List.is_empty c.type_variables then [] else other.type_variables @ type_variables_of_terms (if derivation then proof_terms other else terms other)
  in
  rename_with ~derivation ~avoid_types avoid c

(** Rename two clauses apart for an inference between them.  The second is
    renamed away from everything in the first.  The first keeps its names
    unless one of its flexible variables or type variables is rigid in the
    second — in its literals, or hidden in its derivation — which the
    unifier would otherwise bind there; then it is renamed away from the
    second first.  A type variable can be flexible in one clause and rigid
    in another although both came from one polymorphic theorem: an
    existential eliminated by an eigenvariable fixes the type it is at. *)
let rename_apart c1 c2 =
  let rigid2 = List.filter (fun v -> not (unifiable c2.vars v)) (Lazy.force c2.derivation_frees) in
  let rigid_types2 =
    if List.is_empty c1.type_variables then [] else List.filter (fun ty -> not (type_member ty c2.type_variables)) (type_variables_of_terms (proof_terms c2))
  in
  let c1, s1 =
    if List.exists (unifiable rigid2) c1.vars || List.exists (fun ty -> type_member ty rigid_types2) c1.type_variables then
      apart ~derivation:true c2 c1
    else (c1, identity)
  in
  let c2, s2 = apart ~derivation:true c1 c2 in
  (c1, s1, c2, s2)

(** {2 Prefiltering}

    Most pairs of literals cannot unify, and most of those differ already at
    the symbol heading them.  That symbol is read off before anything is
    renamed or unified: a declared constant with the number of its
    arguments, or a rigid variable by name with that number, while a head
    some substitution may yet replace, or an abstraction, admits anything.
    Two literals whose heads are both known and differ never unify, and the
    derivations of their clauses need not even be forced to find that
    out. *)

type head = Symbol of int * int | Rigid of string * int

let head vars tm =
  let h, args = strip_applications tm in
  match h with
  | Constant (s, _) -> Some (Symbol (s.stamp, List.length args))
  | Variable { var_name = x; _ } when not (unifiable vars h) -> Some (Rigid (x, List.length args))
  | Variable _ | Application _ | Abstraction _ -> None

let compatible vars1 t vars2 u =
  match (head vars1 t, head vars2 u) with Some a, Some b -> a = b | _ -> true

(** {2 Eligible literals}

    An inference is worth making only on a literal nothing in its clause is
    strictly greater than, which is what keeps the search from going round
    a clause it has already used.  Where a clause holds a negative literal,
    one of them is selected, and then that clause takes part in an
    inference only through it: as the negative side of a resolution, as the
    clause rewritten by a superposition, or in an equality resolution.  A
    clause with a selected literal is never the positive side of a
    resolution, nor supplies the equation of a superposition, nor is
    factored for equality.  This is the selection strategy of Bachmair and
    Ganzinger's superposition calculus, and it is complete: the selected
    negative literal has to be refuted before the rest of its clause is of
    any use, and the inferences it rules out are ones the refutation of
    that literal makes redundant.  It prunes a great deal, since most
    clauses of a problem hold a negative literal.

    A literal the order declines to judge is greater than nothing, so it
    stays eligible.  Losing the ordering therefore costs inferences, not
    proofs. *)

let literal_greater order flexible l k = Order.greater order ~flexible_types:flexible l.atom k.atom

let selected c = List.find_opt (fun l -> not l.sign) c.lits

(** Whether a clause has no selected literal, so that its positive literals
    may take part in inferences. *)
let unselected c = Option.is_none (selected c)

let eligible order flexible c mgu l =
  let image k = apply_literal mgu k in
  let l = image l in
  not (List.exists (fun k -> literal_greater order flexible (image k) l) c.lits)

(** Whether a literal may stand as the negative side of a resolution: the
    selected one if there is one, and otherwise any eligible literal. *)
let eligible_negative order flexible c mgu l =
  match selected c with Some s -> same_literal s l | None -> eligible order flexible c mgu l

(** {2 The calculus}

    Every derivation below rearranges hypotheses with [discharge], [not_intro]
    and {!Conversion.cut_hypothesis}, or discharges one against a reflexivity.  None of
    them reaches for a schema, so the grade of what comes out is the join of
    what went in, and a refutation is only ever as classical as the clauses
    it started from. *)

(** The literals of a clause other than one of them, under a substitution.
    A literal the substitution makes the same as that one goes too: the
    kernel keeps hypotheses as a set, so its hypothesis is the one the
    inference discharges, and the derived clause no longer holds it. *)
let others mgu c l =
  let l = apply_literal mgu l in
  List.filter_map (fun k -> let k = apply_literal mgu k in if same_literal k l then None else Some k) c.lits

let derived mgu vars type_variables lits proof = make (surviving mgu vars) (remaining mgu type_variables) lits proof

(** Binary resolution.  The clause carrying the positive literal has [¬p]
    among its hypotheses and the other has [p]; discharging [p] from the
    second gives exactly the [¬p] the first is waiting for.  Note the
    direction: discharging [¬p] instead would leave [¬¬p], and stripping
    that is where a resolution prover would otherwise become classical.
    The two clauses must already be renamed apart. *)
let resolve_apart order c1 l1 c2 l2 =
  if l1.sign = l2.sign then None
  else
    let vars = c1.vars @ c2.vars and flex = c1.type_variables @ c2.type_variables in
    match unify vars flex l1.atom l2.atom with
    | None -> None
    | Some mgu ->
        let positive, lp, negative, ln = if l1.sign then (c1, l1, c2, l2) else (c2, l2, c1, l1) in
        let flexible = remaining mgu flex in
        if not (unselected positive && eligible order flexible positive mgu lp
                && eligible_negative order flexible negative mgu ln)
        then None
        else
          let p = apply mgu lp.atom in
          let proof =
            lazy
              (let tp = apply_thm mgu (Lazy.force positive.proof)
               and tn = apply_thm mgu (Lazy.force negative.proof) in
               Conversion.cut_hypothesis (Logic.not_intro (Logic.discharge p tn)) tp)
          in
          Some (derived mgu vars flex (others mgu positive lp @ others mgu negative ln) proof)

let resolve order c1 l1 c2 l2 =
  if l1.sign = l2.sign || not (compatible c1.vars l1.atom c2.vars l2.atom) then None
  else
    let c1, s1, c2, s2 = rename_apart c1 c2 in
    resolve_apart order c1 (apply_literal s1 l1) c2 (apply_literal s2 l2)

(** Factoring.  Two literals of one clause that unify become one literal,
    and one hypothesis, as soon as the substitution is applied: nothing else
    is needed, because the kernel keeps hypotheses as a set modulo alpha. *)
let factor c l1 l2 =
  if l1.sign <> l2.sign || same_literal l1 l2 then None
  else
    match unify c.vars c.type_variables l1.atom l2.atom with None -> None | Some mgu -> Some (instantiate mgu c)

(** Equality resolution: a clause holding [s ≠ t] has [s = t] among its
    hypotheses, and where the two sides unify, reflexivity discharges it.
    The literal must be the selected one. *)
let eq_resolve c l =
  match (l.sign, dest_equation l) with
  | false, Some (s, t) when (match selected c with Some k -> same_literal k l | None -> false) -> (
      match unify c.vars c.type_variables s t with
      | None -> None
      | Some mgu ->
          let proof =
            lazy (Conversion.cut_hypothesis (Conversion.reflexive (apply mgu s)) (apply_thm mgu (Lazy.force c.proof)))
          in
          Some (derived mgu c.vars c.type_variables (others mgu c l) proof))
  | _ -> None

(** {2 Positions}

    A position addresses one subterm: [0] goes to the function of an
    application, [1] to its argument, and [2] under an abstraction. *)

let rec subterm_at path tm =
  (* Any other path leaves the term. *)
  match[@warning "-4"] (path, tm) with
  | [], _ -> Some tm
  | 0 :: rest, Application (f, _, _) -> subterm_at rest f
  | 1 :: rest, Application (_, x, _) -> subterm_at rest x
  | 2 :: rest, Abstraction (_, b, _) -> subterm_at rest b
  | _ -> None

let rec replace_at path z tm =
  (* Any other path leaves the term. *)
  match[@warning "-4"] (path, tm) with
  | [], _ -> z
  | 0 :: rest, Application (f, x, _) -> make_application (replace_at rest z f, x)
  | 1 :: rest, Application (f, x, _) -> make_application (f, replace_at rest z x)
  | 2 :: rest, Abstraction (v, b, _) -> make_abstraction (var_term v, replace_at rest z b)
  | _ -> invalid_arg "clause: no such position"

(** The positions superposition rewrites at: the whole term, and in turn
    each argument of an application and the body of an abstraction, and so
    on down.  Three kinds of position are not offered.

    - A variable a substitution may replace.  Superposition into one is not
      needed for completeness and is ruinous in practice.  A [fixed]
      variable is as good as a constant, and is offered.
    - The head of an application, [f] in [f a b], and a partial application,
      [f a] in it.  In first-order logic neither is a term, so a first-order
      refutation never rewrites at one, and the calculus is complete
      without them; offering them would multiply the positions of every
      atom for inferences that only a higher-order problem could use.
    - Anything inside a λ-abstraction at the head of an application, which
      first-order logic does not have either. *)
let positions ?(step = ignore) ?(fixed = []) tm =
  let rec term path tm acc =
    step ();
    let acc = if is_variable tm && not (unifiable fixed tm) then acc else List.rev path :: acc in
    match tm with
    | Application _ -> arguments path tm acc
    | Abstraction (_, b, _) -> term (2 :: path) b acc
    | Variable _ | Constant _ -> acc
  (* The arguments of an application, reached down its function spine: the
     last argument at [1], the one before it at [0; 1], and so on. *)
  and arguments path tm acc =
    step ();
    match tm with Application (f, x, _) -> arguments (0 :: path) f (term (1 :: path) x acc) | Variable _ | Constant _ | Abstraction _ -> acc
  in
  List.rev (term [] tm [])

(** {2 Superposition}

    An equation cannot be got out of the clause that holds it: from a
    hypothesis [¬(s = t)] the most one can derive is [¬¬(s = t)], and
    stripping that is exactly the classical step this representation exists
    to avoid.  So the equation is assumed instead, the other clause is
    refuted under it, and the [¬(s = t)] that comes back is resolved against
    the clause it came from.  Superposition is binary resolution on the
    equality literal, with a congruence in the middle.

    The congruence is built by abstracting the position and beta-reducing at
    each side, which costs the same four kernel steps however deep the
    position is, and never calls [abstraction_congruence] — which would refuse the job,
    since the equation is a live hypothesis throughout. *)

(** Superposition between clauses already renamed apart. *)
let superpose_apart order c_eq l_eq c_into l_into path =
  match (l_eq.sign, dest_equation l_eq) with
  | true, Some (left, right) ->
      let vars = c_eq.vars @ c_into.vars and flex = c_eq.type_variables @ c_into.type_variables in
      (* A positive literal is rewritten only in a clause with nothing
         selected, and a negative one only if it is the selected one. *)
      let into_eligible flexible mgu =
        if l_into.sign then unselected c_into && eligible order flexible c_into mgu l_into
        else eligible_negative order flexible c_into mgu l_into in
      let attempt (s, t, flipped) =
        match subterm_at path l_into.atom with
        | None -> None
        | Some target -> (
            if is_variable target && unifiable c_into.vars target then None
            else
              match unify vars flex s target with
              | None -> None
              | Some mgu ->
                  let sx = apply mgu s and tx = apply mgu t in
                  let flexible = remaining mgu flex in
                  (* The equation must not be used in the direction that
                     makes the term grow, or rewriting with it would not
                     terminate.  Where the order cannot say, both directions
                     are offered and the search pays for it. *)
                  if Order.greater order ~flexible_types:flexible tx sx then None
                  else if not (unselected c_eq && eligible order flexible c_eq mgu l_eq && into_eligible flexible mgu)
                  then None
                  else
                    let atom = apply mgu l_into.atom in
                    let wrap a = if l_into.sign then make_negation a else a in
                    let z = variant (free_variables_of_list [ atom; sx; tx ]) (make_variable ("z", type_of sx)) in
                    let hd_z = wrap (replace_at path z atom) in
                    let result = { l_into with atom = replace_at path tx atom } in
                    let eqn = apply mgu l_eq.atom in
                    let proof =
                      lazy
                        (let assumed = Conversion.assumption eqn in
                         let eq = if flipped then Conversion.sym assumed else assumed in
                         let abs = make_abstraction (z, hd_z) in
                         let at side = Conversion.beta_conversion (make_application (abs, side)) in
                         let cong = transitivity (Conversion.sym (at sx)) (transitivity (Conversion.apply_to_term abs eq) (at tx)) in
                         (* [application_congruence] does not check what the congruence
                            is about, and a wrong one would weaken silently
                            rather than fail, so it is checked here. *)
                         if not (alpha_equal (left_side (conclusion cong)) (wrap atom)) then
                           invalid_arg "clause: the congruence is about the wrong term";
                         let back = equality_modus_ponens (Conversion.sym cong) (Conversion.assumption (right_side (conclusion cong))) in
                         let refuted = Conversion.cut_hypothesis back (apply_thm mgu (Lazy.force c_into.proof)) in
                         Conversion.cut_hypothesis
                           (Logic.not_intro (Logic.discharge eqn refuted))
                           (apply_thm mgu (Lazy.force c_eq.proof)))
                    in
                    Some
                      (derived mgu vars flex
                         (others mgu c_eq l_eq @ others mgu c_into l_into @ [ result ])
                         proof))
      in
      List.filter_map attempt [ (left, right, false); (right, left, true) ]
  | _ -> []

(** Whether rewriting the subterm of an atom at a position with an equation
    could unify at all, by the heads of its two sides. *)
let rewrites c_eq l_eq c_into atom path =
  match (dest_equation l_eq, subterm_at path atom) with
  | Some (left, right), Some target ->
      compatible c_eq.vars left c_into.vars target || compatible c_eq.vars right c_into.vars target
  | _ -> false

let superpose order c_eq l_eq c_into l_into path =
  if not (l_eq.sign && rewrites c_eq l_eq c_into l_into.atom path) then []
  else
    let c_eq, s_eq, c_into, s_into = rename_apart c_eq c_into in
    superpose_apart order c_eq (apply_literal s_eq l_eq) c_into (apply_literal s_into l_into) path

(** Every binary inference between two clauses: resolution on each pair of
    literals, and superposition of each clause's equations into the other.
    The clauses are renamed apart once for all of them, and only where some
    pair of literals passes the prefilter, since renaming forces both
    derivations.  A clause paired with itself is superposed into its copy
    in one direction only, the other being the same inference. *)
let inferences order ?(step = ignore) ?(fixed = []) c1 c2 =
  let resolvable =
    List.concat_map
      (fun l ->
        List.filter_map
          (fun k ->
            step ();
            let positive = if l.sign then c1 else c2 in
            if l.sign <> k.sign && unselected positive && compatible c1.vars l.atom c2.vars k.atom then Some (l, k)
            else None)
          c2.lits)
      c1.lits
  in
  let rewritable c_eq c_into =
    if not (unselected c_eq) then []
    else
    List.concat_map
      (fun l ->
        step ();
        if not (l.sign && Option.is_some (dest_equation l)) then []
        else
          List.concat_map
            (fun k ->
              step ();
              List.filter_map
                (fun path -> step (); if rewrites c_eq l c_into k.atom path then Some (l, k, path) else None)
                (positions ~step ~fixed k.atom))
            c_into.lits)
      c_eq.lits
  in
  let forwards = rewritable c1 c2 and backwards = if c1 == c2 then [] else rewritable c2 c1 in
  if List.is_empty resolvable && List.is_empty forwards && List.is_empty backwards then []
  else
    let r1, s1, r2, s2 = rename_apart c1 c2 in
    List.filter_map (fun (l, k) -> step (); resolve_apart order r1 (apply_literal s1 l) r2 (apply_literal s2 k)) resolvable
    @ List.concat_map
        (fun (l, k, path) -> step (); superpose_apart order r1 (apply_literal s1 l) r2 (apply_literal s2 k) path)
        forwards
    @ List.concat_map
        (fun (l, k, path) -> step (); superpose_apart order r2 (apply_literal s2 l) r1 (apply_literal s1 k) path)
        backwards

(** Equality factoring, which superposition needs for completeness.  From
    [s = t] and [s' = t'] with [s] and [s'] unified, the second equation is
    discharged against the first and the difference of their right sides is
    denied instead.  Either equation may be read either way round, so all
    four orientations are tried.

    Two degenerate cases are not drawn.  Where the unifier also makes the
    other sides the same, the two equations become one literal, and the
    conclusion would deny [t = t] beside it: ordinary factoring already
    gives that clause without the denial, and here the derivation would
    rest on the first equation while the literal set lost it with the
    second.  Where it makes the first equation a reflexivity, the
    conclusion holds it and is a tautology; its denied difference would
    then be the second equation itself, which the derivation discharges. *)
let eq_factor c l1 l2 =
  match (l1.sign, l2.sign, dest_equation l1, dest_equation l2) with
  | true, true, Some (s1, t1), Some (s2, t2) when not (same_literal l1 l2) && unselected c ->
      let orientations (s, t) = [ (s, t, false); (t, s, true) ] in
      List.concat_map
        (fun (s, t, flipped1) ->
          List.filter_map
            (fun (s', t', flipped2) ->
              if not (compatible c.vars s c.vars s') then None
              else
                match unify c.vars c.type_variables s s' with
                | None -> None
                | Some mgu ->
                    let u = apply mgu s and a = apply mgu t and b = apply mgu t' in
                    if alpha_equal a b || alpha_equal u a then None
                    else
                      let first = apply mgu l1.atom and second = apply mgu l2.atom in
                      let difference = { sign = false; atom = make_equation (a, b) } in
                      let proof =
                        lazy
                          (* [u = b] from the second equation and [b = a] from
                             the difference give [u = a], the first equation
                             the right way round, which its denial refutes. *)
                          (let oriented flipped th = if flipped then Conversion.sym th else th in
                           let chain =
                             transitivity (oriented flipped2 (Conversion.assumption second)) (Conversion.sym (Conversion.assumption (make_equation (a, b))))
                           in
                           let denied =
                             Logic.modus_ponens (Logic.not_elim (Conversion.assumption (make_negation first))) (oriented flipped1 chain)
                           in
                           Conversion.cut_hypothesis
                             (Logic.not_intro (Logic.discharge second denied))
                             (apply_thm mgu (Lazy.force c.proof)))
                      in
                      Some (derived mgu c.vars c.type_variables (others mgu c l2 @ [ difference ]) proof))
            (orientations (s2, t2)))
        (orientations (s1, t1))
  | _ -> []

(** {2 Redundancy} *)

(** Whether every literal of the first clause matches one of the second
    under a single substitution, so that the second says no more than the
    first and may be dropped.  Only the first clause's variables move: the
    second stands for its own instances, not for the first's.

    Nothing is derived, and no substitution reaches a theorem, so neither
    derivation is forced: the first clause is renamed apart from the
    second's literals alone.  Before that, each of its literals must have a
    partner of the same sign whose head could match.  Two literals of the
    first may match the same literal of the second; that is still
    subsumption, and refusing it would only lose deletions. *)
let subsumes ?(step = ignore) ?(limit = 4096) c d =
  if limit < 1 then invalid_arg "clause subsumption limit must be positive";
  if List.length c.lits > List.length d.lits then false
  else
    let exception Limit in
    let left = ref limit in
    let charge () =
      if !left = 0 then raise Limit;
      step ();
      decr left in
    try
      let c, _ = apart ~derivation:false d c in
      let candidates = List.map (fun l ->
          let choices = List.filter (fun k ->
              charge ();
              l.sign = k.sign && compatible c.vars l.atom [] k.atom) d.lits in
          l, choices) c.lits in
      if List.exists (fun (_, choices) -> List.is_empty choices) candidates then false
      else
        (* Restrictive literals settle shared variables before a collection
           of unary literals can enumerate every possible assignment. *)
        let candidates = List.stable_sort (fun (_, a) (_, b) -> Int.compare (List.length a) (List.length b)) candidates in
        let rec go s = function
          | [] -> true
          | (l, choices) :: rest ->
              List.exists (fun k ->
                  charge ();
                  match unify_from s c.vars c.type_variables l.atom k.atom with Some s -> go s rest | None -> false) choices in
        go identity candidates
    with Limit -> false

(** A clause holding a literal and its negation, or an asserted
    reflexivity, is true however its variables are read and can be
    dropped. *)
let tautology c =
  List.exists (fun l -> List.exists (fun k -> same_literal k (negate l)) c.lits) c.lits
  || List.exists
       (fun l -> l.sign && match dest_equation l with Some (s, t) -> alpha_equal s t | None -> false)
       c.lits

(** {2 An index for subsumption}

    {!subsumes} refuses at once a pair in which some literal of the first
    clause has a known head that no literal of the second, of its sign,
    could match.  The index finds the clauses that pass that test without
    asking the others: it files each clause under the heads it requires as
    a subsumer, read with its own variables, and under the heads it presents
    as a subsumee, read with none.  A query then asks [subsumes] of exactly
    the clauses whose required heads the other clause presents, newest
    first, so its answer is the one asking every clause would give. *)

module Index = struct
  type clause = t

  (** A literal's sign, and its head. *)
  type key = bool * head

  module Ids = Stdlib.Set.Make (Int)

  type entry = {
    clause : clause;
    required : key list;  (** the known heads of its literals, under its variables *)
    present : key list;  (** the known heads of its literals, under none *)
    open_signs : bool list;  (** the signs of its literals whose head admits anything *)
    anchor : key option;  (** the required head it is filed under *)
  }

  (** A set of clause identities with its size, which picks the rarest
      head to file a clause under or to look one up by. *)
  type bucket = { mutable ids : Ids.t; mutable size : int }

  type t = {
    entries : (int, entry) Hashtbl.t;
    mutable next : int;
    mutable all : Ids.t;
    anchored : (key, bucket) Hashtbl.t;
    mutable unanchored : Ids.t;
    containing : (key, bucket) Hashtbl.t;
    opened : (bool, bucket) Hashtbl.t;
    mutable listed : clause list option;
  }

  let create () = {
    entries = Hashtbl.create 64; next = 0; all = Ids.empty; anchored = Hashtbl.create 64;
    unanchored = Ids.empty; containing = Hashtbl.create 64; opened = Hashtbl.create 2; listed = None }

  let keys vars c =
    List.sort_uniq compare
      (List.filter_map (fun l -> Option.map (fun head -> (l.sign, head)) (head vars l.atom)) c.lits)

  let open_signs c =
    List.sort_uniq compare (List.filter_map (fun l -> if Option.is_none (head [] l.atom) then Some l.sign else None) c.lits)

  let ids table key = match Hashtbl.find_opt table key with Some bucket -> bucket.ids | None -> Ids.empty
  let size table key = match Hashtbl.find_opt table key with Some bucket -> bucket.size | None -> 0

  let file table key id =
    match Hashtbl.find_opt table key with
    | Some bucket -> bucket.ids <- Ids.add id bucket.ids; bucket.size <- bucket.size + 1
    | None -> Hashtbl.replace table key { ids = Ids.singleton id; size = 1 }

  let unfile table key id =
    match Hashtbl.find_opt table key with
    | Some bucket ->
        bucket.ids <- Ids.remove id bucket.ids;
        bucket.size <- bucket.size - 1;
        if bucket.size = 0 then Hashtbl.remove table key
    | None -> invalid_arg "clause index: a clause is not filed under its own head"

  let rarest table = function
    | [] -> None
    | key :: keys ->
        Some (List.fold_left (fun best key -> if size table key < size table best then key else best) key keys)

  (** Whether every head [required] has a partner among a clause's
      [present] heads, or a literal of its sign that admits anything. *)
  let admits required present open_signs =
    List.for_all (fun ((sign, _) as key) -> List.mem sign open_signs || List.mem key present) required

  let add index clause =
    let id = index.next in
    index.next <- id + 1;
    let required = keys clause.vars clause in
    let anchor = rarest index.anchored required in
    let entry = { clause; required; present = keys [] clause; open_signs = open_signs clause; anchor } in
    Hashtbl.replace index.entries id entry;
    index.all <- Ids.add id index.all;
    (match anchor with
     | Some key -> file index.anchored key id
     | None -> index.unanchored <- Ids.add id index.unanchored);
    List.iter (fun key -> file index.containing key id) entry.present;
    List.iter (fun sign -> file index.opened sign id) entry.open_signs;
    index.listed <- None

  let remove index id =
    let entry = Hashtbl.find index.entries id in
    Hashtbl.remove index.entries id;
    index.all <- Ids.remove id index.all;
    (match entry.anchor with
     | Some key -> unfile index.anchored key id
     | None -> index.unanchored <- Ids.remove id index.unanchored);
    List.iter (fun key -> unfile index.containing key id) entry.present;
    List.iter (fun sign -> unfile index.opened sign id) entry.open_signs;
    index.listed <- None

  let subsumed index ~subsumes d =
    let present = keys [] d and open_signs = open_signs d in
    (* A literal of [d] that admits anything satisfies the anchor of any
       clause of its sign, so then every clause is a candidate. *)
    let candidates =
      if open_signs <> [] then index.all
      else List.fold_left (fun candidates key -> Ids.union candidates (ids index.anchored key)) index.unanchored present in
    Seq.exists (fun id ->
        let entry = Hashtbl.find index.entries id in
        admits entry.required present open_signs && subsumes entry.clause d)
      (Ids.to_rev_seq candidates)

  let remove_subsumed index ~subsumes c =
    let required = keys c.vars c in
    let candidates =
      match rarest index.containing required with
      | None -> index.all
      | Some ((sign, _) as key) -> Ids.union (ids index.containing key) (ids index.opened sign) in
    let removed = Seq.filter (fun id ->
        let entry = Hashtbl.find index.entries id in
        admits required entry.present entry.open_signs && subsumes c entry.clause)
        (Ids.to_rev_seq candidates) in
    List.iter (remove index) (List.of_seq removed)

  let clauses index =
    match index.listed with
    | Some clauses -> clauses
    | None ->
        let clauses = Ids.fold (fun id clauses -> (Hashtbl.find index.entries id).clause :: clauses) index.all [] in
        index.listed <- Some clauses;
        clauses
end
