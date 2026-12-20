(** Instances of the kernel's thirteen foundational schemas.  Each instance
    carries the grade of its schema joined with the support of the syntax
    supplied. *)

[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

let the_axiom name = List.assoc name (axioms Signature.initial)

let eta_ax = the_axiom "eta_ax"

let unique_choice_ax = the_axiom "unique_choice"

let nat_induction_ax = the_axiom "nat_induction"

let nat_recursion_ax = the_axiom "nat_recursion"

let kreisel_putnam_ax = the_axiom "kreisel_putnam"

let wlem_ax = the_axiom "weak_excluded_middle"

let prelinearity_ax = the_axiom "prelinearity"

let smetanich_ax = the_axiom "smetanich"

let lem_ax = the_axiom "excluded_middle"

let countable_choice_ax = the_axiom "countable_choice"

let dependent_choice_ax = the_axiom "dependent_choice"

let boolean_prime_ideal_ax = the_axiom "boolean_prime_ideal"

let choice_ax = the_axiom "choice"

let eta t =
  let dom, cod = destruct_function_type (type_of t) in
  specialise t (instantiate_type_variables [ (dom, to_type_variable alpha_type); (cod, to_type_variable beta_type) ] eta_ax)

(** Instantiate a relational schema at a relation [r : A -> B -> prop]. *)
let relational ax r =
  let dom, rest = destruct_function_type (type_of r) in
  let cod, _ = destruct_function_type rest in
  specialise r (instantiate_type_variables [ (dom, to_type_variable alpha_type); (cod, to_type_variable beta_type) ] ax)

let unique_choice r = relational unique_choice_ax r

let choice r = relational choice_ax r

let lem p = specialise p lem_ax

let wlem p = specialise p wlem_ax

let prelinearity p q = specialise_list [ p; q ] prelinearity_ax

let kreisel_putnam p q r = specialise_list [ p; q; r ] kreisel_putnam_ax

let smetanich p q = specialise_list [ p; q ] smetanich_ax

let countable_choice r =
  let _, rest = destruct_function_type (type_of r) in
  let a, _ = destruct_function_type rest in
  specialise r (instantiate_type_variables [ (a, to_type_variable alpha_type) ] countable_choice_ax)

let dependent_choice r =
  let a, _ = destruct_function_type (type_of r) in
  specialise r (instantiate_type_variables [ (a, to_type_variable alpha_type) ] dependent_choice_ax)

let boolean_prime_ideal zero one meet join complement filter =
  specialise_list [ zero; one; meet; join; complement; filter ]
    (instantiate_type_variables [ (type_of zero, to_type_variable beta_type) ] boolean_prime_ideal_ax)

let nat_induction pred = specialise pred nat_induction_ax

let nat_recursion initial step =
  specialise_list [ initial; step ] (instantiate_type_variables [ (type_of initial, to_type_variable alpha_type) ] nat_recursion_ax)

let rec stable ?decided p =
  let stable = stable ?decided in
  let doubly = make_negation (make_negation p) in
  let absurd part held = modus_ponens (not_elim (assumption (make_negation part))) held in
  (* [¬¬p ⊢ ¬¬x] from a proof of [x] under [p]. *)
  let through x from_p =
    not_intro (discharge (make_negation x) (modus_ponens (not_elim (assumption doubly)) (not_intro (discharge p (absurd x from_p))))) in
  (* [¬¬p ⊢ x] from a proof of [x] under [p] and [¬¬x ⊢ x]. *)
  let using x stable_x from_p = modus_ponens (discharge (make_negation (make_negation x)) stable_x) (through x from_p) in
  let both a b = Option.bind (stable a) (fun stable_a -> Option.map (fun stable_b -> (stable_a, stable_b)) (stable b)) in
  let from_decision () =
    Option.bind decided (fun decided ->
        Option.map (fun decision ->
            disj_cases decision (assumption p) (contradiction p (modus_ponens (not_elim (assumption doubly)) (assumption (make_negation p)))))
          (decided p)) in
  let otherwise structural = match structural with Some _ -> structural | None -> from_decision () in
  match connective p with
  | Truth -> Some truth
  | Falsity -> Some (modus_ponens (not_elim (assumption doubly)) (not_intro (discharge p (assumption p))))
  | Neg a ->
      let affirmed = not_intro (discharge (make_negation a) (absurd a (assumption a))) in
      Some (not_intro (discharge a (modus_ponens (not_elim (assumption doubly)) affirmed)))
  | Conj (a, b) ->
      otherwise (Option.map (fun (stable_a, stable_b) ->
          let left, right = conjunct_pair (assumption p) in
          conj (using a stable_a left) (using b stable_b right)) (both a b))
  | Imp (a, b) ->
      otherwise (Option.map (fun stable_b -> discharge a (using b stable_b (modus_ponens (assumption p) (assumption a)))) (stable b))
  | Forall (v, b) ->
      let x = variant (free_variables p) v in
      let body = substitute [ (x, to_variable v) ] b in
      (* A decision in [stable body] may rest on hypotheses of its own,
         which must leave [x] free for the generalisation. *)
      let doubly_body = make_negation (make_negation body) in
      let free stable_body =
        if List.exists (fun h -> is_free_in x h && not (alpha_equal h doubly_body)) (hypotheses stable_body) then None
        else Some stable_body in
      otherwise (Option.map (fun stable_body ->
          let general = generalise x (using body stable_body (specialise x (assumption p))) in
          if conclusion general == p then general else equality_modus_ponens (alpha (conclusion general) p) general)
          (Option.bind (stable body) free))
  | Eq (a, b) when type_equal (type_of a) prop_type ->
      otherwise (Option.map (fun (stable_a, stable_b) ->
          let forwards = using b stable_b (equality_modus_ponens (assumption p) (assumption a))
          and backwards = using a stable_a (equality_modus_ponens (sym (assumption p)) (assumption b)) in
          deduction_antisymmetry backwards forwards) (both a b))
  | Disj _ | Eq _ | Exists _ | Uexists _ | Other -> from_decision ()

let stable_cases p restored th =
  let excluded = make_disjunction (p, make_negation p) and q = conclusion restored in
  let denied = make_negation excluded and unproved = make_negation q in
  (* [⊢ ¬¬(p ∨ ¬p)]: a refutation of [p ∨ ¬p] refutes [p], and so proves its other side. *)
  let refuting held = modus_ponens (not_elim (assumption denied)) held in
  let doubly = not_intro (discharge denied (refuting (right_disjunction p (not_intro (discharge p (refuting (left_disjunction (assumption p) (make_negation p)))))))) in
  let refuted = modus_ponens (not_elim doubly) (not_intro (discharge excluded (modus_ponens (not_elim (assumption unproved)) th))) in
  cut_hypothesis (not_intro (discharge unproved refuted)) restored

let reductio p th =
  let denial = make_negation p in
  if not (List.exists (fun hypothesis -> Work_budget.step (); alpha_equal denial hypothesis) (hypotheses th)) then
    contradiction p th
  else
    match stable p with
    | Some restored -> cut_hypothesis (not_intro (discharge denial th)) restored
    | None -> disj_cases (lem p) (assumption p) (contradiction p th)

(** Whether a term contains no beta-redex. *)
let rec beta_normal = function
  | Application (Abstraction _, _, _) -> false
  | Application (f, x, _) -> beta_normal f && beta_normal x
  | Abstraction (_, body, _) -> beta_normal body
  | Variable _ | Constant _ -> true

(** The Skolem constructions compare their result with a beta-reduced
    choice instance, so they work on a beta-normal premise. *)
let normalised th = if beta_normal (conclusion th) then th else beta_rule th

let rec unique_skolem_normal vs th =
  match vs with
  | [] -> th
  | v :: rest ->
      let inner = unique_skolem_normal rest (specialise v th) in
      let g, body = destruct_unique_exists (conclusion inner) in
      let fty = make_function_type (type_of v, type_of g) in
      let avoid = free_variables body @ [ v; g ] in
      let f = variant avoid (make_variable ("f", fty)) in
      let f' = variant (f :: avoid) (make_variable ("f'", fty)) in
      let spec_of h = make_forall (v, substitute [ (make_application (h, v), to_variable g) ] body) in
      let raw_existence = modus_ponens (beta_rule (unique_choice (make_abstractions ([ v; g ], body)))) (generalise v inner) in
      let existence = equality_modus_ponens (alpha (conclusion raw_existence) (make_exists (f, spec_of f))) raw_existence in
      let hyp_tm = make_conjunction (spec_of f, spec_of f') in
      let hf, hf' = conjunct_pair (assumption hyp_tm) in
      let at_v =
        modus_ponens (specialise_list [ make_application (f, v); make_application (f', v) ] (uniqueness inner)) (conj (specialise v hf) (specialise v hf'))
      in
      let f_eq = transitivity (sym (eta f)) (transitivity (abstraction_congruence v at_v) (eta f')) in
      beta_rule (uexists_intro existence (generalise_list [ f; f' ] (discharge hyp_tm f_eq)))

(** [through_predicate skolemise vs th] is [skolemise vs] applied to [th :
    ⊢ ∀v1 ... vn. ∃!y. P] by way of [∀v1 ... vn. ∃!y. q v1 ... vn y] for
    a fresh predicate variable [q]: [skolemise] runs on that, whose size is
    linear in [n] whatever the size of [P], and the result is instantiated
    at [q := λv1 ... vn y. P] and beta-reduced once. *)
let through_predicate skolemise vs th =
  (* [P] at [v1 ... vn], read off the statement: specialising the theorem
     would rebuild it once for each variable. *)
  let bound, matrix = List.fold_left (fun (bound, statement) _ ->
      let v, body = destruct_forall statement in (v :: bound, body)) ([], conclusion th) vs in
  let y, body = destruct_unique_exists
      (substitute (List.map2 (fun v u -> (v, to_variable u)) vs (List.rev bound)) matrix) in
  let predicate_ty = List.fold_right (fun v range -> make_function_type (type_of v, range)) (vs @ [ y ]) prop_type in
  let q = variant (free_variables (conclusion th) @ vs @ [ y ]) (make_variable ("q", predicate_ty)) in
  let abstract = List.fold_right (fun v statement -> make_forall (v, statement)) vs
      (make_unique_exists (y, make_applications (q, vs @ [ y ]))) in
  let general = generalise q (discharge abstract (skolemise vs (assumption abstract))) in
  modus_ponens (beta_rule (specialise (make_abstractions (vs @ [ y ], body)) general)) th

(** Unique choice over several variables, by halves: the function of the
    second half for each value of the first, and then the function of the
    first half. A step of {!unique_skolem_normal} rebuilds its premise, in
    which the function it introduces is applied to every remaining
    variable, so taking the variables one at a time would cost the square
    of their number for each of them; by halves, each on a premise through
    {!through_predicate}, the whole costs about the square once. *)
let rec skolemise_halves vs th =
  through_predicate (fun vs th ->
      match vs with
      | [] | [ _ ] -> unique_skolem_normal vs th
      | _ ->
          let left = List.filteri (fun index _ -> 2 * index < List.length vs) vs in
          let right = List.filteri (fun index _ -> 2 * index >= List.length vs) vs in
          skolemise_halves left (generalise_list left (skolemise_halves right (specialise_list left th))))
    vs th

(* Halving restates the premise over [v1 ... vn], so a variable that is also
   free in it is taken one at a time instead. *)
let unique_skolem vs th =
  match vs with
  | [] -> th
  | _ ->
      let th = normalised th in
      if List.exists (fun v -> is_free_in v (conclusion th)) vs then unique_skolem_normal vs th
      else skolemise_halves vs th

(** The existence half of {!unique_skolem}, over {!choice} rather than unique
    choice, and so without the uniqueness obligation that makes the other one
    long.  With no variables there is nothing to do and no choice is taken,
    which is what keeps a lone existential off [Ch]. *)
let rec skolem_normal vs th =
  match vs with
  | [] -> th
  | v :: rest ->
      let inner = skolem_normal rest (specialise v th) in
      let g, body = destruct_exists (conclusion inner) in
      let fty = make_function_type (type_of v, type_of g) in
      let f = variant (free_variables body @ [ v; g ]) (make_variable ("f", fty)) in
      let spec_of h = make_forall (v, substitute [ (make_application (h, v), to_variable g) ] body) in
      let raw = modus_ponens (beta_rule (choice (make_abstractions ([ v; g ], body)))) (generalise v inner) in
      equality_modus_ponens (alpha (conclusion raw) (make_exists (f, spec_of f))) raw

let skolem vs th = match vs with [] -> th | _ -> skolem_normal vs (normalised th)
