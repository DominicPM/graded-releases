(** The derived natural-deduction rules of Figure 3.  Nothing here is
    trusted.  Each rule is a proforma theorem,
    proved once from the kernel's connective definitions and then
    instantiated, so a rule's grade is the join of its premises' grades with
    the support of any new syntax. *)

[@@@warning "+4"]

open Kernel
open Syntax
open Conversion

let the_definition name = List.assoc name (definitions Signature.initial)

let t_def = the_definition "T"

let and_def = the_definition "/\\"

let imp_def = the_definition "==>"

let forall_def = the_definition "!"

let exists_def = the_definition "?"

let or_def = the_definition "\\/"

let f_def = the_definition "F"

let not_def = the_definition "~"

let uexists_def = the_definition "?!"

(** The variable [p : prop]. *)
let pvar = make_variable ("p", prop_type)

(** The variable [q : prop]. *)
let qvar = make_variable ("q", prop_type)

(** The variable [r : prop]. *)
let rvar = make_variable ("r", prop_type)

(** The proforma variable [a : prop]. *)
let avar = make_variable ("a", prop_type)

(** The proforma variable [b : prop]. *)
let bvar = make_variable ("b", prop_type)

(** The proforma variable [c : prop]. *)
let cvar = make_variable ("c", prop_type)

(** The proforma variable [p : α → prop]. *)
let pred_a = make_variable ("p", make_function_type (alpha_type, prop_type))

(** The variable [x : A]. *)
let x_a = make_variable ("x", alpha_type)

(** Apply a definition to arguments, beta-reducing the unfolded side after each. *)
let unfold_at def args =
  List.fold_left (fun th a -> conversion_rule (operand_conversion beta_conversion) (apply_to_theorem th a)) def args

let truth = equality_modus_ponens (sym t_def) (reflexive (make_abstraction (pvar, pvar)))

let from_equals_truth th = equality_modus_ponens (sym th) truth

let to_equals_truth =
  let t = make_variable ("t", prop_type) in
  let th1 = deduction_antisymmetry (assumption t) truth in
  let th2 = from_equals_truth (assumption (conclusion th1)) in
  let pth = deduction_antisymmetry th2 th1 in
  fun th -> equality_modus_ponens (instantiate_theorem [ (conclusion th, to_variable t) ] pth) th

(** {2 Conjunction} *)

(** The proforma [P /\\ Q |- s] for a projection [\\p q. s]. *)
let conjunct_pth select =
  let th = equality_modus_ponens (unfold_at and_def [ avar; bvar ]) (assumption (make_conjunction (avar, bvar))) in
  from_equals_truth (beta_rule (apply_to_theorem th (make_abstractions ([ pvar; qvar ], select))))

let conj =
  let f = make_variable ("f", make_function_type (prop_type, make_function_type (prop_type, prop_type))) in
  let pth =
    let th1 =
      application_congruence (apply_to_term f (to_equals_truth (assumption pvar))) (to_equals_truth (assumption qvar))
    in
    let th2 = abstraction_congruence f th1 in
    let th3 = beta_rule (apply_to_theorem (apply_to_theorem and_def pvar) qvar) in
    equality_modus_ponens (sym th3) th2
  in
  fun th1 th2 ->
    cut_hypothesis th2 (cut_hypothesis th1 (instantiate_theorem [ (conclusion th1, to_variable pvar); (conclusion th2, to_variable qvar) ] pth))

let left_conjunct =
  let pth = conjunct_pth pvar in
  fun th ->
    let l, r = destruct_conjunction (conclusion th) in
    cut_hypothesis th (instantiate_theorem [ (l, to_variable avar); (r, to_variable bvar) ] pth)

let right_conjunct =
  let pth = conjunct_pth qvar in
  fun th ->
    let l, r = destruct_conjunction (conclusion th) in
    cut_hypothesis th (instantiate_theorem [ (l, to_variable avar); (r, to_variable bvar) ] pth)

let conjunct_pair th = (left_conjunct th, right_conjunct th)

(** {2 Implication} *)

let modus_ponens =
  let pth =
    let th1 = beta_rule (apply_to_theorem (apply_to_theorem imp_def pvar) qvar) in
    let th2 = equality_modus_ponens th1 (assumption (make_implication (pvar, qvar))) in
    right_conjunct (equality_modus_ponens (sym th2) (assumption pvar))
  in
  fun ith th ->
    match as_implication (conclusion ith) with
    | None -> Refusal.refuse "modus_ponens: the major premise concludes no implication"
    | Some (ant, con) ->
        if alpha_equal ant (conclusion th) then
          cut_hypothesis th (cut_hypothesis ith (instantiate_theorem [ (ant, to_variable pvar); (con, to_variable qvar) ] pth))
        else Refusal.refuse "modus_ponens: the minor premise is not the major premise's antecedent"

let discharge =
  let pth = sym (beta_rule (apply_to_theorem (apply_to_theorem imp_def pvar) qvar)) in
  fun a th ->
    let th1 = conj (assumption a) th in
    let th2 = left_conjunct (assumption (conclusion th1)) in
    let th3 = deduction_antisymmetry th1 th2 in
    let th4 = instantiate_theorem [ (a, to_variable pvar); (conclusion th, to_variable qvar) ] pth in
    equality_modus_ponens th4 th3

let rec discharge_all th = match hypotheses th with [] -> th | h :: _ -> discharge_all (discharge h th)

let undischarge th = modus_ponens th (assumption (fst (destruct_implication (conclusion th))))

let rec undischarge_all th = if is_implication (conclusion th) then undischarge_all (undischarge th) else th

let add_assum tm th = modus_ponens (discharge tm th) (assumption tm)

let implication_antisymmetry_rule =
  let pq = make_implication (pvar, qvar) and qp = make_implication (qvar, pvar) in
  let imp = make_constant Signature.initial ("==>", []) in
  let pth1, pth2 = conjunct_pair (assumption (make_conjunction (pq, qp))) in
  let pth3 = deduction_antisymmetry (undischarge pth2) (undischarge pth1) in
  let pth4 = discharge_all (assumption qvar) and pth5 = assumption (make_equation (pvar, qvar)) in
  let pth6 =
    conj
      (equality_modus_ponens (sym (apply_to_theorem (apply_to_term imp pth5) qvar)) pth4)
      (equality_modus_ponens (sym (apply_to_term (make_application (imp, qvar)) pth5)) pth4)
  in
  let pth = deduction_antisymmetry pth6 pth3 in
  fun th1 th2 ->
    let p1, q1 = destruct_implication (conclusion th1) in
    equality_modus_ponens (instantiate_theorem [ (p1, to_variable pvar); (q1, to_variable qvar) ] pth) (conj th1 th2)

let equality_implication_rule =
  let peq = make_equation (pvar, qvar) in
  let pth1 = discharge peq (discharge pvar (equality_modus_ponens (assumption peq) (assumption pvar))) in
  let pth2 = discharge peq (discharge qvar (equality_modus_ponens (sym (assumption peq)) (assumption qvar))) in
  fun th ->
    let l, r = destruct_equation (conclusion th) in
    let theta = [ (l, to_variable pvar); (r, to_variable qvar) ] in
    (modus_ponens (instantiate_theorem theta pth1) th, modus_ponens (instantiate_theorem theta pth2) th)

let imp_trans =
  let pq = make_implication (pvar, qvar) and qr = make_implication (qvar, rvar) in
  let pth =
    List.fold_right discharge [ pq; qr; pvar ]
      (modus_ponens (assumption qr) (modus_ponens (assumption pq) (assumption pvar)))
  in
  fun th1 th2 ->
    let x, y = destruct_implication (conclusion th1) and y', z = destruct_implication (conclusion th2) in
    if not (alpha_equal y y') then Refusal.refuse "imp_trans: the first consequent is not the second antecedent"
    else modus_ponens (modus_ponens (instantiate_theorem [ (x, to_variable pvar); (y, to_variable qvar); (z, to_variable rvar) ] pth) th1) th2

(** {2 Universal quantification} *)

let specialise =
  let pth =
    let forall_p = make_application (make_constant Signature.initial ("!", []), pred_a) in
    let th1 = equality_modus_ponens (apply_to_theorem forall_def pred_a) (assumption forall_p) in
    let th2 = apply_to_theorem (conversion_rule beta_conversion th1) x_a in
    let th3 = conversion_rule (operand_conversion beta_conversion) th2 in
    discharge_all (from_equals_truth th3)
  in
  fun tm th ->
    let abs = operand (conclusion th) in
    let ty,_ = destruct_function_type (type_of abs) in
    let x = make_variable ("x", ty) and p = make_variable ("p", make_function_type (ty, prop_type)) in
    conversion_rule (try_conversion beta_conversion) (modus_ponens (instantiate_substitution ([ (abs, to_variable p); (tm, to_variable x) ], [ (ty, to_type_variable alpha_type) ]) pth) th)

let specialise_list tms th = List.fold_left (fun th tm -> specialise tm th) th tms

let generalise =
  let pth = sym (conversion_rule (operand_conversion beta_conversion) (apply_to_theorem forall_def pred_a)) in
  fun x th ->
    let qth = instantiate_type_variables [ (snd (destruct_variable x), to_type_variable alpha_type) ] pth in
    let ptm = operand (operand (conclusion qth)) in
    let th' = abstraction_congruence x (to_equals_truth th) in
    let phi = left_side (conclusion th') in
    equality_modus_ponens (instantiate_theorem [ (phi, to_variable ptm) ] qth) th'

let generalise_list xs th = List.fold_right generalise xs th

(** {2 Existential quantification} *)

let exists =
  let pth =
    let th1 = unfold_at exists_def [ pred_a ] in
    let all = make_forall (x_a, make_implication (make_application (pred_a, x_a), bvar)) in
    let th2 = specialise x_a (assumption all) in
    let th3 = discharge all (modus_ponens th2 (assumption (make_application (pred_a, x_a)))) in
    equality_modus_ponens (sym th1) (generalise bvar th3)
  in
  fun etm stm th ->
    let _, abs = destruct_application etm in
    let ty = type_of stm in
    let bth = try_conversion beta_conversion (make_application (abs, stm)) in
    let x = make_variable ("x", ty) and p = make_variable ("p", make_function_type (ty, prop_type)) in
    let cth = instantiate_substitution ([ (abs, to_variable p); (stm, to_variable x) ], [ (ty, to_type_variable alpha_type) ]) pth in
    cut_hypothesis (equality_modus_ponens (sym bth) th) cth

let simple_exists v th = exists (make_exists (v, conclusion th)) v th

let choose =
  let pth =
    let th1 = unfold_at exists_def [ pred_a ] in
    let th2 = specialise bvar (undischarge (fst (equality_implication_rule th1))) in
    let exists_p = make_application (make_constant Signature.initial ("?", []), pred_a) in
    discharge_all (discharge exists_p (undischarge th2))
  in
  fun v th1 th2 ->
    let abs = operand (conclusion th1) in
    let cmb = make_application (abs, v) in
    let reduced = try_conversion beta_conversion cmb in
    let pat = right_side (conclusion reduced) in
    if is_free_in v abs || is_free_in v (conclusion th2) then Refusal.refuse "choose: the witness escapes"
    else if List.exists (fun h -> not (alpha_equal h pat) && is_free_in v h) (hypotheses th2) then
      Refusal.refuse "choose: the witness occurs in a hypothesis"
    else
      let th3 = equality_modus_ponens reduced (assumption cmb) in
      let th4 = generalise v (discharge cmb (modus_ponens (discharge pat th2) th3)) in
      let ty = snd (destruct_variable v) in
      let p = make_variable ("p", make_function_type (ty, prop_type)) in
      let th5 = instantiate_substitution ([ (abs, to_variable p); (conclusion th2, to_variable bvar) ], [ (ty, to_type_variable alpha_type) ]) pth in
      modus_ponens (modus_ponens th5 th4) th1

(** {2 Disjunction} *)

(** The proforma [P |- P \\/ Q] or [Q |- P \\/ Q]. *)
let disj_pth left =
  let th2 = unfold_at or_def [ avar; bvar ] in
  let t = make_variable ("t", prop_type) in
  let pt = make_implication (avar, t) and qt = make_implication (bvar, t) in
  let th3 =
    if left then modus_ponens (assumption pt) (assumption avar) else modus_ponens (assumption qt) (assumption bvar)
  in
  equality_modus_ponens (sym th2) (generalise t (discharge pt (discharge qt th3)))

let left_disjunction =
  let pth = disj_pth true in
  fun th tm -> cut_hypothesis th (instantiate_theorem [ (conclusion th, to_variable avar); (tm, to_variable bvar) ] pth)

let right_disjunction =
  let pth = disj_pth false in
  fun tm th -> cut_hypothesis th (instantiate_theorem [ (tm, to_variable avar); (conclusion th, to_variable bvar) ] pth)

let disj_cases =
  let pth =
    let th2 = unfold_at or_def [ avar; bvar ] in
    let th3 = specialise cvar (equality_modus_ponens th2 (assumption (make_disjunction (avar, bvar)))) in
    undischarge (undischarge th3)
  in
  fun th0 th1 th2 ->
    let c1 = conclusion th1 and c2 = conclusion th2 in
    if not (alpha_equal c1 c2) then Refusal.refuse "disj_cases: the branches differ"
    else
      let l, r = destruct_disjunction (conclusion th0) in
      let th = instantiate_theorem [ (l, to_variable avar); (r, to_variable bvar); (c1, to_variable cvar) ] pth in
      cut_hypothesis (discharge r th2) (cut_hypothesis (discharge l th1) (cut_hypothesis th0 th))

(** {2 Negation and falsity} *)

let not_elim =
  let pth = unfold_at not_def [ avar ] in
  fun th -> equality_modus_ponens (instantiate_theorem [ (destruct_negation (conclusion th), to_variable avar) ] pth) th

let not_intro =
  let pth = sym (unfold_at not_def [ avar ]) in
  fun th ->
    let ant, con = destruct_implication (conclusion th) in
    if not (alpha_equal con falsity_term) then Refusal.refuse "not_intro: the consequent is not ⊥"
    else equality_modus_ponens (instantiate_theorem [ (ant, to_variable avar) ] pth) th

let to_equals_falsity =
  let pth =
    let th1 = not_elim (assumption (make_negation avar)) in
    let th2 = discharge falsity_term (specialise avar (equality_modus_ponens f_def (assumption falsity_term))) in
    discharge_all (implication_antisymmetry_rule th1 th2)
  in
  fun th -> modus_ponens (instantiate_theorem [ (destruct_negation (conclusion th), to_variable avar) ] pth) th

let from_equals_falsity =
  let pth =
    let th1 = equality_modus_ponens (assumption (make_equation (avar, falsity_term))) (assumption avar) in
    let th2 = discharge avar (specialise falsity_term (equality_modus_ponens f_def th1)) in
    discharge_all (not_intro th2)
  in
  fun th ->
    let l, r = destruct_equation (conclusion th) in
    if not (alpha_equal r falsity_term) then Refusal.refuse "from_equals_falsity: the right side is not ⊥" else modus_ponens (instantiate_theorem [ (l, to_variable avar) ] pth) th

let contradiction =
  let pth = specialise avar (equality_modus_ponens f_def (assumption falsity_term)) in
  fun tm th ->
    if not (alpha_equal (conclusion th) falsity_term) then Refusal.refuse "contradiction: the conclusion is not ⊥"
    else cut_hypothesis th (instantiate_theorem [ (tm, to_variable avar) ] pth)

(** {2 Unique existence} *)

let existence =
  let pth =
    let th1 = unfold_at uexists_def [ pred_a ] in
    discharge_all (left_conjunct (undischarge (fst (equality_implication_rule th1))))
  in
  fun th ->
    let abs = operand (conclusion th) in
    let ty,_ = destruct_function_type (type_of abs) in
    modus_ponens (instantiate_substitution ([ (abs, to_variable (make_variable ("p", make_function_type (ty, prop_type)))) ], [ (ty, to_type_variable alpha_type) ]) pth) th

let uexists_intro eth uth =
  let abs = operand (conclusion eth) in
  let ty,_ = destruct_function_type (type_of abs) in
  let th1 = conversion_rule (operand_conversion beta_conversion) (apply_to_theorem (instantiate_type_variables [ (ty, to_type_variable alpha_type) ] uexists_def) abs) in
  let _, u = destruct_conjunction (right_side (conclusion th1)) in
  let norm_u = beta_normalise_conversion u and norm_uth = beta_normalise_conversion (conclusion uth) in
  if not (alpha_equal (right_side (conclusion norm_u)) (right_side (conclusion norm_uth))) then
    Refusal.refuse "uexists_intro: the uniqueness theorem does not match"
  else
    let uth' = equality_modus_ponens (sym norm_u) (equality_modus_ponens norm_uth uth) in
    equality_modus_ponens (sym th1) (conj eth uth')

let uniqueness th =
  let abs = operand (conclusion th) in
  let ty,_ = destruct_function_type (type_of abs) in
  beta_rule (right_conjunct (equality_modus_ponens (unfold_at (instantiate_type_variables [ (ty, to_type_variable alpha_type) ] uexists_def) [ abs ]) th))

(** {2 Iterated connectives} *)

let rec conjuncts th = if is_conjunction (conclusion th) then conjuncts (left_conjunct th) @ conjuncts (right_conjunct th) else [ th ]

let rec list_conj = function [] -> truth | [ th ] -> th | th :: ths -> conj th (list_conj ths)

let rec conj_parts k th =
  if k < 0 then invalid_arg "conj_parts: negative count"
  else if k = 0 then []
  else if k = 1 then [ th ]
  else left_conjunct th :: conj_parts (k - 1) (right_conjunct th)

let rec exists_chain etm ws th =
  match ws with
  | [] -> th
  | w :: rest ->
      let y, b = destruct_exists etm in
      exists etm w (exists_chain (substitute [ (w, to_variable y) ] b) rest th)

let rec choose_chain_fresh avoid k th cont =
  if k = 0 then cont [] th
  else
    let y, b = destruct_exists (conclusion th) in
    let y' = variant (conclusion th :: hypotheses th @ avoid) y in
    let b = if term_equal y' y then b else substitute [ (y', to_variable y) ] b in
    choose y' th
      (choose_chain_fresh (y' :: avoid) (k - 1) (assumption b) (fun ws th ->
           cont (y' :: ws) th))

let choose_chain k th cont = choose_chain_fresh [] k th (fun _ th -> cont th)

let disj_inject ds i th =
  if i < 0 || i >= List.length ds then
    Refusal.refuse (Printf.sprintf "disj_inject: no disjunct %d among %d" i (List.length ds));
  if not (alpha_equal (conclusion th) (List.nth ds i)) then
    Refusal.refuse (Printf.sprintf "disj_inject: the theorem does not prove disjunct %d" i);
  let rec inject ds i = match ds with
    | [] -> assert false
    | [ _ ] -> th
    | first :: rest when i > 0 -> right_disjunction first (inject rest (i - 1))
    | _ :: rest -> left_disjunction th (make_disjunctions rest) in
  inject ds i

let rec disj_elim ds dth cont i =
  match ds with
  | [] -> Refusal.refuse "disj_elim: there are no disjuncts"
  | [ _ ] -> cont i dth
  | d :: rest ->
      disj_cases dth (cont i (assumption d)) (disj_elim rest (assumption (make_disjunctions rest)) cont (i + 1))

(* Each level adds one disjunction to the mapped tail and reads the rest of
   the given disjunction off its conclusion, so [k] disjuncts take [O(k)]
   rules where injecting each result separately would take [O(k²)]. *)
let disj_map ds dth f =
  let rec map ds dth i = match ds with
    | [] -> Refusal.refuse "disj_map: there are no disjuncts"
    | [ _ ] -> f i dth
    | d :: rest ->
        let tail = map rest (assumption (snd (destruct_disjunction (conclusion dth)))) (i + 1) in
        let head = f i (assumption d) in
        disj_cases dth (left_disjunction head (conclusion tail)) (right_disjunction (conclusion head) tail) in
  map ds dth 0

(** {2 Specialisation and generalisation} *)

module Names = Stdlib.Set.Make (String)

(** A variable whose name is none of [names], whatever its type: the
    variables a rule is specialised to are usually matched and
    type-instantiated next, and one that shared only its name with a
    variable of the goal would become that variable. *)
let rec named_apart names v =
  let name, ty = destruct_variable v in
  if Names.mem name names then named_apart names (make_variable (name ^ "'", ty)) else v

(** The names of the variables free in some of [terms]. *)
let free_names terms =
  List.fold_left (fun names tm ->
      List.fold_left (fun names v -> Names.add (fst (destruct_variable v)) names) names (free_set tm))
    Names.empty terms

let specialisation_variables avoid th =
  let vs, _ = strip_forall (conclusion th) in
  let names = free_names (avoid @ context th @ hypotheses th) in
  let _, reversed = List.fold_left (fun (names, variables) v ->
      let v' = named_apart names v in
      Names.add (fst (destruct_variable v')) names, v' :: variables) (names, []) vs in
  List.rev reversed

let specialise_all_preview avoid th =
  let variables = specialisation_variables avoid th in
  let body = List.fold_left (fun statement variable ->
      let binder, body = destruct_forall statement in
      if term_equal binder variable then body
      else substitute [variable, to_variable binder] body) (conclusion th) variables in
  variables, body

let specialise_all_variables avoid th =
  let variables, statement = specialise_all_preview avoid th in
  let theorem = List.fold_left (fun theorem variable -> specialise variable theorem) th variables in
  if not (alpha_equal (conclusion theorem) statement) then
    Refusal.refuse "specialise_all_variables: the derived statement differs from its preview";
  variables, theorem

let specialise_all th = snd (specialise_all_variables [] th)

let rename_outer_universals fresh th =
  let vs, body = strip_forall (conclusion th) in
  if List.length vs <> List.length fresh then invalid_arg "rename_outer_universals: one new variable for each outer universal";
  (* Of binders sharing a variable, the innermost is the one the body means:
     the outer ones are vacuous, and only take their new names. *)
  let _, substitution = List.fold_right2 (fun v fresh (seen, substitution) ->
      if List.exists (term_equal v) seen then seen, substitution
      else v :: seen, if term_equal v fresh then substitution else (fresh, to_variable v) :: substitution)
      vs fresh ([], []) in
  let target = List.fold_right (fun v body -> make_forall (v, body)) fresh (substitute substitution body) in
  equality_modus_ponens (reflexive target) th

let generalise_all th =
  let hyp_frees = free_variables_of_list (hypotheses th) in
  generalise_list (List.filter (fun v -> not (term_member v hyp_frees)) (free_variables (conclusion th))) th

let prove_iff l r l_to_r r_to_l =
  implication_antisymmetry_rule (discharge l (l_to_r (assumption l))) (discharge r (r_to_l (assumption r)))

let specialise_matching tm th =
  let v, _ = destruct_forall (conclusion th) in
  specialise tm (instantiate_type_variables (type_match (type_of v) (type_of tm) []) th)

(** Match the whole prefix before instantiating: a later bound variable may
    share a type-variable name with an earlier witness's actual type. Repeated
    instantiation would then change that witness instead of preserving it. *)
let specialise_matching_list tms th =
  let rec matching terms formula theta =
    match terms with
    | [] -> theta
    | tm :: rest ->
        let variable, body = destruct_forall formula in
        matching rest body (type_match (type_of variable) (type_of tm) theta)
  in
  let theta = matching tms (conclusion th) [] in
  specialise_list tms (instantiate_type_variables theta th)
