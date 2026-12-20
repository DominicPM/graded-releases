(** Conversions for quantifiers: the one-point rules and vacuous
    quantifiers; see the interface.  Nothing here is trusted. *)

[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

(** Eliminate a witness fixed by an equality anywhere in a conjunction.
    The other conjuncts retain their order. In particular [P x ∧ x = a]
    computes just as [x = a ∧ P x] does, without deciding [P]. *)
let exists_equation_conversion tm =
  let x, body = destruct_exists tm in
  let rec leaves acc = function
    | [] -> List.rev acc
    | p :: rest when is_conjunction p ->
        let l, r = destruct_conjunction p in leaves acc (l :: r :: rest)
    | p :: rest -> leaves (p :: acc) rest
  in
  let parts = leaves [] [body] in
  let candidate p =
    if not (is_equation p) then None else
    let l, r = destruct_equation p in
    if term_equal l x && not (is_free_in x r) then Some (r, false)
    else if term_equal r x && not (is_free_in x l) then Some (l, true)
    else None
  in
  let index, (a, flip) =
    match List.find_map (fun (i, p) -> Option.map (fun value -> i, value) (candidate p))
        (List.mapi (fun i p -> i, p) parts) with
    | Some found -> found
    | None -> Refusal.refuse "one-point rule: no conjunct equates the witness with a term free of it"
  in
  let rec proofs acc = function
    | [] -> List.rev acc
    | th :: rest when is_conjunction (conclusion th) ->
        let l, r = conjunct_pair th in proofs acc (l :: r :: rest)
    | th :: rest -> proofs (th :: acc) rest
  in
  let without_selected xs = List.filteri (fun i _ -> i <> index) xs in
  let remaining = without_selected parts in
  let target = substitute [(a, to_variable x)] (make_conjunctions remaining) in
  let forward =
    let pieces = proofs [] [assumption body] in
    let eq = List.nth pieces index in
    let eq = if flip then sym eq else eq in
    choose x (assumption tm) (substitution_rule [eq] (list_conj (without_selected pieces)))
  in
  let backward =
    let rec separate count th =
      if count = 0 then [] else if count = 1 then [th] else
      let first, rest = conjunct_pair th in first :: separate (count - 1) rest
    in
    let evidence = separate (List.length remaining) (assumption target) in
    let rec rebuild i available p =
      if is_conjunction p then
        let l, r = destruct_conjunction p in
        let lth, i, available = rebuild i available l in
        let rth, i, available = rebuild i available r in
        conj lth rth, i, available
      else if i = index then reflexive a, i + 1, available
      else match available with
        | th :: rest -> th, i + 1, rest
        | [] -> invalid_arg "one-point rule: a conjunct has no evidence"
    in
    let body_a, _, _ = rebuild 0 evidence body in
    exists tm a body_a
  in
  implication_antisymmetry_rule (discharge tm forward) (discharge target backward)

(** {3 The one-point rule for a universal}

    The body of a universal [∀i. B] is read as a spine of binders and
    premises down to a conclusion, and each premise as a tree of
    conjunctions and existentials over its leaves.  A leaf [i = t] or
    [t = i], with [t] free of [i], fixes [i]; a disjunction with such a leaf
    in one of its disjuncts fixes it in that case. *)

(** Whether a leaf fixes [i]. *)
let fixes i p =
  is_equation p
  && (let l, r = destruct_equation p in
      (term_equal l i && not (is_free_in i r)) || (term_equal r i && not (is_free_in i l)))

(** A premise as the conversions below go through it: a conjunction, a
    disjunction or an existential, and anything else as a leaf. *)
type premise_view =
  | Conjoined of term * term
  | Disjoined of term * term
  | Existential of term * term
  | Atomic

let premise_view p =
  match as_conjunction p, as_disjunction p, as_exists p with
  | Some (a, b), _, _ -> Conjoined (a, b)
  | None, Some (a, b), _ -> Disjoined (a, b)
  | None, None, Some (x, q) -> Existential (x, q)
  | None, None, None -> Atomic

(** The next step of a spine of universals and implications, or its end. *)
type spine_view =
  | Spine_forall of term * term
  | Spine_premise of term * term
  | Spine_end

let spine_view tm =
  match as_forall tm, as_implication tm with
  | Some (x, b), _ -> Spine_forall (x, b)
  | None, Some (p, b) -> Spine_premise (p, b)
  | None, None -> Spine_end

(** Whether a premise has a leaf fixing [i] under its conjunctions and
    existentials, and, with [through_disjunctions], its disjunctions.  A
    binder named [i] hides it. *)
let rec premise_fixes ~through_disjunctions i p =
  match premise_view p with
  | Conjoined (a, b) -> premise_fixes ~through_disjunctions i a || premise_fixes ~through_disjunctions i b
  | Disjoined (a, b) when through_disjunctions ->
      premise_fixes ~through_disjunctions i a || premise_fixes ~through_disjunctions i b
  | Existential (x, q) -> (not (term_equal x i)) && premise_fixes ~through_disjunctions i q
  | Disjoined _ | Atomic -> fixes i p

type premise_shape = Both of premise_shape * premise_shape | Witnessed of premise_shape | Leaf

type spine_step = Bound | Premise of premise_shape

(** The spine of a body with every binder renamed apart from [avoid]: its
    steps, the new binders in order, the leaves of its premises in order,
    and its conclusion. *)
let spine_of avoid body =
  let avoid = ref avoid and binders = ref [] and leaves = ref [] in
  let fresh x =
    let y = variant !avoid x in
    avoid := y :: !avoid;
    binders := y :: !binders;
    y
  in
  let rec premise p =
    match premise_view p with
    | Conjoined (a, b) ->
        let left = premise a in
        Both (left, premise b)
    | Existential (x, q) ->
        let y = fresh x in
        Witnessed (premise (substitute [ (y, to_variable x) ] q))
    | Disjoined _ | Atomic ->
        leaves := p :: !leaves;
        Leaf
  in
  let rec spine tm =
    match spine_view tm with
    | Spine_forall (x, b) ->
        let y = fresh x in
        let steps, c = spine (substitute [ (y, to_variable x) ] b) in
        (Bound :: steps, c)
    | Spine_premise (p, b) ->
        let shape = premise p in
        let steps, c = spine b in
        (Premise shape :: steps, c)
    | Spine_end -> ([], tm)
  in
  let steps, c = spine body in
  (steps, List.rev !binders, List.rev !leaves, c)

(** [⊢ tm = tm[s/v]] from [⊢ v = s]. *)
let transport eq tm =
  let v, s = destruct_equation (conclusion eq) in
  let f = make_abstraction (v, tm) in
  transitivity (sym (beta_conversion (make_application (f, v)))) (transitivity (apply_to_term f eq) (beta_conversion (make_application (f, s))))

(** Eliminate [i] from [∀i. B] where a leaf of a premise, under its
    conjunctions and existentials, fixes it: every binder, the existentials'
    among them, becomes universal, outermost, and the other leaves become
    premises of the instance of the conclusion. *)
let forall_leaf_conversion tm =
  let i, body = destruct_forall tm in
  let steps, binders, leaves, c = spine_of (i :: free_variables tm) body in
  let selected =
    match List.find_index (fixes i) leaves with
    | Some k -> k
    | None -> Refusal.refuse "forall_equation_conversion: no premise fixes the bound variable"
  in
  let l, r = destruct_equation (List.nth leaves selected) in
  let value, flip = if term_equal l i && not (is_free_in i r) then (r, false) else (l, true) in
  let instance = substitute [ (value, to_variable i) ] in
  let premises = List.filteri (fun k _ -> k <> selected) leaves |> List.map instance in
  let result = make_iterated_forall (binders, List.fold_right (fun p q -> make_implication (p, q)) premises (instance c)) in
  let forward th =
    let rec premise p shape binders n =
      match shape, binders with
      | Both (left, right), _ ->
          let a, b = destruct_conjunction p in
          let tha, binders, n = premise a left binders n in
          let thb, binders, n = premise b right binders n in
          (conj tha thb, binders, n)
      | Witnessed shape, y :: binders ->
          let x, q = destruct_exists p in
          let thq, binders, n = premise (substitute [ (y, to_variable x) ] q) shape binders n in
          (exists p y thq, binders, n)
      | Leaf, _ -> ((if n = selected then reflexive (left_side p) else assumption p), binders, n + 1)
      | Witnessed _, [] -> invalid_arg "forall_equation_conversion: too few binders"
    in
    let rec spine th steps binders n =
      match steps, binders with
      | [], _ -> th
      | Bound :: steps, y :: binders -> spine (specialise y th) steps binders n
      | Premise shape :: steps, _ ->
          let pth, binders, n = premise (fst (destruct_implication (conclusion th))) shape binders n in
          spine (modus_ponens th pth) steps binders n
      | Bound :: _, [] -> invalid_arg "forall_equation_conversion: too few binders"
    in
    generalise_list binders (List.fold_right discharge premises (spine (specialise value th) steps binders 0))
  in
  let backward th =
    let finish c found =
      let eq = List.assoc selected found in
      let eq = if flip then sym eq else eq in
      let premises =
        List.filter_map
          (fun (k, leaf) -> if k = selected then None else Some (equality_modus_ponens (transport eq (conclusion leaf)) leaf))
          found
      in
      equality_modus_ponens (sym (transport eq c)) (List.fold_left modus_ponens (specialise_list binders th) premises)
    in
    let rec premise pth shape binders n k =
      match shape, binders with
      | Both (left, right), _ ->
          let a, b = conjunct_pair pth in
          premise a left binders n (fun binders n found_a ->
              premise b right binders n (fun binders n found_b -> k binders n (found_a @ found_b)))
      | Witnessed shape, y :: binders ->
          let x, q = destruct_exists (conclusion pth) in
          choose y pth (premise (assumption (substitute [ (y, to_variable x) ] q)) shape binders n k)
      | Leaf, _ -> k binders (n + 1) [ (n, pth) ]
      | Witnessed _, [] -> invalid_arg "forall_equation_conversion: too few binders"
    in
    let rec spine tm steps binders n found =
      match steps, binders with
      | [], _ -> finish tm (List.rev found)
      | Bound :: steps, y :: binders ->
          let x, b = destruct_forall tm in
          generalise y (spine (substitute [ (y, to_variable x) ] b) steps binders n found)
      | Premise shape :: steps, _ ->
          let p, b = destruct_implication tm in
          discharge p
            (premise (assumption p) shape binders n (fun binders n leaves ->
                 spine b steps binders n (List.rev_append leaves found)))
      | Bound :: _, [] -> invalid_arg "forall_equation_conversion: too few binders"
    in
    generalise i (spine body steps binders 0 [])
  in
  prove_iff tm result forward backward

type premise_move = Left | Right | Inside

(** The way through a premise's conjunctions and existentials to its first
    disjunction with a leaf fixing [i]. *)
let rec split_path i p =
  match premise_view p with
  | Disjoined _ when premise_fixes ~through_disjunctions:true i p -> Some []
  | Conjoined (a, b) -> (
      match split_path i a with
      | Some path -> Some (Left :: path)
      | None -> Option.map (fun path -> Right :: path) (split_path i b))
  | Existential (x, q) when not (term_equal x i) -> Option.map (fun path -> Inside :: path) (split_path i q)
  | Disjoined _ | Existential _ | Atomic -> None

(** The number of spine steps before the first premise with such a
    disjunction, and the way to it. *)
let rec split_point i tm =
  match spine_view tm with
  | Spine_forall (x, b) when not (term_equal x i) -> Option.map (fun (n, path) -> (n + 1, path)) (split_point i b)
  | Spine_premise (p, b) -> (
      match split_path i p with
      | Some path -> Some (0, path)
      | None -> Option.map (fun (n, path) -> (n + 1, path)) (split_point i b))
  | Spine_forall _ | Spine_end -> None

(** From a premise with one disjunct of the disjunction the way [path] reaches,
    the premise [p] with the disjunction; [fresh] names the witnesses. *)
let rec widen fresh first pth p path =
  match path with
  | [] ->
      let a, b = destruct_disjunction p in
      if first then left_disjunction pth b else right_disjunction a pth
  | Left :: path ->
      let a, b = conjunct_pair pth in
      conj (widen fresh first a (fst (destruct_conjunction p)) path) b
  | Right :: path ->
      let a, b = conjunct_pair pth in
      conj a (widen fresh first b (snd (destruct_conjunction p)) path)
  | Inside :: path ->
      let x, q = destruct_exists (conclusion pth) and x', q' = destruct_exists p in
      let y = fresh x in
      choose y pth (exists p y (widen fresh first (assumption (substitute [ (y, to_variable x) ] q)) (substitute [ (y, to_variable x') ] q') path))

(** From a premise with the disjunction the way [path] reaches, the
    disjunction of the premises with each disjunct. *)
let rec distribute fresh pth path =
  match path with
  | [] -> pth
  | Left :: path ->
      let a, b = conjunct_pair pth in
      let cases = distribute fresh a path in
      let a1, a2 = destruct_disjunction (conclusion cases) in
      disj_cases cases
        (left_disjunction (conj (assumption a1) b) (make_conjunction (a2, conclusion b)))
        (right_disjunction (make_conjunction (a1, conclusion b)) (conj (assumption a2) b))
  | Right :: path ->
      let a, b = conjunct_pair pth in
      let cases = distribute fresh b path in
      let b1, b2 = destruct_disjunction (conclusion cases) in
      disj_cases cases
        (left_disjunction (conj a (assumption b1)) (make_conjunction (conclusion a, b2)))
        (right_disjunction (make_conjunction (conclusion a, b1)) (conj a (assumption b2)))
  | Inside :: path ->
      let x, q = destruct_exists (conclusion pth) in
      let y = fresh x in
      let cases = distribute fresh (assumption (substitute [ (y, to_variable x) ] q)) path in
      let q1, q2 = destruct_disjunction (conclusion cases) in
      let e1 = make_exists (y, q1) and e2 = make_exists (y, q2) in
      choose y pth
        (disj_cases cases (left_disjunction (exists e1 y (assumption q1)) e2) (right_disjunction e1 (exists e2 y (assumption q2))))

(** Split [∀i. B[D₁ ∨ D₂]] into [(∀i. B[D₁]) ∧ (∀i. B[D₂])], where the
    disjunction is in a premise and one of its disjuncts fixes [i]. *)
let forall_disjunction_conversion tm =
  let i, body = destruct_forall tm in
  let depth, path =
    match split_point i body with
    | Some point -> point
    | None -> Refusal.refuse "forall_equation_conversion: no premise fixes the bound variable"
  in
  let avoid = ref (i :: free_variables tm) in
  let fresh x =
    let y = variant !avoid x in
    avoid := y :: !avoid;
    y
  in
  let rec replace_premise path p d =
    match path, premise_view p with
    | [], _ -> d
    | Left :: path, Conjoined (a, b) -> make_conjunction (replace_premise path a d, b)
    | Right :: path, Conjoined (a, b) -> make_conjunction (a, replace_premise path b d)
    | Inside :: path, Existential (x, q) -> make_exists (x, replace_premise path q d)
    | (Left | Right | Inside) :: _, (Conjoined _ | Disjoined _ | Existential _ | Atomic) ->
        invalid_arg "forall_equation_conversion: the way to the disjunction is lost"
  in
  let rec at_premise path p =
    match path, premise_view p with
    | [], _ -> p
    | Left :: path, Conjoined (a, _) | Right :: path, Conjoined (_, a) | Inside :: path, Existential (_, a) -> at_premise path a
    | (Left | Right | Inside) :: _, (Conjoined _ | Disjoined _ | Existential _ | Atomic) ->
        invalid_arg "forall_equation_conversion: the way to the disjunction is lost"
  in
  let rec replace n tm d =
    match spine_view tm with
    | Spine_premise (p, b) when n = 0 -> make_implication (replace_premise path p d, b)
    | Spine_premise (p, b) -> make_implication (p, replace (n - 1) b d)
    | Spine_forall (x, b) -> make_forall (x, replace (n - 1) b d)
    | Spine_end ->
        invalid_arg "forall_equation_conversion: the way to the premise is lost"
  in
  let rec premise_at n tm =
    match spine_view tm with
    | Spine_premise (p, _) when n = 0 -> p
    | Spine_premise (_, b) | Spine_forall (_, b) -> premise_at (n - 1) b
    | Spine_end ->
        invalid_arg "forall_equation_conversion: the way to the premise is lost"
  in
  let d1, d2 = destruct_disjunction (at_premise path (premise_at depth body)) in
  let case1 = make_forall (i, replace depth body d1) and case2 = make_forall (i, replace depth body d2) in
  let forward th =
    let body_th = specialise i th in
    let rec narrow first th target n =
      match spine_view target with
      | Spine_premise (p, _) when n = 0 -> discharge p (modus_ponens th (widen fresh first (assumption p) (fst (destruct_implication (conclusion th))) path))
      | Spine_premise (p, b) -> discharge p (narrow first (modus_ponens th (assumption p)) b (n - 1))
      | Spine_forall (x, b) ->
          let y = fresh x in
          generalise y (narrow first (specialise y th) (substitute [ (y, to_variable x) ] b) (n - 1))
      | Spine_end ->
          invalid_arg "forall_equation_conversion: the way to the premise is lost"
    in
    let one first case = generalise i (narrow first body_th (snd (destruct_forall case)) depth) in
    conj (one true case1) (one false case2)
  in
  let backward th =
    let th1, th2 = conjunct_pair th in
    let rec join th1 th2 target n =
      match spine_view target with
      | Spine_premise (p, _) when n = 0 ->
          let p1 = fst (destruct_implication (conclusion th1)) and p2 = fst (destruct_implication (conclusion th2)) in
          discharge p (disj_cases (distribute fresh (assumption p) path) (modus_ponens th1 (assumption p1)) (modus_ponens th2 (assumption p2)))
      | Spine_premise (p, b) ->
          let a = assumption p in
          discharge p (join (modus_ponens th1 a) (modus_ponens th2 a) b (n - 1))
      | Spine_forall (x, b) ->
          let y = fresh x in
          generalise y (join (specialise y th1) (specialise y th2) (substitute [ (y, to_variable x) ] b) (n - 1))
      | Spine_end ->
          invalid_arg "forall_equation_conversion: the way to the premise is lost"
    in
    generalise i (join (specialise i th1) (specialise i th2) body depth)
  in
  prove_iff tm (make_conjunction (case1, case2)) forward backward

(** Split [∀i. S[C₁ ∧ C₂]] into [(∀i. S[C₁]) ∧ (∀i. S[C₂])], where the
    conjunction is the conclusion of the spine [S]: a split below a binder
    leaves one there. *)
let forall_conjunction_conversion tm =
  let i, body = destruct_forall tm in
  let rec depth tm = match spine_view tm with Spine_forall (_, b) | Spine_premise (_, b) -> 1 + depth b | Spine_end -> 0 in
  let depth = depth body in
  let avoid = ref (i :: free_variables tm) in
  let fresh x =
    let y = variant !avoid x in
    avoid := y :: !avoid;
    y
  in
  let rec replace n tm c =
    if n = 0 then c
    else
      match spine_view tm with
      | Spine_premise (p, b) -> make_implication (p, replace (n - 1) b c)
      | Spine_forall (x, b) -> make_forall (x, replace (n - 1) b c)
      | Spine_end ->
          invalid_arg "forall_equation_conversion: the way to the conclusion is lost"
  in
  let rec conclusion n tm =
    if n = 0 then tm
    else
      match spine_view tm with
      | Spine_premise (_, b) | Spine_forall (_, b) -> conclusion (n - 1) b
      | Spine_end ->
          invalid_arg "forall_equation_conversion: the way to the conclusion is lost"
  in
  let c1, c2 =
    match as_conjunction (conclusion depth body) with
    | Some conjuncts -> conjuncts
    | None ->
        Refusal.refuse "forall_equation_conversion: no premise fixes the bound variable"
  in
  let case1 = make_forall (i, replace depth body c1) and case2 = make_forall (i, replace depth body c2) in
  let forward th =
    let body_th = specialise i th in
    let rec narrow part th target n =
      if n = 0 then part th
      else
        match spine_view target with
        | Spine_premise (p, b) -> discharge p (narrow part (modus_ponens th (assumption p)) b (n - 1))
        | Spine_forall (x, b) ->
            let y = fresh x in
            generalise y (narrow part (specialise y th) (substitute [ (y, to_variable x) ] b) (n - 1))
        | Spine_end ->
            invalid_arg "forall_equation_conversion: the way to the conclusion is lost"
    in
    let one part case = generalise i (narrow part body_th (snd (destruct_forall case)) depth) in
    conj (one left_conjunct case1) (one right_conjunct case2)
  in
  let backward th =
    let th1, th2 = conjunct_pair th in
    let rec join th1 th2 target n =
      if n = 0 then conj th1 th2
      else
        match spine_view target with
        | Spine_premise (p, b) ->
            let a = assumption p in
            discharge p (join (modus_ponens th1 a) (modus_ponens th2 a) b (n - 1))
        | Spine_forall (x, b) ->
            let y = fresh x in
            generalise y (join (specialise y th1) (specialise y th2) (substitute [ (y, to_variable x) ] b) (n - 1))
        | Spine_end ->
            invalid_arg "forall_equation_conversion: the way to the conclusion is lost"
    in
    generalise i (join (specialise i th1) (specialise i th2) body depth)
  in
  prove_iff tm (make_conjunction (case1, case2)) forward backward

let forall_equation_conversion tm =
  match as_forall tm with
  | Some (i, body) ->
      (* Whether a premise on the spine fixes [i], and, with [conjuncts],
         whether one does on the spine of a conjunct of its conclusion. *)
      let rec spine_fixes ~through_disjunctions ~conjuncts tm =
        match spine_view tm with
        | Spine_forall (x, b) -> (not (term_equal x i)) && spine_fixes ~through_disjunctions ~conjuncts b
        | Spine_premise (p, b) ->
            premise_fixes ~through_disjunctions i p || spine_fixes ~through_disjunctions ~conjuncts b
        | Spine_end ->
            match as_conjunction tm with
            | Some (a, b) when conjuncts ->
                spine_fixes ~through_disjunctions ~conjuncts a || spine_fixes ~through_disjunctions ~conjuncts b
            | Some _ | None -> false
      in
      if not (spine_fixes ~through_disjunctions:true ~conjuncts:true body) then
        Refusal.refuse "forall_equation_conversion: no premise fixes the bound variable"
      else if spine_fixes ~through_disjunctions:false ~conjuncts:false body then forall_leaf_conversion tm
      else if spine_fixes ~through_disjunctions:true ~conjuncts:false body then forall_disjunction_conversion tm
      else forall_conjunction_conversion tm
  | None -> Refusal.refuse "forall_equation_conversion: not a universal"

let exists_disjunction_conversion tm =
  let x, body = match as_exists tm with
    | Some parts -> parts
    | None -> Refusal.refuse "exists_disjunction_conversion: not an existential" in
  let path = match split_path x body with
    | Some path -> Inside :: path
    | None -> Refusal.refuse "exists_disjunction_conversion: no disjunct fixes the bound variable" in
  let avoid = ref (free_variables tm) in
  let fresh x =
    let y = variant !avoid x in
    avoid := y :: !avoid;
    y
  in
  let forward = distribute fresh (assumption tm) path in
  let cases = conclusion forward in
  let e1, e2 = destruct_disjunction cases in
  let backward =
    disj_cases (assumption cases)
      (widen fresh true (assumption e1) tm path)
      (widen fresh false (assumption e2) tm path)
  in
  implication_antisymmetry_rule (discharge tm forward) (discharge cases backward)

(** {3 The one-point rule through nested existentials}

    Dual to {!forall_leaf_conversion}: where a leaf of the body of [∃i. B], under
    its conjunctions and existentials, fixes [i], every existential of [B]
    moves outermost, renamed apart, and [i] is eliminated from the
    conjunction of the other leaves:
    [(∃v. ∃x. P x ∧ v = f x) = (∃x. P x)].  The value may mention the inner
    binders, which is why they move out rather than [i] moving in. *)
let exists_leaf_conversion tm =
  let i, body = match as_exists tm with
    | Some parts -> parts
    | None -> Refusal.refuse "exists_leaf_conversion: not an existential" in
  let avoid = ref (i :: free_variables tm) and binders = ref [] and leaves = ref [] in
  let fresh x =
    let y = variant !avoid x in
    avoid := y :: !avoid;
    binders := y :: !binders;
    y
  in
  let rec premise p =
    match premise_view p with
    | Conjoined (a, b) ->
        let left = premise a in
        Both (left, premise b)
    | Existential (x, q) ->
        let y = fresh x in
        Witnessed (premise (substitute [ (y, to_variable x) ] q))
    | Disjoined _ | Atomic ->
        leaves := p :: !leaves;
        Leaf
  in
  let shape = premise body in
  let binders = List.rev !binders and leaves = List.rev !leaves in
  let selected =
    match List.find_index (fixes i) leaves with
    | Some k -> k
    | None -> Refusal.refuse "exists_leaf_conversion: no leaf fixes the bound variable"
  in
  let l, r = destruct_equation (List.nth leaves selected) in
  let value, flip = if term_equal l i && not (is_free_in i r) then (r, false) else (l, true) in
  let instance = substitute [ (value, to_variable i) ] in
  let others = List.filteri (fun k _ -> k <> selected) leaves |> List.map instance in
  let result = make_iterated_exists (binders, make_conjunctions others) in
  let forward th =
    let finish found =
      let eq = List.assoc selected found in
      let eq = if flip then sym eq else eq in
      let proofs =
        List.filter_map
          (fun (k, leaf) -> if k = selected then None else Some (equality_modus_ponens (transport eq (conclusion leaf)) leaf))
          found
      in
      exists_chain result binders (list_conj proofs)
    in
    let rec open_ pth shape binders n k =
      match shape, binders with
      | Both (left, right), _ ->
          let a, b = conjunct_pair pth in
          open_ a left binders n (fun binders n found_a ->
              open_ b right binders n (fun binders n found_b -> k binders n (found_a @ found_b)))
      | Witnessed shape, y :: binders ->
          let x, q = destruct_exists (conclusion pth) in
          choose y pth (open_ (assumption (substitute [ (y, to_variable x) ] q)) shape binders n k)
      | Leaf, _ -> k binders (n + 1) [ (n, pth) ]
      | Witnessed _, [] -> invalid_arg "exists_leaf_conversion: too few binders"
    in
    choose i th (open_ (assumption body) shape binders 0 (fun _ _ found -> finish found))
  in
  let backward th =
    let rec build p shape binders n proofs =
      match shape, binders with
      | Both (left, right), _ ->
          let a, b = destruct_conjunction p in
          let tha, binders, n, proofs = build a left binders n proofs in
          let thb, binders, n, proofs = build b right binders n proofs in
          (conj tha thb, binders, n, proofs)
      | Witnessed shape, y :: binders ->
          let x, q = destruct_exists p in
          let thq, binders, n, proofs = build (substitute [ (y, to_variable x) ] q) shape binders n proofs in
          (exists p y thq, binders, n, proofs)
      | Leaf, _ when n = selected -> (reflexive value, binders, n + 1, proofs)
      | Leaf, _ -> (match proofs with
          | proof :: proofs -> (proof, binders, n + 1, proofs)
          | [] -> invalid_arg "exists_leaf_conversion: a leaf has no evidence")
      | Witnessed _, [] -> invalid_arg "exists_leaf_conversion: too few binders"
    in
    let rec chain th = function
      | [] -> (fun k -> k th)
      | y :: rest -> fun k ->
          let _, q = destruct_exists (conclusion th) in
          choose y th (chain (assumption q) rest k) in
    chain th binders (fun conjunction ->
        let proofs = conj_parts (List.length others) conjunction in
        let proof, _, _, _ = build (instance body) shape binders 0 proofs in
        exists tm value proof)
  in
  prove_iff tm result forward backward

(** {3 Vacuous quantifiers}

    The cases of Isabelle's [ex_simps] and [all_simps] where the bound
    variable occurs nowhere. *)

(** [(∃x. P) = P] and [(∀x. P) = P] for [x] not free in [P], given an
    element [w] of the type of [x]: types may be empty, so each needs one. *)
let exists_vacuous_conversion w tm =
  let x, p = match as_exists tm with
    | Some (x, p) when not (is_free_in x p) -> (x, p)
    | Some _ | None -> Refusal.refuse "exists_vacuous_conversion: not a vacuous existential" in
  prove_iff tm p (fun th -> choose x th (assumption p)) (fun th -> exists tm w th)

let forall_vacuous_conversion w tm =
  let x, p = match as_forall tm with
    | Some (x, p) when not (is_free_in x p) -> (x, p)
    | Some _ | None -> Refusal.refuse "forall_vacuous_conversion: not a vacuous universal" in
  prove_iff tm p (fun th -> specialise w th) (fun th -> generalise x th)
