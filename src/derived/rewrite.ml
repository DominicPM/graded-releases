(** Rewriting with equations; see the interface.  Nothing here is
    trusted. *)

[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic
open Matching
open Dictionary_matching
open Quantifier_conversion

let hypothesis_types th = List.concat_map term_type_variables (hypotheses th)

let types_apart_from ?(shared = []) terms =
  let used = List.concat_map term_type_variables terms in
  fun th ->
    let fixed = shared @ hypothesis_types th @ List.concat_map (fun v -> type_variables (type_of v)) (context th @ free_variables (conclusion th)) in
    let own = term_type_variables (conclusion th) in
    let taken = ref (used @ own) in
    let rec fresh name =
      let ty = make_type_variable name in
      if List.exists (type_equal ty) !taken then fresh (name ^ "'") else (taken := ty :: !taken; ty) in
    let renaming = List.filter_map (fun tv ->
        if List.exists (type_equal tv) fixed || not (List.exists (type_equal tv) used) then None
        else Some (fresh (destruct_type_variable tv), to_type_variable tv)) own in
    if List.is_empty renaming then th else instantiate_type_variables renaming th

let part_match partfn th tm =
  let sth = specialise_all th in
  instantiate_substitution (term_match ~fixed:(hypothesis_types th) (free_variables_of_list (hypotheses th)) (partfn (conclusion sth)) tm) sth

(** {2 Rewriting} *)

(* [th] at the instantiation [matched] of its left side to [tm], bridged
   to [tm] up to eta. *)
let rewrite_at sth tm matched =
  let th = instantiate_substitution matched sth in
  let l' = left_side (conclusion th) in
  if alpha_equal l' tm then th else transitivity (transitivity (eta_conversion tm) (sym (eta_conversion l'))) th

let top_rewrite_conversion th =
  let sth = specialise_all th in
  let l, _ = destruct_equation (conclusion sth) in
  let lconsts = free_variables_of_list (hypotheses sth) in
  fun tm -> rewrite_at sth tm (term_match lconsts l tm)

let top_rewrite th =
  let sth = specialise_all th in
  let l, _ = destruct_equation (conclusion sth) in
  let lconsts = free_variables_of_list (hypotheses sth) in
  fun tm -> Option.map (rewrite_at sth tm) (term_match_opt lconsts l tm)

let rec make_rewrites th =
  let th = specialise_all th in
  let c = conclusion th in
  if is_equation c then [ th ]
  else if is_conjunction c then make_rewrites (left_conjunct th) @ make_rewrites (right_conjunct th)
  else if is_negation c then [ to_equals_falsity th ] else [ to_equals_truth th ]

let basic_rewrites =
  let t = make_variable ("t", prop_type) and xa = make_variable ("x", alpha_type) in
  let not_f = not_intro (discharge falsity_term (assumption falsity_term)) in
  [ generalise xa (to_equals_truth (reflexive xa));
    generalise t (prove_iff (make_conjunction (truth_term, t)) t right_conjunct (fun th -> conj truth th));
    generalise t (prove_iff (make_conjunction (t, truth_term)) t left_conjunct (fun th -> conj th truth));
    generalise t (prove_iff (make_conjunction (falsity_term, t)) falsity_term left_conjunct (fun th -> contradiction (make_conjunction (falsity_term, t)) th));
    generalise t (prove_iff (make_conjunction (t, falsity_term)) falsity_term right_conjunct (fun th -> contradiction (make_conjunction (t, falsity_term)) th));
    generalise t (prove_iff (make_conjunction (t, t)) t left_conjunct (fun th -> conj th th));
    generalise t (prove_iff (make_implication (truth_term, t)) t (fun th -> modus_ponens th truth) (fun th -> discharge truth_term th));
    generalise t (prove_iff (make_implication (t, truth_term)) truth_term (fun _ -> truth) (fun _ -> discharge t truth));
    generalise t (prove_iff (make_implication (falsity_term, t)) truth_term (fun _ -> truth) (fun _ -> discharge falsity_term (contradiction t (assumption falsity_term))));
    generalise t (prove_iff (make_implication (t, falsity_term)) (make_negation t) not_intro not_elim);
    generalise t (prove_iff (make_disjunction (truth_term, t)) truth_term (fun _ -> truth) (fun th -> left_disjunction th t));
    generalise t (prove_iff (make_disjunction (t, truth_term)) truth_term (fun _ -> truth) (fun th -> right_disjunction t th));
    generalise t
      (prove_iff (make_disjunction (falsity_term, t)) t
         (fun th -> disj_cases th (contradiction t (assumption falsity_term)) (assumption t))
         (fun th -> right_disjunction falsity_term th));
    generalise t
      (prove_iff (make_disjunction (t, falsity_term)) t
         (fun th -> disj_cases th (assumption t) (contradiction t (assumption falsity_term)))
         (fun th -> left_disjunction th falsity_term));
    generalise t (prove_iff (make_disjunction (t, t)) t (fun th -> disj_cases th (assumption t) (assumption t)) (fun th -> left_disjunction th t));
    prove_iff (make_negation truth_term) falsity_term (fun th -> modus_ponens (not_elim th) truth) (fun th -> contradiction (make_negation truth_term) th);
    prove_iff (make_negation falsity_term) truth_term (fun _ -> truth) (fun _ -> not_f);
    generalise t (prove_iff (make_equation (t, truth_term)) t from_equals_truth to_equals_truth);
    generalise t (prove_iff (make_equation (truth_term, t)) t (fun th -> from_equals_truth (sym th)) (fun th -> sym (to_equals_truth th)));
    generalise t (prove_iff (make_equation (t, falsity_term)) (make_negation t) from_equals_falsity to_equals_falsity);
    generalise t (prove_iff (make_equation (falsity_term, t)) (make_negation t) (fun th -> from_equals_falsity (sym th)) (fun th -> sym (to_equals_falsity th)));
    prove_iff (make_exists (xa, falsity_term)) falsity_term (fun th -> choose xa th (assumption falsity_term)) (fun th -> contradiction (make_exists (xa, falsity_term)) th);
    prove_iff (make_forall (xa, truth_term)) truth_term (fun _ -> truth) (fun _ -> generalise xa truth) ]

(** The rules of a rewrite set, indexed by the head of their left side.
    Matching is structural, so a rule whose left side is a constant applied
    to [n] arguments can only apply to that constant applied to exactly [n];
    a rule headed by a variable or an abstraction is tried everywhere.  The
    candidates for a term keep the order of the original list, so the first
    rule that applies is the one a linear search would have found. *)
let rewrite_net ths =
  let rules = List.concat_map make_rewrites ths |> List.mapi (fun index th ->
      let key = match strip_applications (left_side (conclusion th)) with
        | Constant (symbol, _), arguments -> Some (symbol.stamp, List.length arguments)
        | (Variable _ | Application _ | Abstraction _), _ -> None in
      index, key, top_rewrite_conversion th) in
  let generic = List.filter_map (fun (index, key, conv) -> if key = None then Some (index, conv) else None) rules in
  let table = Hashtbl.create 16 in
  List.iter (fun (index, key, conv) -> Option.iter (fun key ->
      let previous = Option.value ~default:[] (Hashtbl.find_opt table key) in
      Hashtbl.replace table key ((index, conv) :: previous)) key) rules;
  let merged = Hashtbl.create (Hashtbl.length table) in
  Hashtbl.iter (fun key specific ->
      let candidates = List.merge (fun (a, _) (b, _) -> compare a b) (List.rev specific) generic in
      Hashtbl.replace merged key (first_conversion (List.map snd candidates))) table;
  let generic = first_conversion (List.map snd generic) in
  fun tm ->
    match strip_applications tm with
    | Constant (symbol, _), arguments ->
        (match Hashtbl.find_opt merged (symbol.stamp, List.length arguments) with
         | Some conv -> conv tm
         | None -> generic tm)
    | (Variable _ | Application _ | Abstraction _), _ -> generic tm

(** Derived once: the basic rewrites are the same for every call. *)
let basic_net = rewrite_net basic_rewrites

let pure_rewrite_conversion ?control ths = top_depth_conversion ?control (rewrite_net ths)

let rewriting ?control nets =
  top_depth_conversion ?control (first_conversion ([ beta_conversion; exists_equation_conversion; basic_net ] @ nets))

let rewrite_conversion ?control ths = rewriting ?control [ rewrite_net ths ]

(* The rules of [first] come before those of [ths], as in the list [first @
   ths]: a net tries its candidates in order, and the candidates of [first]
   all precede those of [ths] in that list. *)
let rewrite_conversion_from ?control ths =
  let net = rewrite_net ths in
  fun first -> rewriting ?control (if List.is_empty first then [ net ] else [ rewrite_net first; net ])

let pure_rewrite_rule ths = conversion_rule (pure_rewrite_conversion ths)

(* [th] continued by the superclass equations of the instances its right
   side reaches, with [recorded], to a fixed point: rewriting a coercion of
   one instance may reach another, whose own equations are then wanted. Each
   round adds only equations of coercions still applied to an instance after
   the last, which no equation used so far rewrites. *)
let with_instance_equations dictionaries recorded th =
  let rec go used th =
    let tm = right_side (conclusion th) in
    match instance_equations dictionaries tm with
    | [] -> th
    | added ->
        let used = used @ added in
        let rewritten = pure_rewrite_conversion (recorded @ used) tm in
        if alpha_equal (right_side (conclusion rewritten)) tm then th else go used (transitivity th rewritten) in
  go [] th

let normalise_dictionaries_conversion dictionaries tm =
  let canonical = canonical_dictionaries_conversion dictionaries tm in
  let recorded = dictionary_equations dictionaries in
  let rewritten =
    if List.is_empty recorded then canonical
    else transitivity canonical (pure_rewrite_conversion recorded (right_side (conclusion canonical))) in
  let rewritten = with_instance_equations dictionaries recorded rewritten in
  if rewritten == canonical then canonical
  else
    (* An instance equation projects its context dictionaries along new
       superclass routes. Those routes need the same canonical form as the
       goal's operations, including when an operation has several contexts. *)
    transitivity rewritten (canonical_dictionaries_conversion dictionaries (right_side (conclusion rewritten)))

let ground_dictionaries_conversion dictionaries tm =
  let canonical = canonical_dictionaries_conversion dictionaries tm in
  let tm' = right_side (conclusion canonical) in
  (* Only a coercion applied to an instance has an instance's equation to
     meet, whether or not the instance's context is closed, so a term
     without one is left as it is, cheaply. A shared subterm is searched
     once, each node searched charging a step. *)
  let searched = Term_nodes.create 32 in
  let rec ground tm =
    not (Term_nodes.mem searched tm)
    && (Work_budget.step ();
        Term_nodes.add searched tm ();
        match tm with
        | Application (f, x, _) when is_coercion dictionaries f && not (is_variable (fst (chain dictionaries x))) -> true
        | Application (f, x, _) -> ground f || ground x
        | Abstraction (_, b, _) -> ground b
        | Variable _ | Constant _ -> false) in
  if not (ground tm') then with_instance_equations dictionaries [] canonical
  else
    let coercing = List.filter (fun th ->
        match strip_applications (fst (equation_sides th)) with f, [ _ ] -> is_coercion dictionaries f | _ -> false)
        (dictionary_equations dictionaries) in
    let grounded = if List.is_empty coercing then canonical else transitivity canonical (pure_rewrite_conversion coercing tm') in
    with_instance_equations dictionaries coercing grounded

let dictionaries_equal ?normalise dictionaries a b =
  if alpha_equal a b then Some (reflexive a)
  else if eta_equal a b then Some (transitivity (eta_conversion a) (sym (eta_conversion b)))
  else
    let normalise = match normalise with Some normalise -> normalise | None -> normalise_dictionaries_conversion dictionaries in
    let to_a = normalise a and to_b = normalise b in
    let a' = right_side (conclusion to_a) and b' = right_side (conclusion to_b) in
    if alpha_equal a' b' then Some (transitivity to_a (sym to_b))
    else if eta_equal a' b' then Some (transitivity (transitivity to_a (transitivity (eta_conversion a') (sym (eta_conversion b')))) (sym to_b))
    else None

let dictionaries_bridge dictionaries target th =
  if alpha_equal (conclusion th) target then th
  else match dictionaries_equal dictionaries (conclusion th) target with
    | Some eq -> equality_modus_ponens eq th
    | None -> Refusal.refuse "the theorem does not conclude its target up to eta and the dictionaries"

(* [(a₁ = b₁) ⇒ … ⇒ p] as [p], where each [aᵢ] and [bᵢ] are dictionaries
   that normalise to one: the coherence premises of a sort with several
   classes, once its dictionaries are known. [None] where none is
   discharged. *)
let without_coherence dictionaries th =
  let rec discharge changed th =
    let equation = match as_implication (conclusion th) with
      | None -> None
      | Some (premise, _) ->
          match as_equation premise with
          | Some (left, right) when is_dictionary dictionaries left -> dictionaries_equal dictionaries left right
          | Some _ | None -> None in
    match equation with
    | Some equation -> discharge true (modus_ponens th equation)
    | None -> if changed then Some th else None in
  discharge false th

let match_mp_closed ?control ?(flexible = []) ?(scope = []) ~dictionaries ith th =
  let avoid = context th @ free_variables_of_list (hypotheses th) @ free_variables (conclusion th) in
  (* The theorem's own type variables are told apart from those of the
     fact's statement: the match instantiates the theorem's alone, at types
     of the fact's, and one sharing its name with a type of the fact would
     otherwise be taken for it, so that a type variable the theorem
     instantiates by the fact's could capture another of its own. Context
     and hypothesis types matter too: modus ponens imports those dependencies,
     where they could capture an unrelated result type still left open.
     The theorem's own contextual and hypothetical types remain rigid. *)
  let ith = types_apart_from (conclusion th :: hypotheses th @ context th) ith in
  let vs, sth = specialise_all_variables avoid ith in
  let ant, _ = destruct_implication (conclusion sth) in
  (* The fact's own type variables are told apart from those the theorem
     holds rigid in turn: a fact as generic as [closed_protocol join units
     no_effects], whose value type stands only in a constant's type, shares
     no type with the theorem, and a name it happens to share with one the
     theorem's context fixes would otherwise make the match instantiate the
     theorem's type at that fixed one. A type the antecedent itself holds
     is the fact's too, as a fact proved within a proof holds the type that
     proof fixes although its own context does not show it: the fact meets
     the antecedent only at that type, and renamed apart, it would carry
     the theorem, context and all, to a type no enclosing proof has. *)
  let th = types_apart_from ~shared:(term_type_variables ant) (conclusion ith :: hypotheses ith @ context ith) th in
  let lconsts = free_variables_of_list (hypotheses ith) in
  (* An antecedent that applies a variable to bound variables, as
     [(λn. s n) ⟶ l] does, meets a fact whose function is any abstraction,
     [λn. t (Suc n)] among them, only by higher-order matching, as rule
     application does; the redexes that instantiation leaves are reduced.
     First-order matching solves such an application too, where it is not
     a pattern as a whole, and the redexes it leaves are reduced likewise;
     where the fact has redexes of its own, the antecedent's are the fact's
     and are kept, as before. So are those it leaves in the consequent of a
     theorem with none of its own: [P f ⇒ I (λx. f x) = c] met by
     [P (λt. g t)] gives [I (λx. g x) = c], which a rewrite meets as the
     goal states it. *)
  let meet th =
    match term_match ~dictionaries lconsts ant (conclusion th) with
    | substitution ->
        let instance = instantiate_substitution substitution sth in
        let instantiated = fst (destruct_implication (conclusion instance)) in
        substitution,
        let normal t = alpha_equal (beta_norm t) t in
        let created = not (normal instantiated) || (normal (conclusion sth) && not (normal (conclusion instance))) in
        if normal (conclusion th) && created then beta_rule instance else instance
    | exception (Refusal.Refused _ as failure) ->
        if not (is_higher_pattern lconsts ant) then raise failure;
        let substitution = try higher_match ~dictionaries lconsts ant (conclusion th) with Refusal.Refused _ -> raise failure in
        substitution, beta_rule (instantiate_substitution substitution sth) in
  (* A fact quantifying a dictionary of its own meets an antecedent whose
     dictionary is projected from a stronger one only once its dictionary
     is that projection, and its type the antecedent's: matching instantiates
     the antecedent alone, so the fact's [flexible] variables are settled
     from the antecedent's dictionaries first, as a generic fact applied to
     a goal has its dictionary settled from the goal's.  Where the
     antecedent is as generic as the fact, over a class that shares only an
     ancestor with the fact's, as a law of linearly ordered fields meets a
     law of Archimedean rings, no dictionary of the antecedent reaches the
     fact's class: the dictionaries of the enclosing proof, [scope], which
     reach both, settle it then, and the antecedent's dictionary is matched
     at the projection of the same one, the two routes to their shared
     ancestor agreeing by the coherence laws.  A fact over a sort of
     several classes equates the routes from their dictionaries to a shared
     ancestor in premises of its own; settled at projections of one
     dictionary, the routes agree, and the fact meets the antecedent
     without them. *)
  let ((tmi, tyi), instance), th, settled_types =
    try meet th, th, [] with
    | Refusal.Refused _ as failure ->
        let fixed = hypothesis_types th
                    @ List.concat_map (fun v -> if term_member v flexible then [] else type_variables (type_of v)) (context th) in
        let rec first choices = match choices () with
          | Seq.Nil -> raise failure
          | Seq.Cons (settlement, rest) ->
              (try
                let settled = instantiate_substitution settlement th in
                try meet settled, settled, snd settlement
                with Refusal.Refused _ as mismatch ->
                  match without_coherence dictionaries settled with
                  | Some cohered -> meet cohered, cohered, snd settlement
                  | None ->
                      (* Settled at an instance over the antecedent's
                         dictionary, the fact reaches its operations
                         through that instance's superclass projections,
                         which its own equations take to the antecedent's
                         routes, as a rule's settled instance is reduced. *)
                      let grounded = conversion_rule (ground_dictionaries_conversion dictionaries) settled in
                      if alpha_equal (conclusion grounded) (conclusion settled) then raise mismatch
                      else meet grounded, grounded, snd settlement
               with Refusal.Refused _ -> first rest) in
        let settle roots = first (settlements ?control ~aligned:(ant, conclusion th) dictionaries ~fixed ~flexible roots) in
        try settle (roots ?control dictionaries ant) with
        | Refusal.Refused _ when scope <> [] ->
            settle (roots ?control ~scope dictionaries ant) in
  (* A match through the dictionaries leaves an antecedent that is the fact
     only once both have their dictionaries normalised.  The instance has its
     dictionaries written as the elaborator writes them, and the fact is
     carried back to its antecedent, as rule application carries a fact to
     a premise: normalising the instance itself would reduce the operations
     of every instance in it, a numeral [1] at [ℕ] to [Suc Zero] among them,
     and leave a conclusion that no longer says what the elaborator does. *)
  let instance, th =
    let ant = fst (destruct_implication (conclusion instance)) in
    if alpha_equal ant (conclusion th) then instance, th
    else if eta_equal ant (conclusion th) then instance, eta_bridge ant th
    else
      let instance = conversion_rule (ground_dictionaries_conversion dictionaries) instance in
      let ant = fst (destruct_implication (conclusion instance)) in
      instance, dictionaries_bridge dictionaries ant th in
  let result = modus_ponens instance th in
  (* A variable the match takes to itself, as a dictionary the fact was
     settled at is, is as undetermined as one it leaves alone. *)
  let determined v = List.exists (fun (t, x) -> let x = var_term x in term_equal x v && not (term_equal t (instantiate tyi x))) tmi in
  generalise_list (List.filter (fun v -> not (determined v)) (List.map (instantiate tyi) vs)) result, settled_types

(* A fact that does not match the antecedent as it stands, such as a
   class-generic law quantifying its dictionary over a type variable of its
   own, meets it with its outer universals as variables, as a fact chained
   into a rule does; those the match leaves in the result are quantified
   again, beside the theorem's own.  An antecedent that is itself
   universal, [∀x. P x], meets a class law [∀d. ∀x. P x] with only the
   dictionaries it quantifies first as variables. *)
let match_mp ?control ?(dictionaries = no_dictionaries) ?scope ith th =
  try fst (match_mp_closed ?control ~dictionaries ith th) with
  | Refusal.Refused _ as failure when is_forall (conclusion th) ->
      let outer, _ = specialise_all_variables (free_variables (conclusion ith) @ Option.value ~default:[] scope) th in
      let opened variables = match_mp_closed ?control ~flexible:variables ?scope ~dictionaries ith
          (List.fold_left (fun th v -> specialise v th) th variables) in
      let rec leading = function
        | v :: rest when is_dictionary dictionaries v -> v :: leading rest
        | _ :: _ | [] -> [] in
      let variables, (result, settled) =
        try outer, opened outer with Refusal.Refused _ ->
          match leading outer with
          | [] -> raise failure
          | prefix when List.compare_lengths prefix outer = 0 -> raise failure
          | prefix -> try prefix, opened prefix with Refusal.Refused _ -> raise failure in
      (* Those the settlement gave a type of the antecedent's are at that
         type in the result. *)
      let variables = List.map (instantiate settled) variables in
      let kept = free_variables_of_list (hypotheses result) in
      (* A dictionary of the fact's is quantified again even where the
         result no longer mentions it, as when the fact's statement
         quantifies it without using it: left in the context it would hold
         its class's type fixed, which the facts after it or the goal may
         yet have to settle, as in [discharge_premise].  Only a dictionary
         whose type still has a type variable to settle, one the result's
         hypotheses do not fix, is quantified so: a closed one, such as
         [preorder ℕ] once the match has chosen [ℕ], holds nothing fixed,
         and quantified it would be a universal the conclusion never uses,
         which no rewrite or rule could instantiate.  Nor is one the
         settlement replaced, as [abs_metric]'s ordered-ring dictionary by
         the projection of a metric space's field dictionary: it is gone
         from the result's context and holds nothing fixed. *)
      let fixed = hypothesis_types result and remaining = context result in
      let unsettled v = List.exists (fun a -> not (List.exists (type_equal a) fixed)) (type_variables (type_of v)) in
      let left v = List.exists (term_equal v) (free_variables (conclusion result))
                   || (is_dictionary dictionaries v && unsettled v && List.exists (term_equal v) remaining) in
      generalise_list (List.filter (fun v -> left v && not (List.exists (term_equal v) kept)) variables) result

let rewrite_rule ths = conversion_rule (rewrite_conversion ths)
