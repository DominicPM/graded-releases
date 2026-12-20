(** First-order and higher-order matching modulo alpha and eta, with type
    matching; see the interface.  Nothing here is trusted. *)

[@@@warning "+4"]

open Kernel
open Syntax
open Conversion

(** Whether a term is a key of an association list, by the kernel's equality. *)
let bound_in v l = Option.is_some (assoc_term v l)

(** Whether the terms of a list are distinct. *)
let distinct l = List.length (List.sort_uniq term_compare l) = List.length l

(** {1 Eta}

    Matching solves a pattern variable applied to bound variables with the
    function it names, [g h] rather than [λj. g h j], so a term and an
    instance can differ by eta alone.  They are compared, and bridged, in
    eta-short form. *)

let eta_redex v body =
  match body with Application (f, x, _) when term_equal x v && not (is_free_in v f) -> Some f | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(** Whether [tm] is one of the logic's quantifiers applied to the
    abstraction it binds. *)
let quantifier tm = is_forall tm || is_exists tm || is_unique_exists tm

(** A memoized postorder traversal.  Each plan either yields a result or
    requests its children's results; both the descent and assembly use an
    explicit stack.  A traversal retains completed results between calls. *)
type 'a plan = Ready of 'a | Children of term list * ('a list -> 'a)
type 'a traversal_task = Visit of term | Assemble of term * int * ('a list -> 'a)

let traversal plan =
  let memo = Term_nodes.create 16 in
  fun root ->
    let rec take n acc = function
      | rest when n = 0 -> acc, rest
      | x :: rest -> take (n - 1) (x :: acc) rest
      | [] -> Internal_error.violated "eta traversal: missing child result" in
    let rec run tasks values = match tasks with
      | [] -> (match values with [value] -> value | _ -> Internal_error.violated "eta traversal: invalid result")
      | Visit tm :: rest ->
          Work_budget.step ();
          (match Term_nodes.find_opt memo tm with
           | Some value -> run rest (value :: values)
           | None ->
               match plan tm with
               | Ready value -> Term_nodes.add memo tm value; run rest (value :: values)
               | Children (children, assemble) ->
                   let pending = List.rev_map (fun child -> Visit child) children in
                   run (List.rev_append pending (Assemble (tm, List.length children, assemble) :: rest)) values)
      | Assemble (tm, count, assemble) :: rest ->
          let children, values = take count [] values in
          let value = assemble children in
          Term_nodes.add memo tm value;
          run rest (value :: values) in
    run [Visit root] []

(* With [keep_binders], the abstraction a quantifier binds is kept, its
   body alone normalised. *)
let normaliser ~keep_binders =
  traversal (fun tm ->
      match tm with
      | Application (f, Abstraction (v, b, _), _) when keep_binders && quantifier tm ->
          Children ([b], (function
              | [b'] -> if b' == b then tm else make_application (f, make_abstraction (var_term v, b'))
              | _ -> Internal_error.violated "eta normalizer: invalid binder"))
      | Application (f, x, _) ->
          Children ([f; x], (function
              | [f'; x'] -> if f' == f && x' == x then tm else make_application (f', x')
              | _ -> Internal_error.violated "eta normalizer: invalid application"))
      | Abstraction (v, b, _) ->
          Children ([b], (function
              | [b'] -> (match eta_redex (var_term v) b' with Some f -> f | None -> if b' == b then tm else make_abstraction (var_term v, b'))
              | _ -> Internal_error.violated "eta normalizer: invalid abstraction"))
      | Variable _ | Constant _ -> Ready tm)

let eta_norm tm = normaliser ~keep_binders:false tm

let eta_equal a b =
  alpha_equal a b
  || let normalise = normaliser ~keep_binders:false in alpha_equal (normalise a) (normalise b)

let normalise_conversion ~keep_binders tm =
  let normalise = normaliser ~keep_binders in
  traversal (fun tm ->
      if normalise tm == tm then Ready (reflexive tm)
      else
        match tm with
        | Application (f, Abstraction (v, b, _), _) when keep_binders && quantifier tm ->
            Children ([b], (function
                | [th] -> apply_to_term f (abstraction_congruence (var_term v) th)
                | _ -> Internal_error.violated "eta conversion: invalid binder"))
        | Application (f, x, _) ->
            Children ([f; x], (function
                | [ft; xt] -> application_congruence ft xt
                | _ -> Internal_error.violated "eta conversion: invalid application"))
        | Abstraction (v, b, _) ->
            Children ([b], (function
                | [body] ->
                    let th = abstraction_congruence (var_term v) body in
                    (match eta_redex (var_term v) (snd (destruct_abstraction (right_side (conclusion th)))) with
                     | Some f -> transitivity th (Schemas.eta f)
                     | None -> th)
                | _ -> Internal_error.violated "eta conversion: invalid abstraction"))
        | Variable _ | Constant _ -> Ready (reflexive tm)) tm

let eta_conversion = normalise_conversion ~keep_binders:false

let binder_eta_conversion = normalise_conversion ~keep_binders:true

let eta_bridge target th =
  if alpha_equal (conclusion th) target then th
  else equality_modus_ponens (transitivity (eta_conversion (conclusion th)) (sym (eta_conversion target))) th

exception Match_miss of string

let miss message = raise (Match_miss message)

let match_type a b theta =
  try type_match a b theta with Refusal.Refused message -> miss message

(** The type instantiation a match starts from. A local constant keeps its
    type, and so do the type variables in [fixed]: instantiating either
    would change the hypotheses of the theorem being matched. Each is bound
    to itself, so that type matching refuses to bind it to anything else,
    and these identity bindings are dropped from the answer. *)
let seed_types lconsts fixed =
  List.map (fun v -> (v, to_type_variable v)) (fixed @ List.concat_map (fun v -> type_variables (type_of v)) lconsts)

let finish_types tyi = List.filter (fun (ty, v) -> not (type_equal ty (v : type_variable :> simple_type))) tyi

(** Matching up to eta: an abstraction meets a term that is not one by
    applying that term to a fresh variable bound beside the abstraction's,
    as [λx. b] against [f] matches [b] against [f x'], and symmetrically.
    Both sides lose a binder, so the descent terminates; the instance then
    differs from the target by eta alone, which {!eta_bridge} closes. *)
let eta_expanded go lconsts env pat tm (tmi, tyi) =
  let domain t = Option.map fst (as_function_type (type_of t)) in
  match (pat, tm) with
  | Abstraction (v, bod, _), (Variable _ | Constant _ | Application _) -> (
      match domain tm with
      | None -> miss "matching: the pattern and the target differ"
      | Some dom ->
          let v' = variant (free_variables tm @ List.map snd env) (make_variable (v.var_name, dom)) in
          let tyi = match_type v.var_ty dom tyi in
          go ((var_term v, v') :: env) bod (make_application (tm, v')) (tmi, tyi))
  | (Variable _ | Constant _ | Application _), Abstraction (v', bod', _) -> (
      match domain pat with
      | None -> miss "matching: the pattern and the target differ"
      | Some dom ->
          let v = variant (free_variables pat @ (lconsts @ List.map fst env)) (make_variable (v'.var_name, dom)) in
          let tyi = match_type dom v'.var_ty tyi in
          go ((v, var_term v') :: env) (make_application (pat, v)) bod' (tmi, tyi))
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> miss "matching: the pattern and the target differ"

type beta_task =
  | Beta_visit of term
  | Beta_application of term * term * term
  | Beta_abstraction of term * term * term
  | Beta_record of term

(** The beta-normal form of a term.  A subterm with no redex is returned
    as it is, physically. *)
let beta_norm tm =
  let memo = Term_nodes.create 16 in
  let rec run tasks values = match tasks with
    | [] -> (match values with [result] -> result | _ -> Internal_error.violated "beta normalization: invalid result")
    | Beta_visit term :: rest ->
        Work_budget.step ();
        (match Term_nodes.find_opt memo term with
         | Some value -> run rest (value :: values)
         | None ->
             match term with
             | Application (f, x, _) -> run (Beta_visit f :: Beta_visit x :: Beta_application (term, f, x) :: rest) values
             | Abstraction (v, b, _) -> run (Beta_visit b :: Beta_abstraction (term, var_term v, b) :: rest) values
             | Variable _ | Constant _ -> run rest (term :: values))
    | Beta_application (term, f, x) :: rest ->
        (match values with
         | x' :: f' :: values ->
             (match f' with
              | Abstraction (v, b, _) ->
                  let reduced = substitute [ (x', v) ] b in
                  run (Beta_visit reduced :: Beta_record term :: rest) values
              | Variable _ | Constant _ | Application _ ->
                  let result = if f' == f && x' == x then term else make_application (f', x') in
                  Term_nodes.add memo term result;
                  run rest (result :: values))
         | _ -> Internal_error.violated "beta normalization: missing application results")
    | Beta_abstraction (term, v, b) :: rest ->
        (match values with
         | b' :: values ->
             let result = if b' == b then term else make_abstraction (v, b') in
             Term_nodes.add memo term result;
             run rest (result :: values)
         | [] -> Internal_error.violated "beta normalization: missing abstraction result")
    | Beta_record term :: rest ->
        (match values with
         | value :: _ -> Term_nodes.add memo term value; run rest values
         | [] -> Internal_error.violated "beta normalization: missing contraction result") in
  run [Beta_visit tm] []

(** A pattern variable applied to arguments, once the match has already
    made it an abstraction and the arguments say nothing more that the
    match must settle, is a beta-redex: the instance it stands for, written
    with the target's binders and beta-normalised.  So [?g (fst p)], with
    [?g] taken to be [λb. h (m - b)] from an earlier part of the pattern,
    stands for [h (m - fst q)] under the binder [q] that [p] meets — the
    shape a rule's statement takes once a lambda is the argument it is
    instantiated at.  [None] where an argument still has a variable to
    match, or the variable is not yet an abstraction: matching it as it
    stands is then the most that can be done. *)
let assigned_redex lconsts env pat (tmi, tyi) =
  match strip_applications pat with
  | (Variable _ as f), (_ :: _ as args) when (not (bound_in f env)) && not (term_member f lconsts) -> (
      match replacement tmi f with
      | Some (Abstraction _ as value) ->
          let settled v = term_member v lconsts || bound_in v env || replaces tmi v in
          if not (List.for_all settled (free_variables_of_list args)) then None
          else (
            try
              let args = List.map (instantiate tyi) args in
              let binders = List.map (fun (v, v') -> (v', to_variable (instantiate tyi v))) env in
              let assigned = instantiate_variables_of tyi tmi in
              Some (beta_norm (make_applications (value, List.map (fun a -> substitute binders (substitute assigned a)) args)))
            with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None)
      | Some (Variable _ | Constant _ | Application _) | None -> None)
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None

(** A pattern variable applied to arguments, once the match has made it an
    abstraction but the arguments still have variables to match, as the
    pattern it then is: the abstraction applied to the arguments and
    beta-reduced, as {!assigned_redex} reads it, but with the arguments'
    unmatched variables left matchable.  So [?f ?a], with [?f] taken to be
    [λj. x j ∧ x j], is matched as the pattern [x ?a ∧ x ?a].  The pattern
    is written at the types matched so far, so the answer gives the binders
    of the pattern at those types too ([binders]), the variables of the
    target it brings in, which are not to be matched ([constants]), and its
    unmatched variables paired with the variables they are at the original
    types ([originals]). *)
let reduced_application lconsts env pat (tmi, tyi) =
  match strip_applications pat with
  | (Variable _ as f), (_ :: _ as args) when (not (bound_in f env)) && not (term_member f lconsts) -> (
      match replacement tmi f with
      | Some (Abstraction _ as value) -> (
          let assigned v = replaces tmi v in
          let open_vars = List.filter (fun v -> not (term_member v lconsts || bound_in v env || assigned v)) (free_variables_of_list args) in
          if List.is_empty open_vars then None
          else
            try
              let originals = List.map (fun v -> (instantiate tyi v, v)) open_vars in
              let binders = List.map (fun (v, v') -> (instantiate tyi v, v')) env in
              let assignment = instantiate_variables_of tyi tmi in
              let args = List.map (fun a -> substitute assignment (instantiate tyi a)) args in
              let redex = beta_norm (make_applications (value, args)) in
              let constants =
                List.filter (fun v -> not (bound_in v originals || bound_in v binders)) (free_variables redex) in
              Some (binders @ env, redex, constants, originals)
            with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None)
      | Some (Variable _ | Constant _ | Application _) | None -> None)
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None

(** One step of first-order matching, [go] matching the subterms: a pattern
    variable takes the term it meets, provided no bound variable of the
    target escapes, and everything else must agree up to eta, a pattern
    variable already matched to an abstraction and applied being read as
    the redex it then is ({!assigned_redex}). *)
let structural_match go lconsts env pat tm (tmi, tyi) =
  match assigned_redex lconsts env pat (tmi, tyi) with
  | Some instance ->
      if eta_equal instance tm then (tmi, tyi)
      else miss "matching: an instantiated abstraction does not reduce to the target"
  | None ->
  match (pat, tm) with
  | Variable { var_ty = vty; _ }, _ when (not (bound_in pat env)) && not (term_member pat lconsts) ->
      let bound_targets = List.map snd env in
      if (not (List.is_empty bound_targets)) && List.exists (fun v -> term_member v bound_targets) (free_variables tm) then
        miss "matching: a bound variable of the target would escape its binder"
      else
        let tyi = match_type vty (type_of tm) tyi in
        (match replacement tmi pat with
        | Some t -> if eta_equal t tm then (tmi, tyi) else miss "matching: a pattern variable would stand for two different terms"
        | None -> ((tm, to_variable pat) :: tmi, tyi))
  | Variable _, Variable _ when bound_in pat env ->
      if Option.fold ~none:false ~some:(term_equal tm) (assoc_term pat env)
         && (match List.find_opt (fun (_, target) -> term_equal target tm) env with
             | Some (source, _) -> term_equal source pat | None -> false)
      then (tmi, tyi) else miss "matching: the pattern and the target bind different variables"
  | Variable _, Abstraction _ -> eta_expanded go lconsts env pat tm (tmi, tyi)
  | Variable _, _ ->
      if term_equal pat tm && not (List.exists (fun (_, v) -> term_equal v tm) env)
      then (tmi, tyi) else miss "matching: a fixed variable of the pattern does not occur in the target"
  | Constant (n, ty), Constant (n', ty') when symbol_equal n n' -> (tmi, match_type ty ty' tyi)
  | Application (f, x, _), Application (g, y, _) -> go env x y (go env f g (tmi, tyi))
  | Abstraction (v, bod, _), Abstraction (v', bod', _) ->
      let tyi = match_type v.var_ty v'.var_ty tyi in
      go ((var_term v, var_term v') :: env) bod bod' (tmi, tyi)
  | (Constant _ | Application _ | Abstraction _), _ -> eta_expanded go lconsts env pat tm (tmi, tyi)

(** A term and type instantiation, as matching builds it: [(replacement,
    variable)] pairs. *)
type substitution = (term * var) list * (simple_type * type_variable) list

(** The binders a match has entered, each pattern binder paired with the
    target binder it corresponds to. *)
type binders = (term * term) list

(** What a match tries where a pattern does not meet a term structurally:
    given the recursive match, the binders, the pattern, the term, the
    substitution so far and the failure, it returns an extended
    substitution or raises.  It sets [inverted] when its answer equals the
    target only up to some normalisation, which turns off the final check
    that the instance is the target. *)
type fallback =
  inverted:bool ref -> (binders -> term -> term -> substitution -> substitution) -> binders -> term -> term ->
  substitution -> exn -> substitution

let no_fallback ~inverted:_ _ _ _ _ _ failure = raise failure

(** A pattern outside the fragment: matching it has no single most general
    answer, so it is refused rather than guessed at.  This is distinct from
    an ordinary mismatch, which is a {!Match_miss}. *)
exception Not_a_pattern of string

(** The arguments of a matchable head, as the target variables they stand
    for.  Each must be a variable bound within the pattern, and they must be
    distinct: that is what makes the match unique. *)
let pattern_args env args =
  let bvars =
    List.map
      (fun a ->
        match assoc_term a env with
        | Some b -> b
        | None -> raise (Not_a_pattern "matching: the pattern applies a variable to something other than bound variables"))
      args
  in
  if not (distinct bvars) then
    raise (Not_a_pattern "matching: the pattern applies a variable to a repeated bound variable");
  bvars

(** A matchable variable [f] of type [fty], applied to arguments standing
    for the distinct target binders [bvars], matched against [tm]: [f] is
    the abstraction of [tm] over those binders, the only answer. *)
let abstraction_match env f fty bvars tm (tmi, tyi) =
  let in_scope = List.map snd env in
  if List.exists (fun v -> term_member v in_scope && not (term_member v bvars)) (free_variables tm) then
    miss "matching: a bound variable of the target would escape its binder";
  (* Do not turn a supplied function into an eta-expanded copy. The
     substitution is still checked by beta-reducing the whole pattern
     afterwards; contraction here needs no additional matching theory. *)
  let value = List.fold_right (fun v body ->
      match body with
      | Application (f, x, _) when term_equal x v && not (is_free_in v f) -> f
      | Variable _ | Constant _ | Application _ | Abstraction _ -> make_abstraction (v, body)) bvars tm in
  let tyi = match_type fty (type_of value) tyi in
  match replacement tmi f with
  | Some t -> if eta_equal t value then (tmi, tyi) else miss "matching: a pattern variable would stand for two different terms"
  | None -> ((value, to_variable f) :: tmi, tyi)

(** The head of an application of a matchable variable not yet matched,
    with the target binders its arguments stand for when they are distinct
    bound variables. *)
let unassigned_application lconsts env pat tmi =
  match strip_applications pat with
  | (Variable _ as f), (_ :: _ as args)
    when (not (bound_in f env)) && (not (term_member f lconsts)) && not (replaces tmi f) ->
      Some (f, try Some (pattern_args env args) with Not_a_pattern _ -> None)
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None

(** First-order matching, with two concessions to a pattern variable that is
    applied.  Applied to distinct bound variables, where the structural match
    misses, it is solved for the abstraction over them, as {!higher_order}
    solves it.  Applied to anything else before it is matched, its
    occurrence is postponed: another occurrence, under a binder, may settle
    it, and the postponed one is then read as the redex it is
    ({!assigned_redex}) instead of committing the variable to a structural
    answer the other occurrence contradicts.  Occurrences still unsettled at
    the end are matched structurally.  Postponement moves a mismatch out of
    the reach of the [fallback] of an enclosing term, so a match that misses
    after postponing anything is repeated without postponement. *)
let first_order ?(fixed = []) ?(fallback = no_fallback) lconsts pat tm =
  let attempt postponing =
    let inverted = ref false in
    let postponing = ref postponing in
    let postponed = ref [] in
    let anything_postponed = ref false in
    (* The variables not to be matched: [lconsts], and within a reduced
       application the variables of the target it brings in. *)
    let constants = ref lconsts in
    let rec go env pat tm (tmi, tyi) =
      match if !postponing then unassigned_application !constants env pat tmi else None with
      | Some (_, None) ->
          postponed := (env, pat, tm) :: !postponed;
          anything_postponed := true;
          (tmi, tyi)
      | _ -> (
          let saved = !postponed in
          try structural env pat tm (tmi, tyi)
          with Match_miss _ as failure ->
            postponed := saved;
            fallback ~inverted go env pat tm (tmi, tyi) failure)
    and structural env pat tm (tmi, tyi) =
      match reduced_application !constants env pat (tmi, tyi) with
      | Some (env', redex, extra, originals) ->
          let saved_constants = !constants and saved_postponing = !postponing in
          constants := extra @ saved_constants;
          postponing := false;
          let restore () = constants := saved_constants; postponing := saved_postponing in
          let tmi, tyi = try go env' redex tm (tmi, tyi) with failure -> restore (); raise failure in
          restore ();
          let original v = match assoc_term (var_term v) originals with Some w -> to_variable w | None -> v in
          (List.map (fun (t, v) -> (t, original v)) tmi, tyi)
      | None -> (
          let saved = !postponed in
          try structural_match go !constants env pat tm (tmi, tyi)
          with Match_miss _ as failure -> (
            postponed := saved;
            match unassigned_application !constants env pat tmi with
            | Some (f, Some bvars) -> abstraction_match env f (type_of f) bvars tm (tmi, tyi)
            | _ -> raise failure))
    in
    let head (_, pat, _) = fst (strip_applications pat) in
    (* Settle the postponed occurrences whose variable is now matched, until
       none is left that is; then match the rest as they stand. *)
    let rec settle state =
      let items = List.rev !postponed in
      postponed := [];
      let assigned (tmi, _) item = replaces tmi (head item) in
      let state, progressed =
        List.fold_left
          (fun (state, progressed) ((env, pat, tm) as item) ->
            if assigned state item then (go env pat tm state, true)
            else (postponed := item :: !postponed; (state, progressed)))
          (state, false) items in
      if progressed then settle state
      else if List.is_empty !postponed then state
      else (
        postponing := false;
        let items = List.rev !postponed in
        postponed := [];
        List.fold_left (fun state (env, pat, tm) -> go env pat tm state) state items)
    in
    let result =
      try
        let tmi, tyi = settle (go [] pat tm ([], seed_types lconsts fixed)) in
        let tyi = finish_types tyi in
        let tmi = instantiate_variables_of tyi tmi in
        if not !inverted && not (let instance = substitute tmi (instantiate tyi pat) in
                                 eta_equal instance tm || eta_equal (beta_norm instance) tm) then
          miss "matching: the instantiated pattern differs from the target";
        Ok (tmi, tyi)
      with Match_miss _ as failure -> Error failure in
    (result, !anything_postponed)
  in
  match attempt true with
  | Ok answer, _ -> answer
  | Error _, true -> (match attempt false with Ok answer, _ -> answer | Error failure, _ -> raise failure)
  | Error failure, false -> raise failure

(** {2 Higher-order matching over the pattern fragment} *)

let higher_order ?(fixed = []) ?(fallback = no_fallback) lconsts pat tm =
  let inverted = ref false in
  let rec go env pat tm state =
    try structural env pat tm state
    with Match_miss _ as failure -> fallback ~inverted go env pat tm state failure
  and structural env pat tm (tmi, tyi) =
    let matchable f = (not (bound_in f env)) && not (term_member f lconsts) in
    match strip_applications pat with
    (* A matchable head under one or more arguments: solve for an abstraction. *)
    | (Variable { var_ty = fty; _ } as f), (_ :: _ as args) when matchable f ->
        abstraction_match env f fty (pattern_args env args) tm (tmi, tyi)
    | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> (
        match (pat, tm) with
        | Variable { var_ty = vty; _ }, _ when matchable pat ->
            let bound_targets = List.map snd env in
            if (not (List.is_empty bound_targets)) && List.exists (fun v -> term_member v bound_targets) (free_variables tm) then
              miss "matching: a bound variable of the target would escape its binder"
            else
              let tyi = match_type vty (type_of tm) tyi in
              (match replacement tmi pat with
              | Some t -> if eta_equal t tm then (tmi, tyi) else miss "matching: a pattern variable would stand for two different terms"
              | None -> ((tm, to_variable pat) :: tmi, tyi))
        | Variable _, Variable _ when bound_in pat env ->
            if
              Option.fold ~none:false ~some:(term_equal tm) (assoc_term pat env)
              && (match List.find_opt (fun (_, target) -> term_equal target tm) env with
                 | Some (source, _) -> term_equal source pat
                 | None -> false)
            then (tmi, tyi)
            else miss "matching: the pattern and the target bind different variables"
        | Variable _, Abstraction _ -> eta_expanded go lconsts env pat tm (tmi, tyi)
        | Variable _, _ ->
            if term_equal pat tm && not (List.exists (fun (_, v) -> term_equal v tm) env) then (tmi, tyi)
            else miss "matching: a fixed variable of the pattern does not occur in the target"
        | Constant (n, ty), Constant (n', ty') when symbol_equal n n' -> (tmi, match_type ty ty' tyi)
        | Application (f, x, _), Application (g, y, _) -> go env x y (go env f g (tmi, tyi))
        | Abstraction (v, bod, _), Abstraction (v', bod', _) ->
            let tyi = match_type v.var_ty v'.var_ty tyi in
            go ((var_term v, var_term v') :: env) bod bod' (tmi, tyi)
        | (Constant _ | Application _ | Abstraction _), _ -> eta_expanded go lconsts env pat tm (tmi, tyi))
  in
  let tmi, tyi = go [] pat tm ([], seed_types lconsts fixed) in
  let tyi = finish_types tyi in
  let tmi = instantiate_variables_of tyi tmi in
  if not !inverted && not (eta_equal (beta_norm (substitute tmi (instantiate tyi pat))) tm) then
    miss "matching: the instantiated pattern differs from the target";
  (tmi, tyi)

(** The applications in a term of a variable that is neither fixed nor bound
    within it, each given with its arguments and the binders above it to
    [found], which may stop the search by answering [true]; the answer is
    whether it did.  Each spine is read once, a subterm whose free variables
    are all fixed or bound above it is not entered, and a shared subterm is
    entered once for each list of binders it is reached under, each node
    charging a step of work: the left side of a rule may be a large closed
    term, as an assumed condition of a computed value is. *)
let applied_variables fixed found pat =
  let entered = Term_nodes.create 16 in
  let rec search bound tm =
    Work_budget.step ();
    let open_variable v = not (term_member v fixed || term_member v bound) in
    let reached = Option.value ~default:[] (Term_nodes.find_opt entered tm) in
    if List.memq bound reached || not (List.exists open_variable (free_set tm)) then false
    else begin
      Term_nodes.replace entered tm (bound :: reached);
      match strip_applications tm with
      | (Variable _ as f), (_ :: _ as args) when open_variable f -> found bound args || List.exists (search bound) args
      | Abstraction (v, body, _), args -> search (var_term v :: bound) body || List.exists (search bound) args
      | (Variable _ | Constant _ | Application _), args -> List.exists (search bound) args
    end in
  search [] pat

let is_pattern lconsts pat =
  not (applied_variables lconsts (fun bound args -> not (List.for_all (fun a -> term_member a bound) args && distinct args)) pat)

let is_higher_pattern protected pat =
  applied_variables protected (fun _ _ -> true) pat && is_pattern protected pat
