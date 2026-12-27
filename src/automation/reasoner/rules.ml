(** A set of introduction, elimination and split rules, and the tactics that
    apply one.  Nothing here is trusted: a rule decides which subgoals to
    leave, and the justification builds the theorem through the kernel. *)

[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic
open Matching
open Dictionary_matching
open Rewrite
open Tactics

(** {2 Tracing} *)

let report trace fmt =
  Printf.ksprintf (fun message -> Option.iter (fun emit -> emit {Search_control.engine = "rules"; message}) trace) fmt

let show tm = Trace_printing.term tm

(** {2 Shapes} *)

(** [strip_forall_n n tm] splits off the first [n] universal binders of
    [tm]. *)
let rec strip_forall_n n tm =
  if n = 0 then ([], tm)
  else
    let v, b = destruct_forall tm in
    let vs, b = strip_forall_n (n - 1) b in
    (v :: vs, b)

(** The name of a type's constructor, or [""] for a type variable. *)
let type_key ty = if is_type_variable ty then "" else fst (destruct_type ty)

(** {2 Rules} *)

type kind = Intro | Elim | Split

type action = Introduction | Elimination | Splitting of Simp.split

type rule = {
  rule_thm : thm;  (** as it was declared *)
  rule_form : thm;  (** the form that is actually applied *)
  rule_kind : action;
  rule_key : string;  (** the head of the part that is matched *)
  rule_arity : int;  (** the subgoals it leaves *)
  rule_safe : bool;
  rule_higher : bool;  (** the matched part is not first-order *)
}

let thm_of r = r.rule_thm
let kind_of r = match r.rule_kind with
  | Introduction -> Intro | Elimination -> Elim | Splitting _ -> Split
let is_safe r = r.rule_safe
let arity r = r.rule_arity

(** Rules are ordered safe first and then by the subgoals they leave, which
    is the order they are tried in; the rest of the key only has to tell
    distinct rules apart canonically.  It is read off the statements alone —
    alpha-invariantly, and never through a theorem's internal evidence —
    and every part of it is cheap to compare before the terms are reached. *)
let compare_rule a b =
  let rank r =
    (not r.rule_safe, r.rule_arity,
     (match r.rule_kind with Introduction -> 0 | Elimination -> 1 | Splitting _ -> 2), r.rule_key)
  in
  match Stdlib.compare (rank a) (rank b) with
  | 0 -> ( match compare_thm a.rule_thm b.rule_thm with 0 -> compare_thm a.rule_form b.rule_form | c -> c)
  | c -> c

module Bucket = Set.Make (struct type t = rule let compare = compare_rule end)
module Keys = Map.Make (String)

(** Rules by the head symbol of what they match, each bucket in the order
    they are tried, so that filing one is logarithmic in its bucket; and the
    heads, the one filed last first, or after a join in their canonical
    order, which is the order the searches that take every rule receive
    them in. *)
type buckets = { sets : Bucket.t Keys.t; heads : string list }

let no_buckets = { sets = Keys.empty; heads = [] }

type ruleset = {
  rs_intros : buckets;
  rs_elims : buckets;
  rs_splits : buckets;
  rs_dictionaries : dictionaries;  (** what lets a generic rule match at an instance *)
}

let empty_rs = { rs_intros = no_buckets; rs_elims = no_buckets; rs_splits = no_buckets; rs_dictionaries = no_dictionaries }

let dictionaries rs = rs.rs_dictionaries

let with_dictionaries rs rs_dictionaries = { rs with rs_dictionaries }

(** {2 Reading a theorem as a rule}

    An introduction rule [⊢ ∀xs. A1 ⇒ ... ⇒ An ⇒ B] is applied backwards to
    a goal matching [B], leaving the [Ai].

    An elimination rule [⊢ ∀xs. P ⇒ M1 ⇒ ... ⇒ Mn ⇒ Q] has [Q] one of the
    [xs], at [prop]: [P] is its major premise, matched against an assumption,
    and each [Mi] is either a {e minor} [∀ys. A1 ⇒ ... ⇒ Ak ⇒ Q], which
    becomes a subgoal with the [Ai] assumed and the [ys] fresh, or a
    {e side condition}, which becomes a subgoal on its own.

    A destruction rule [⊢ ∀xs. A1 ⇒ ... ⇒ An ⇒ B] is read as the elimination
    rule [⊢ ∀xs q. A1 ⇒ ... ⇒ An ⇒ (B ⇒ q) ⇒ q], so that chaining forwards
    from an assumption and reasoning backwards from the goal are the same
    mechanism. An unconditional equivalence [⊢ ∀xs. L ⇔ R], which has no
    premise to chain from, is the destruction [L ⇒ R]. *)

(* A theorem [⊢ ∀xs. L ⇔ R] as the destruction rule [⊢ ∀xs. L ⇒ R]: an
   equivalence without premises is used forwards, as a relation's [cases] is,
   from membership evidence to the rules that give it. A conditional
   equivalence [⊢ ∀xs. A1 ⇒ ... ⇒ An ⇒ (L ⇔ R)] already chains from its
   premises, to the whole equivalence, which is then usable either way; it
   and any other theorem are returned as they are. *)
let forwards th =
  let vs, sth = specialise_all_variables [] th in
  match as_equation (conclusion sth) with
  | Some (l, _) when type_equal (type_of l) prop_type ->
      generalise_list vs (discharge l (equality_modus_ponens sth (assumption l)))
  | Some _ -> th
  | None -> th

let dest_to_elim th =
  let vs, sth = specialise_all_variables [] (forwards th) in
  let prems, b = strip_implications (conclusion sth) in
  if List.is_empty prems then Refusal.refuse "a destruction rule needs a premise to chain from";
  let q = variant (free_variables (conclusion sth) @ free_variables_of_list (hypotheses sth)) (make_variable ("q", prop_type)) in
  let major = match prems with major :: _ -> major | [] -> Refusal.refuse "a destruction rule needs a premise to chain from" in
  let local, outer = List.partition (fun v -> not (is_free_in v major)) vs in
  if List.is_empty local then (
    let minor = make_implication (b, q) in
    let body = List.fold_left modus_ponens sth (List.map assumption prems) in
    generalise_list (vs @ [ q ]) (List.fold_right discharge prems (discharge minor (modus_ponens (assumption minor) body))))
  else (
    (* Parameters absent from the major premise cannot be inferred by
       matching it. Keep them universally quantified in its consequence;
       for example, map R A B yields ∀x y. R x y ⇒ y ∈ B. This also
       preserves empty-type semantics: no arbitrary witness is chosen. *)
    let consequence = generalise_list local (modus_ponens sth (assumption major)) in
    let minor = make_implication (conclusion consequence, q) in
    generalise_list (outer @ [q]) (discharge major (discharge minor (modus_ponens (assumption minor) consequence))))

(** Whether a premise of an elimination rule is a minor: what it concludes,
    under its own quantifiers and assumptions, is the rule's conclusion. *)
let is_minor q m =
  let _, body = strip_forall m in
  let _, c = strip_implications body in
  term_equal c q

let mk_intro ?(indexed = true) safe th =
  let vs, sth = specialise_all_variables [] th in
  let prems, b = strip_implications (conclusion sth) in
  if indexed && is_variable b then Refusal.refuse "its conclusion is a variable, so it would match every goal";
  (* Every quantified parameter not fixed by the conclusion asks for a
     witness, even if it is vacuous. Such a choice is never safe. *)
  let loose = List.filter (fun v -> not (is_free_in v b)) vs in
  {
    rule_thm = th;
    rule_form = th;
    rule_kind = Introduction;
    rule_key = head_name b;
    rule_arity = List.length prems;
    rule_safe = (safe || List.is_empty prems) && List.is_empty loose;
    rule_higher = is_higher_pattern (free_variables_of_list (hypotheses th)) b;
  }

let mk_elim ?declared safe th =
  let is_equivalence b = match as_equation b with
    | Some (l, _) -> type_equal (type_of l) prop_type
    | None -> false in
  let declared, as_elim = match declared with Some d -> d, false | None -> th, true in
  let vs, sth = specialise_all_variables [] th in
  let prems, q = strip_implications (conclusion sth) in
  if not (List.exists (alpha_equal q) vs) then
    Refusal.refuse ("its conclusion is not one of the variables it quantifies"
              ^ if as_elim && (prems <> [] || is_equivalence q) then "; register it with dest: to use it forwards" else "");
  if not (type_equal (type_of q) prop_type) then Refusal.refuse "its conclusion is not a proposition";
  match prems with
  | [] -> Refusal.refuse "it has no major premise"
  | major :: _ ->
      if is_free_in q major then Refusal.refuse "its major premise mentions its conclusion";
      {
        rule_thm = declared;
        rule_form = th;
        rule_kind = Elimination;
        rule_key = head_name major;
        rule_arity = List.length prems - 1;
        rule_safe = safe;
        rule_higher = is_higher_pattern (free_variables_of_list (hypotheses th)) major;
      }

let mk_split th =
  let split = Simp.split_of_thm th in
  let key = type_key (Simp.split_type split) in
  if String.equal key "" then Refusal.refuse "its scrutinee has no type constructor";
  {
    rule_thm = th;
    rule_form = th;
    rule_kind = Splitting split;
    rule_key = key;
    rule_arity = 1;
    rule_safe = false;
    rule_higher = false;
  }

(** {2 Building rulesets} *)

let file r buckets =
  { sets = Keys.update r.rule_key (fun bucket -> Some (Bucket.add r (Option.value bucket ~default:Bucket.empty))) buckets.sets;
    heads = r.rule_key :: List.filter (fun key -> not (String.equal key r.rule_key)) buckets.heads }

(** Add the rules a list of theorems yields, reporting and ignoring any that
    cannot be used. *)
let add_rules strict trace make place rs ths =
  List.fold_left
    (fun rs th ->
      Work_budget.step ();
      match make th with
      | r ->
          if Option.is_some trace then
            report trace "%s rule%s: %s"
              (match kind_of r with Intro -> "intro" | Elim -> "elim" | Split -> "split")
              (if r.rule_safe then " (safe)" else "")
              (show (conclusion th));
          if String.equal r.rule_key "" && Option.is_some trace then report trace "  it has no head symbol, so it is tried on every goal";
          place rs r
      | exception Refusal.Refused {origin; reason = why} ->
          if strict then Refusal.refuse_as origin ("rule registration: " ^ why);
          if Option.is_some trace then report trace "ignoring %s: %s" (show (conclusion th)) why;
          rs)
    rs ths

let add_intros ?(strict = false) ?trace ?(safe = false) rs ths =
  add_rules strict trace (mk_intro safe) (fun rs r -> { rs with rs_intros = file r rs.rs_intros }) rs ths

let add_elims ?(strict = false) ?trace ?(safe = false) rs ths =
  add_rules strict trace (mk_elim safe) (fun rs r -> { rs with rs_elims = file r rs.rs_elims }) rs ths

let add_dests ?(strict = false) ?trace ?(safe = false) rs ths =
  add_rules strict trace
    (fun th -> mk_elim ~declared:th safe (dest_to_elim th))
    (fun rs r -> { rs with rs_elims = file r rs.rs_elims })
    rs ths

let add_splits ?(strict = false) ?trace rs ths = add_rules strict trace mk_split (fun rs r -> { rs with rs_splits = file r rs.rs_splits }) rs ths

let del_rules ?kind rs ths =
  let gone = List.map conclusion ths in
  let keep r = not (List.exists (alpha_equal (conclusion r.rule_thm)) gone) in
  let drop buckets =
    let sets = Keys.filter_map (fun _ rules ->
        let kept = Bucket.filter keep rules in
        if Bucket.is_empty kept then None else Some kept) buckets.sets in
    { sets; heads = List.filter (fun key -> Keys.mem key sets) buckets.heads } in
  let selected bucket = match kind with None -> true | Some wanted -> wanted = bucket in
  { rs with
    rs_intros = (if selected Intro then drop rs.rs_intros else rs.rs_intros);
    rs_elims = (if selected Elim then drop rs.rs_elims else rs.rs_elims);
    rs_splits = (if selected Split then drop rs.rs_splits else rs.rs_splits) }

let clear rs = function
  | Intro -> { rs with rs_intros = no_buckets }
  | Elim -> { rs with rs_elims = no_buckets }
  | Split -> { rs with rs_splits = no_buckets }

let all buckets = List.concat_map (fun key -> List.map thm_of (Bucket.elements (Keys.find key buckets.sets))) buckets.heads
let intro_rules rs = all rs.rs_intros
let elim_rules rs = all rs.rs_elims
let split_rules rs = all rs.rs_splits
let rules rs = intro_rules rs @ elim_rules rs @ split_rules rs


(** {2 Looking rules up} *)

let bucket buckets k = match Keys.find_opt k buckets.sets with Some rules -> Bucket.elements rules | None -> []

(** The rules of a bucket that could apply to a term, together with those
    filed under no head symbol, and dropping any whose support, its grade
    with that of its statement, the goal's bound already refuses, as the
    simplifier does.  Instantiating a rule can only raise its support, so
    this filter is sound, and it is what makes the reasoner degrade to its
    intuitionistic part under a constructive bound rather than fail. *)
let candidates buckets g tm =
  let key = head_name tm in
  let here = if String.equal key "" then bucket buckets "" else bucket buckets key @ bucket buckets "" in
  List.filter (fun r -> World.leq (Tactics.support r.rule_form) g.bound) here

let intro_candidates rs g = candidates rs.rs_intros g g.w

let elim_candidates rs g =
  List.concat_map (fun (_, th) -> candidates rs.rs_elims g (conclusion th)) g.asl
  |> List.fold_left (fun acc r -> if List.memq r acc then acc else r :: acc) []
  |> List.rev

(** The variables of a goal a split rule could take apart. *)
let split_candidates rs g =
  let vars = List.sort_uniq alpha_compare (free_variables g.w @ free_variables_each (List.map (fun (_, th) -> conclusion th) g.asl)) in
  List.concat_map
    (fun v ->
      List.filter_map
        (fun r -> if World.leq (Tactics.support r.rule_form) g.bound then Some (r, v) else None)
        (bucket rs.rs_splits (type_key (type_of v))))
    vars

(** {2 Inhabitants} *)

let inhabitant rs g ty =
  match List.find_opt (fun v -> type_equal (type_of v) ty) g.ctx with
  | Some v -> Some v
  | None ->
      (* A case of a split rule whose pattern binds nothing names a closed
         term of the type: a constructor without arguments. *)
      let closed_case r =
        let _, body = strip_forall (conclusion r.rule_form) in
        let cases = try strip_conjunctions (right_side body) with Refusal.Refused _ -> [] in
        List.find_map (fun case ->
            if is_forall case || not (is_implication case) then None
            else match as_equation (fst (destruct_implication case)) with
              | Some (_, pattern) when List.is_empty (free_variables pattern) ->
                  (try Some (instantiate (type_match (type_of pattern) ty []) pattern) with Refusal.Refused _ -> None)
              | _ -> None) cases in
      List.find_map (fun r -> match r.rule_kind with Splitting _ -> closed_case r | Introduction | Elimination -> None)
        (bucket rs.rs_splits (type_key ty))

(** {2 Witnesses by unification}

    A premise whose variables a rule's conclusion does not determine, like a
    conjunct of an existential goal, is often settled by what is already
    known: it is an assumption, an instance of reflexivity, or the
    conclusion of an introduction rule, once those variables are chosen to
    make it so.  Here they stand as metavariables for as long as it takes to
    unify the parts with those candidates, and a type variable only they
    mention is flexible too. *)

let witnesses ?(step = ignore) ?(limit = max_int) ?(rules = fun _ -> []) ?(inhabitant = fun _ -> None) ?(every = false) g vars parts =
  let assumptions = List.map (fun (_, th) -> conclusion th) g.asl in
  let known = g.w :: g.ctx @ assumptions in
  let fixed_types = List.concat_map term_type_variables known in
  let loose_types =
    List.fold_left (fun acc ty ->
        if List.exists (type_equal ty) acc || List.exists (type_equal ty) fixed_types then acc else acc @ [ ty ])
      [] (List.concat_map (fun v -> type_variables (type_of v)) vars) in
  let env = Search.new_env (known @ parts @ vars) in
  let env, flexible = Search.flexible_types env loose_types in
  let vars' = List.map (instantiate flexible) vars in
  let env, metas =
    List.fold_left (fun (env, acc) v -> let env, m = Search.new_meta env [] (type_of v) in (env, acc @ [ m ])) (env, []) vars' in
  let parts = List.map (fun p -> substitute (List.combine metas (List.map to_variable vars')) (instantiate flexible p)) parts in
  (* A rule's conclusion, with its parameters and the type variables of a
     closed rule made flexible, so that unification may choose them. *)
  let conclusion env th =
    let env, fact = Search.fact env th in
    let vs, body = strip_forall fact.formula in
    let env, ms = List.fold_left (fun (env, acc) v -> let env, m = Search.new_meta env [] (type_of v) in (env, m :: acc)) (env, []) vs in
    (env, snd (strip_implications (substitute (List.combine (List.rev ms) (List.map to_variable vs)) body))) in
  let unifiers env part =
    let part = Search.instantiate env part in
    (* An equation is an instance of reflexivity, and so is one under
       universal quantifiers, [∀x. l x = r x], once its sides unify with the
       bound variables held fixed: each is a parameter no witness may
       mention. *)
    let rec reflexive env part =
      if is_equation part then [ (fun () -> Search.unify ~patterns:false env (left_side part) (right_side part)) ]
      else if is_forall part then
        let v, body = destruct_forall part in
        let env, p = Search.new_param env (type_of v) in
        reflexive env (substitute [ (p, to_variable v) ] body)
      else [] in
    let reflexive = reflexive env part in
    List.map (fun a () -> Search.unify ~patterns:false env part a) assumptions
    @ reflexive
    @ List.map (fun th () -> let env, c = conclusion env th in Search.unify ~patterns:false env part c) (rules { g with w = part }) in
  let rigid ty = List.for_all (fun v -> List.exists (type_equal v) fixed_types) (type_variables ty) in
  let settled env =
    let tyi = List.map (fun (v, ty) -> (Search.resolve_type env v, ty)) flexible in
    (* A variable nothing constrains is any inhabitant of its type. *)
    let filled w =
      if Search.is_meta env w && List.for_all rigid (type_variables (type_of w)) then
        Option.value ~default:w (inhabitant (type_of w))
      else w in
    let ws = List.map (fun m -> filled (Search.instantiate env m)) metas in
    if List.for_all (fun w -> not (List.exists (Search.is_meta env) (free_variables w)) && List.for_all rigid (term_type_variables w)) ws
       && List.for_all (fun (ty, _) -> rigid ty) tyi
    then Some (tyi, ws) else None in
  let open_in env part = List.exists (Search.is_meta env) (free_variables (Search.instantiate env part)) in
  (* Each part still mentioning an unchosen variable is unified with a
     candidate, or, unless [every] part must be, passed over for the others
     to settle. *)
  let found = ref [] in
  let rec search env = function
    | _ when List.length !found >= limit -> ()
    | [] -> (
        match settled env with
        | Some (tyi, ws) when not (List.exists (fun (_, ws') -> List.equal alpha_equal ws ws') !found) ->
            found := (tyi, ws) :: !found
        | _ -> ())
    | part :: rest when not (open_in env part) -> search env rest
    | part :: rest ->
        List.iter (fun unify -> step (); Option.iter (fun env -> search env rest) (unify ())) (unifiers env part);
        if not every then search env rest in
  search env parts;
  List.rev !found

(** {2 Applying a rule}

    These two functions are the only ones that build a goalstate from a rule,
    so the grade check below cannot be got round by a path added later. *)

(** Match a rule's pattern, leaving the variables and type variables of its
    hypotheses and context as they are, and matching an operation at a
    dictionary through the equations of [dictionaries]. *)
let match_with ~dictionaries r protected pat tm =
  let fixed = hypothesis_types r.rule_form in
  if r.rule_higher then higher_match_opt ~fixed ~dictionaries protected pat tm
  else term_match_opt ~fixed ~dictionaries protected pat tm

(** An instance of a rule with its dictionaries settled: each undetermined
    variable of a class's type is the instance [dictionaries] records at
    that type, or else the dictionary class inference finds for it among
    the goal's fixed variables — at a type variable, the class constraint
    on it, reached by superclass coercions where it must be — which
    coherence makes the one to use.  The dictionaries are then reduced to
    the instances' own operations if a match went through them or a
    dictionary was chosen.  Also the variables still undetermined, and
    whether the instance was reduced: reducing rewrites every dictionary
    equation's instance in it, those of the goal's own terms among them,
    so a reduced instance says what the goal says only once the goal is
    reduced too. *)
let settle_dictionaries dictionaries ~reduce g instance loose =
  let scope = List.filter_map (fun v -> match v with Variable { var_name = name; var_ty = ty; _ } -> Some (name, ty) | Constant _ | Application _ | Abstraction _ -> None) g.ctx in
  let chosen = List.filter_map (fun v ->
      match dictionary_instances dictionaries (type_of v) with
      | d :: _ -> Some (d, to_variable v)
      | [] -> Option.map (fun d -> (d, to_variable v)) (resolve_dictionary dictionaries ~scope (type_of v))) loose in
  let instance = if List.is_empty chosen then instance else instantiate_theorem chosen instance in
  let reduced = reduce || not (List.is_empty chosen) in
  let instance = if reduced then conversion_rule (normalise_dictionaries_conversion dictionaries) instance else instance in
  (instance, List.filter (fun v -> not (replaces chosen v)) loose, reduced)

(** An instance of a rule whose dictionary variables were instantiated at
    the goal's dictionaries, with every route of coercions it then contains
    the canonical one, as the elaborator writes it: a premise reaching an
    ancestor along another route would otherwise not be the proposition its
    subgoal is proved as. *)
let canonical_instance dictionaries instance =
  conversion_rule (canonical_dictionaries_conversion dictionaries) instance

(** The goal as the rule sees it once its dictionaries are reduced, and the
    equation between the two, if reducing them changes it. *)
let reduced_goal dictionaries w =
  let eq = normalise_dictionaries_conversion dictionaries w in
  if alpha_equal (right_side (conclusion eq)) w then (w, None) else (right_side (conclusion eq), Some eq)

(** A rule with its type variables renamed apart from the goal's.  Matching
    fixes the ones its pattern mentions, but a type variable only a premise
    mentions would otherwise be taken for the goal's own. *)
let types_apart g th = types_apart_from (goal_frees g) th

(** The one way, if there is exactly one, of choosing the undetermined
    variables [loose] that makes each of [premises] an assumption of [g] or
    an instance of reflexivity. A conjunctive premise is known when each of
    its conjuncts is, so it is its conjuncts that are unified with the
    assumptions. A witness may be chosen by one premise and leave another
    closed but unproved: where several are found, the one under which every
    premise is an assumption or an instance of reflexivity is taken, if
    exactly one is.  The choices are enumerated once, at most eight of them,
    and each unification tried is charged to [step], which polls the
    request's cancellation too. *)
let determine ~step g loose premises =
  let premises = List.concat_map strip_conjunctions premises in
  let known (tyi, ws) =
    List.for_all (fun p ->
        let p = substitute (List.combine ws (List.map (fun v -> to_variable (instantiate tyi v)) loose)) (instantiate tyi p) in
        List.exists (fun (_, th) -> alpha_equal (conclusion th) p) g.asl
        || (is_equation p && alpha_equal (left_side p) (right_side p))) premises in
  match witnesses ~step ~limit:8 ~every:true g loose premises with
  | [ found ] -> Some found
  | _ :: _ :: _ as choices -> (match List.filter known choices with
      | [ found ] -> Some found
      | _ -> None)
  | [] -> None

(** The one choice, if there is exactly one, of the type variables that the
    undetermined variables [loose] mention and nothing in [g] fixes, under
    which one of [premises] is an assumption of [g]; none when there is no
    such type variable.  A type variable of the rule's own that only those
    variables mention, such as the type of an obtains rule's index under
    its class constraint, is not settled by the rule's conclusion; Isabelle
    keeps it schematic until an assumption closes a premise.  Here it is
    settled by that assumption at once, a continuation premise among them:
    the variables are then witnessed at a type of the goal's, a dictionary
    found in its context. *)
let premise_types ~dictionaries g fixed loose premises =
  let known = List.concat_map term_type_variables (goal_frees g) @ fixed in
  let open_types = List.fold_left (fun acc ty ->
      if List.exists (type_equal ty) (acc @ known) then acc else acc @ [ ty ])
      [] (List.concat_map (fun v -> type_variables (type_of v)) loose) in
  if List.is_empty open_types then []
  else
    let flexible ty = List.exists (type_equal ty) open_types in
    let choices = List.concat_map (fun premise ->
        let protected = List.filter (fun v -> not (List.exists (alpha_equal v) loose)) (free_variables premise) in
        let fixed = List.filter (fun ty -> not (flexible ty)) (term_type_variables premise) in
        List.filter_map (fun (_, th) ->
            match term_match_opt ~fixed ~dictionaries protected premise (conclusion th) with
            | Some (_, tyi) ->
                (* One type for each open type variable, in their order. *)
                let chosen = List.map (fun ty -> List.find_opt (fun (_, v) -> type_equal (v : type_variable :> simple_type) ty) tyi) open_types in
                if List.for_all Option.is_some chosen then Some (List.filter_map Fun.id chosen) else None
            | None -> None) g.asl) premises in
    let same a b = List.for_all2 (fun (x, _) (y, _) -> type_equal x y) a b in
    match choices with
    | chosen :: rest when List.for_all (same chosen) rest -> chosen
    | _ -> []

(** A rule's instance at a choice {!determine} made. *)
let at_witnesses loose (tyi, ws) instance =
  instantiate_theorem (List.combine ws (List.map (fun v -> to_variable (instantiate tyi v)) loose)) (instantiate_type_variables tyi instance)

(** Which part of a rule is matched against the goal: the consequent under
    every premise, the implication left under the first [n] premises, or
    the statement with only its first [n] universals matched. *)
type reading = Consequent | Premises of int | Binders of int

(** The refusal of a rule whose conclusion [pat] does not match the goal
    [w]. A goal that equates functions meeting a conclusion that equates
    values of another type is told so, with the method that reduces such an
    equation to pointwise equality: function extensionality is the [ext]
    method, not a fact that a rule can name. *)
let unmatched what pat w =
  let base = what ^ ": the theorem's conclusion does not match the goal" in
  let equated term = Option.map (fun (left, _) -> type_of left) (as_equation term) in
  match equated w, equated pat with
  | Some goal_type, Some conclusion_type
    when Option.is_some (as_function_type goal_type) && Option.is_none (as_function_type conclusion_type)
         && (match conclusion_type with Type_variable _ -> false | Type_application _ -> true) ->
      Refusal.refuse (base ^ ": the goal equates functions but the theorem equates values of another type; \
                             the ext method reduces an equation between functions to pointwise equality")
  | _ -> Refusal.refuse base

let apply_intro_as ?(what = "rule") ?(dictionaries = no_dictionaries) ?(instantiate = true) ?(step = ignore) reading r : tactic =
 fun g ->
  let avoid = goal_frees g in
  let vs, sth = specialise_all_variables avoid (types_apart g r.rule_form) in
  (* A reading that keeps some of the rule's binders, or some of its
     premises, as part of what it concludes. *)
  let vs, sth, (prems, pat) = match reading with
    | Binders count when count < List.length vs ->
        let sth = generalise_list (List.filteri (fun index _ -> index >= count) vs) sth in
        List.filteri (fun index _ -> index < count) vs, sth, ([], conclusion sth)
    | Premises count -> vs, sth, strip_n_implications count (conclusion sth)
    | Binders _ | Consequent -> vs, sth, strip_implications (conclusion sth) in
  let protected = free_variables_of_list (hypotheses r.rule_form) @ context r.rule_form in
  let r = if reading = Consequent then r else {r with rule_higher = is_higher_pattern protected pat} in
  let tmi, tyi =
    match match_with ~dictionaries r protected pat g.w with
    | Some s -> s
    | None -> unmatched what pat g.w
  in
  let instance = instantiate_substitution (tmi, tyi) sth in
  let instance = canonical_instance dictionaries (beta_rule instance) in
  let n = List.length prems in
  (* Matching is up to eta, so the instance may say what the goal says
     with [g h] where the goal has [λj. g h j]; it is made to say it so,
     and again once both have their dictionaries reduced, where a match
     through a dictionary leaves the difference until then. *)
  let towards w instance =
    let premises, consequent = strip_n_implications n (conclusion instance) in
    if alpha_equal consequent w || not (eta_equal consequent w) then instance
    else eta_bridge (List.fold_right (fun p c -> make_implication (p, c)) premises w) instance in
  let instance = towards g.w instance in
  let determined v = replaces tmi v in
  let loose =
    List.map (Kernel.instantiate tyi) vs
    |> List.filter (fun v -> (not (determined v)) && List.exists (alpha_equal v) (context instance))
  in
  (* A match through a dictionary equation, or between two routes to one
     dictionary, leaves an instance that says what the goal says only once
     both have their dictionaries reduced. *)
  let reduce = not (alpha_equal (snd (strip_n_implications n (conclusion instance))) g.w) in
  let instance, loose, reduced = settle_dictionaries dictionaries ~reduce g instance loose in
  let instance, loose, reduced =
    match premise_types ~dictionaries g (hypothesis_types r.rule_form) loose (fst (strip_n_implications n (conclusion instance))) with
    | [] -> (instance, loose, reduced)
    | tyi -> settle_dictionaries dictionaries ~reduce:reduced g (instantiate_type_variables tyi instance) (List.map (Kernel.instantiate tyi) loose) in
  let w, restore = if reduced then reduced_goal dictionaries g.w else (g.w, None) in
  let instance = if reduced then towards w instance else instance in
  if reduced && not (alpha_equal (snd (strip_n_implications n (conclusion instance))) w) then
    Refusal.refuse (what ^ ": the theorem's conclusion does not match the goal");
  let restore th = match restore with Some eq -> equality_modus_ponens (sym eq) th | None -> th in
  admit what g instance;
  (* Where the assumptions determine the undetermined variables in exactly
     one way, each premise mentioning them becoming an assumption or an
     instance of reflexivity, the rule is used at that instance; otherwise
     they are left to be witnessed, together, in one subgoal.  A rule that
     concludes one of its own variables is an elimination rule, an obtains
     rule among them, applied to the goal as its thesis: a minor premise,
     one concluding that variable, is the continuation, proved once the rule
     is applied, and so determines nothing, just as when the rule
     eliminates an assumption. *)
  let continuation = List.map (fun p -> List.exists (alpha_equal pat) vs && is_minor pat p) prems in
  let instance, loose =
    if List.is_empty loose || not instantiate then (instance, loose)
    else
      let premises = fst (strip_n_implications n (conclusion instance)) in
      let premises = List.concat (List.map2 (fun continues premise -> if continues then [] else [ premise ]) continuation premises) in
      match determine ~step g loose premises with
      | Some found -> (at_witnesses loose found instance, [])
      | None ->
          (* A type only those variables have cannot be chosen once they are
             quantified in a subgoal, so it is settled here if every way of
             witnessing them agrees on it. *)
          match witnesses ~step ~limit:4 g loose premises with
          | (tyi, _) :: rest when not (List.is_empty tyi)
                               && List.for_all (fun (tyi', _) -> List.for_all2 (fun (a, _) (b, _) -> type_equal a b) tyi tyi') rest ->
              (instantiate_type_variables tyi instance, List.map (Kernel.instantiate tyi) loose)
          | _ -> (instance, loose) in
  let prems', _ = strip_n_implications n (conclusion instance) in
  (* A premise equating two dictionaries that reduce to one is known by
     their reductions, as a sort's coherence premise becomes where the goal
     assumes it or where the rule is used at instances. The two sides need
     not be reduced alike: a chained fact that settled one side's dictionary
     through the dictionaries grounds the rule's routes from it, and one
     settled later leaves the other side's route as the instance has it. *)
  let settled p = match as_equation p with
    | Some (l, r) when is_dictionary dictionaries l -> dictionaries_equal dictionaries l r
    | Some _ -> None
    | None -> None in
  if List.is_empty loose then
    let premises = List.map (fun p -> p, settled p) prems' in
    (List.filter_map (fun (p, known) -> if Option.is_some known then None else Some { g with w = p }) premises, fun ths ->
        let _, proofs = List.fold_left (fun (ths, proofs) (_, known) ->
            match known, ths with
            | Some equation, _ -> (ths, equation :: proofs)
            | None, th :: rest -> (rest, th :: proofs)
            | None, [] -> Refusal.refuse (what ^ ": a premise was left without a proof")) (ths, []) premises in
        restore (List.fold_left modus_ponens instance (List.rev proofs)))
  else if not instantiate then Refusal.refuse (what ^ ": the theorem leaves a variable of its premises undetermined")
  else
    (* The witnesses have to agree across the premises, so they are found
       together, in one subgoal, rather than one premise at a time. *)
    let n = List.length prems' in
    let subgoal = List.fold_right (fun v b -> make_exists (v, b)) loose (make_conjunctions prems') in
    let rec elim vs th =
      match vs with
      | [] -> List.fold_left modus_ponens instance (conj_parts n th)
      | v :: rest ->
          (* The subgoal's proof may name its bound variable differently. *)
          let x, body = destruct_exists (conclusion th) in
          choose v th (elim rest (assumption (substitute [ (v, to_variable x) ] body)))
    in
    ([ { g with w = subgoal } ], fun ths -> restore (elim loose (one_just ths)))

(** Count a reasoner rule's attempts and uses in a {!Proof_trace} profile. *)
let observed origin r (t : tactic) : tactic = fun g ->
  if Proof_trace.on () then (
    let stat = Proof_trace.attempt (Proof_trace.Theorem r.rule_thm) origin (fun () -> show (conclusion r.rule_thm)) ~fallback:Trace_printing.plain g.w in
    let state = t g in
    Proof_trace.used stat;
    state)
  else t g

let apply_intro ?what ?dictionaries ?instantiate ?step r =
  observed Proof_trace.Intro r (apply_intro_as ?what ?dictionaries ?instantiate ?step Consequent r)

(* [elim_on r g a] is the state applying [r] to the goal [g] by matching its
   major premise with the assumption [a], if it matches. *)
let elim_on ~what ~dictionaries ~instantiate ~step ~trace r g =
  let avoid = goal_frees g in
  let vs, sth = specialise_all_variables avoid (types_apart g r.rule_form) in
  let prems, q = strip_implications (conclusion sth) in
  let major, minors = match prems with major :: minors -> (major, minors) | [] -> Refusal.refuse "elim: the rule has no major premise" in
  let protected = free_variables_of_list (hypotheses r.rule_form) @ context r.rule_form in
  (* A minor's own binders and antecedents are counted before [q] is
     instantiated: once it stands for the goal, the goal's own universals
     and antecedents would be indistinguishable from the minor's. *)
  let shapes =
    List.map
      (fun m ->
        if not (is_minor q m) then None
        else
          let ys, body = strip_forall m in
          Some (List.length ys, List.length (fst (strip_implications body))))
      minors
  in
  let on (_, a) =
    match match_with ~dictionaries r protected major (conclusion a) with
    | None -> None
    | Some (tmi, tyi) -> (
        (* The conclusion stands for the goal, which is put in only once the
           rule's own dictionaries are settled, so that reducing them leaves
           the goal as it is. *)
        let q' = Kernel.instantiate tyi q in
        let instance = canonical_instance dictionaries (beta_rule (instantiate_substitution (tmi, tyi) sth)) in
        let determined v = alpha_equal v q' || replaces tmi v in
        let loose =
          List.map (Kernel.instantiate tyi) vs
          |> List.filter (fun v -> (not (determined v)) && List.exists (alpha_equal v) (context instance))
        in
        let reduce = match fst (strip_n_implications (List.length prems) (conclusion instance)) with
          | major' :: _ -> not (alpha_equal major' (conclusion a))
          | [] -> Internal_error.violated "an elimination instance lost its major premise" in
        let instance, loose, reduced = settle_dictionaries dictionaries ~reduce g instance loose in
        let instance = instantiate_theorem [ (g.w, to_variable q') ] instance in
        (* A variable the major premise leaves undetermined, such as the
           tolerance of a limit, is settled by the side conditions: the one
           way of making each an assumption, as an introduction rule's
           premises settle theirs. The minors cannot choose it, since they
           are proved after the rule is applied. *)
        let chose = not (List.is_empty loose) in
        let instance, loose =
          if List.is_empty loose || not instantiate then (instance, loose)
          else
            let sides = match fst (strip_n_implications (List.length prems) (conclusion instance)) with
              | _ :: minors' -> List.concat (List.map2 (fun minor' shape -> if Option.is_none shape then [ minor' ] else []) minors' shapes)
              | [] -> Internal_error.violated "an elimination instance lost its major premise" in
            match determine ~step g loose sides with
            | Some found -> (at_witnesses loose found instance, [])
            | None -> (instance, loose) in
        let a' = if reduced then equality_modus_ponens (normalise_dictionaries_conversion dictionaries (conclusion a)) a else a in
        let major', minors' = match fst (strip_n_implications (List.length prems) (conclusion instance)) with
          | major' :: minors' -> (major', minors')
          | [] -> Internal_error.violated "an elimination instance lost its major premise" in
        let a' = if eta_equal major' (conclusion a') then eta_bridge major' a' else a' in
        if (not (alpha_equal major' (conclusion a'))) || not (List.is_empty loose) then None
        else
          match admit what g instance with
          | () ->
              (* The major premise is discharged by the assumption itself, and
                 that assumption leaves the subgoals: an elimination that kept
                 it could be applied to it again for ever. One used at a
                 single choice of the variables it leaves open is kept, since
                 it may be needed at another. *)
              let rest = if chose then g.asl else List.filter (fun (_, b) -> b != a) g.asl in
              let head = modus_ponens instance a' in
              let parts =
                List.map2
                  (fun minor' shape ->
                    match shape with
                    | None -> ({ g with asl = rest; w = minor' }, fun th -> th)
                    | Some (binders, antecedents) ->
                      let ys, body = strip_forall_n binders minor' in
                      let ys' =
                        List.rev
                          (fst
                             (List.fold_left
                                (fun (acc, used) y ->
                                  let y' = Tactics.readable_variant used y in
                                  (y' :: acc, y' :: used))
                                ([], avoid @ free_variables minor') ys))
                      in
                      let body = substitute (List.combine ys' (List.map to_variable ys)) body in
                      let asms, _ = strip_n_implications antecedents body in
                      ( {
                          ctx = context_union g.ctx (variable_set ys');
                          asl = List.rev_map (fun a -> ("", assumption a)) asms @ rest;
                          ambient = g.ambient;
                          w = g.w;
                          bound = g.bound;
                        },
                        fun th -> generalise_list ys' (List.fold_right discharge asms th) ))
                  minors' shapes
              in
              if Option.is_some trace then report trace "elim: %s on %s" (show (conclusion r.rule_thm)) (show (conclusion a));
              Some (List.map fst parts, fun ths -> List.fold_left modus_ponens head (List.map2 (fun (_, f) th -> f th) parts ths))
          | exception Refusal.Refused _ -> None)
  in
  on

let apply_elim ?(what = "erule") ?(dictionaries = no_dictionaries) ?(instantiate = true) ?(step = ignore) ?trace r : tactic =
 observed Proof_trace.Elim r @@ fun g ->
  match List.find_map (elim_on ~what ~dictionaries ~instantiate ~step ~trace r g) g.asl with
  | Some state -> state
  | None -> Refusal.refuse (what ^ ": the theorem's major premise matches no assumption")

let elim_alternatives ?(what = "erule") ?(dictionaries = no_dictionaries) ?(instantiate = true) ?(step = ignore) ?trace r g =
  let states () =
    match elim_on ~what ~dictionaries ~instantiate ~step ~trace r g with
    | on -> List.filter_map (fun a -> try on a with Refusal.Refused _ -> None) g.asl
    | exception Refusal.Refused _ -> [] in
  if Proof_trace.on () then (
    let stat = Proof_trace.attempt (Proof_trace.Theorem r.rule_thm) Proof_trace.Elim (fun () -> show (conclusion r.rule_thm)) ~fallback:Trace_printing.plain g.w in
    let states = states () in
    if not (List.is_empty states) then Proof_trace.used stat;
    states)
  else states ()

let apply ?dictionaries ?trace ?instantiate ?step r : tactic =
 fun g ->
  match r.rule_kind with
  | Introduction -> apply_intro ?dictionaries ?instantiate ?step r g
  | Elimination -> apply_elim ?dictionaries ?instantiate ?step ?trace r g
  | Splitting _ -> Refusal.refuse "rule: a split rule needs the term to split on"

(** {2 The single-rule tactics} *)

(* Explicit selection needs no discriminating index key. In particular a local
   continuation may conclude a fixed proposition. [apply_intro] still protects
   variables in the theorem's hypotheses and context while matching. *)
let introduction_tactic ?dictionaries ?step th =
  (* Positional and named fact instantiation beta-normalise their result.
     Compare a goal in the same normal form, retaining the conversion proof
     so the exported theorem still concludes the original proposition. *)
  then_ beta_tac (apply_intro ?dictionaries ?step (mk_intro ~indexed:false false (beta_rule th)))

(* Every way of reading the theorem as a rule is tried, from the whole
   statement to the consequent under all its premises: one connective serves
   as both a rule's premises and an implication it concludes, and a goal of
   the rule's own shape is proved by the rule, not by its consequent. The
   last reading is {!introduction_tactic}'s, and its failure is the one reported. *)
let rule_tactic ?dictionaries ?step th =
  let th = beta_rule th in
  let r = mk_intro ~indexed:false false th in
  let binders, body = strip_forall (conclusion th) in
  let premises = List.length (fst (strip_implications body)) in
  let readings =
    List.init (List.length binders) (fun count -> apply_intro_as ?dictionaries ?step (Binders count) r)
    @ List.init premises (fun count -> apply_intro_as ?dictionaries ?step (Premises count) r) in
  let rec attempt readings g = match readings with
    | [] -> apply_intro ?dictionaries ?step r g
    | reading :: rest -> (try reading g with Refusal.Refused _ -> attempt rest g) in
  (* A fact simplified by the theory's simpset writes an instance's
     operations as their reductions: [Zero] where the goal writes the
     natural [0]. Matching reads a recorded equation backwards only from
     the rule's side, so such a rule is tried again against the goal with
     its dictionaries reduced, as [assumption] compares a fact with the
     goal, and the proof is carried back to the goal as written. Where
     that fails too, the failure against the goal as written is reported. *)
  let reduced g = match dictionaries with
    | None -> None
    | Some dictionaries -> match reduced_goal dictionaries g.w with
      | w, Some eq -> Some ({ g with w }, eq)
      | _, None -> None in
  then_ beta_tac (fun g ->
      try attempt readings g with Refusal.Refused _ as failure ->
        match reduced g with
        | None -> raise failure
        | Some (g', eq) ->
            match attempt readings g' with
            | subgoals, justify -> subgoals, fun ths -> equality_modus_ponens (sym eq) (justify ths)
            | exception Refusal.Refused _ -> raise failure)

let conclude ?(dictionaries = no_dictionaries) rule g =
  let rule = beta_rule rule in
  let protected = free_variables_of_list (hypotheses rule) @ context rule in
  let vs, sth = specialise_all_variables (goal_frees g @ protected) (types_apart g rule) in
  let _, pat = strip_implications (conclusion sth) in
  let types = hypothesis_types rule in
  let matched =
    if is_higher_pattern protected pat then higher_match_opt ~fixed:types ~dictionaries protected pat g.w
    else term_match_opt ~fixed:types ~dictionaries protected pat g.w in
  match matched with
  | None -> Refusal.refuse "the rule's conclusion does not match the goal"
  | Some (tmi, tyi) ->
      let determined v = replaces tmi v in
      generalise_list (List.filter (fun v -> not (determined v)) (List.map (instantiate tyi) vs))
        (beta_rule (instantiate_substitution (tmi, tyi) sth))

let implicit_instance ?(dictionaries = no_dictionaries) ~implicit th g =
  let binders, _ = strip_forall (conclusion th) in
  let rec leading = function v :: rest when implicit v -> 1 + leading rest | _ -> 0 in
  let count = leading binders in
  let vs, sth = specialise_all_variables (goal_frees g) (types_apart g th) in
  let variables = List.filteri (fun i _ -> i < count) vs in
  let sth = generalise_list (List.filteri (fun i _ -> i >= count) vs) sth in
  let protected = List.filter (fun v -> not (List.exists (alpha_equal v) variables)) (free_variables (conclusion sth))
    @ free_variables_of_list (hypotheses th) @ context th in
  match term_match_opt ~fixed:(hypothesis_types th) ~dictionaries protected (conclusion sth) g.w with
  | None -> Refusal.refuse "the theorem's conclusion does not match the goal"
  | Some (tmi, tyi) ->
      let instance = instantiate_substitution (tmi, tyi) sth in
      (* As for a discharged premise, a match through the dictionaries is
         exact only once both sides have their dictionaries normalised. *)
      dictionaries_bridge dictionaries g.w instance

(* A fact carried to the premise of a rule instance that a match through
   the dictionaries gave. The match is exact only once both sides have their
   dictionaries normalised, so the fact is carried back to the premise as
   the rule states it, rather than the rule normalised, which would reduce
   the operations of every instance in it. The match may have settled a
   dictionary variable at an instance's dictionary, whose superclass
   coercions then reach the instance's context along routes the elaborator
   does not write: a rule at a weaker class, used at a stronger one through
   an instance, would leave its other premises at the weaker class's routes,
   and no assumption stated at the stronger class would meet them. The
   instance is therefore grounded, as {!Rewrite.match_mp} grounds one, so
   that what is left of the rule says what its goal and assumptions do. *)
let carried_to_premise dictionaries instance fact =
  let premise = fst (destruct_implication (conclusion instance)) in
  if alpha_equal premise (conclusion fact) then (instance, fact)
  else if eta_equal premise (conclusion fact) then (instance, eta_bridge premise fact)
  else
    let instance = conversion_rule (ground_dictionaries_conversion dictionaries) instance in
    (instance, dictionaries_bridge dictionaries (fst (destruct_implication (conclusion instance))) fact)

let discharge_closed ~dictionaries ~fixed rule fact =
  let rule = beta_rule rule in
  let protected = fixed @ free_variables_of_list (hypotheses rule) @ context rule in
  let avoid = protected @ context fact @ free_variables_of_list (hypotheses fact) @ free_variables (conclusion fact) in
  let vs, sth = specialise_all_variables avoid (types_apart_from (conclusion fact :: fixed) rule) in
  let premise, _ = match as_implication (conclusion sth) with Some shape -> shape | None -> Refusal.refuse "the rule has no premise left" in
  let types = hypothesis_types rule in
  let matched =
    if is_higher_pattern protected premise then higher_match_opt ~fixed:types ~dictionaries protected premise (conclusion fact)
    else term_match_opt ~fixed:types ~dictionaries protected premise (conclusion fact) in
  match matched with
  | None -> Refusal.refuse "the fact does not match the rule's premise"
  | Some (tmi, tyi) ->
      let instance = beta_rule (instantiate_substitution (tmi, tyi) sth) in
      let instance, fact = carried_to_premise dictionaries instance fact in
      let result = modus_ponens instance fact in
      let determined v = replaces tmi v in
      generalise_list (List.filter (fun v -> not (determined v)) (List.map (instantiate tyi) vs)) result

(* The premise and the fact unified, as Isabelle unifies a rule's premise
   with a fact whose schematic variables are its own: the outer universals
   of both, and the type variables of each that nothing ties, stand as
   metavariables, so that a universal fact meets a premise the goal has
   already settled, a fact at a type variable meets one at ℕ, and each side
   may settle a variable of the other. What the unifier leaves open is
   quantified again, the fact's beside the rule's. Given [count], only the
   fact's first [count] outer universals are opened, so that the rest meet
   a premise that is itself universal. *)
let discharge_unifying ?count ~dictionaries ~fixed rule fact =
  let rule = beta_rule rule in
  let fixed_types = List.concat_map (fun v -> type_variables (type_of v)) fixed in
  let open_types th =
    let tied = fixed_types @ hypothesis_types th
      @ List.concat_map (fun v -> type_variables (type_of v)) (context th @ free_variables (conclusion th)) in
    List.fold_left (fun acc ty ->
        if List.exists (type_equal ty) acc || List.exists (type_equal ty) tied then acc else acc @ [ty])
      [] (term_type_variables (conclusion th)) in
  let avoid = fixed @ context rule @ free_variables_of_list (hypotheses rule) @ free_variables (conclusion rule)
    @ context fact @ free_variables_of_list (hypotheses fact) @ free_variables (conclusion fact) in
  let rule_vars, rule' = specialise_all_variables avoid rule in
  let fact_vars, fact' =
    let variables, opened = specialise_all_variables (avoid @ rule_vars) fact in
    match count with
    | None -> (variables, opened)
    | Some count ->
        let variables = List.filteri (fun index _ -> index < count) variables in
        (variables, List.fold_left (fun th v -> specialise v th) fact variables) in
  let premise, _ = match as_implication (conclusion rule') with Some shape -> shape | None -> Refusal.refuse "the rule has no premise left" in
  let vars = rule_vars @ fact_vars in
  let env = Search.new_env (conclusion rule' :: conclusion fact' :: fixed) in
  let env, flexible = Search.flexible_types env (open_types rule @ open_types fact) in
  let vars' = List.map (instantiate flexible) vars in
  let env, metas =
    List.fold_left (fun (env, acc) v -> let env, m = Search.new_meta env [] (type_of v) in (env, acc @ [ m ])) (env, []) vars' in
  let open_term tm = substitute (List.combine metas (List.map to_variable vars')) (instantiate flexible tm) in
  match Search.unify ~patterns:false env (open_term premise) (open_term (conclusion fact')) with
  | None -> Refusal.refuse "the fact does not unify with the rule's premise"
  | Some env ->
      (* A type or a variable the unifier left open takes back the name it
         had, so that only what was settled changes. *)
      let back = List.map (fun (flexible, original) -> ((original : type_variable :> simple_type), to_type_variable flexible)) flexible in
      let tyi = List.map (fun (flexible, original) -> (substitute_types back (Search.resolve_type env flexible), original)) flexible in
      let named = List.map (instantiate tyi) vars in
      let reopened = List.concat (List.map2 (fun m v ->
          match instantiate back (Search.instantiate env m) with
          | Variable { var_name = name; _ } as open_ when name = fst (destruct_variable m) -> [ (v, to_variable open_) ]
          | Variable _ | Constant _ | Application _ | Abstraction _ -> []) metas named) in
      let value m = substitute reopened (instantiate back (Search.instantiate env m)) in
      let theta = List.filter (fun (t, v) -> not (alpha_equal t (var_term v))) (List.map2 (fun m v -> (value m, to_variable v)) metas named) in
      let close th = instantiate_theorem theta (instantiate_type_variables tyi th) in
      let rule' = close rule' and fact' = close fact' in
      let rule', fact' = carried_to_premise dictionaries rule' fact' in
      let result = modus_ponens rule' fact' in
      let kept = free_variables_of_list (hypotheses result) in
      let left v = List.exists (alpha_equal v) (free_variables (conclusion result)) || is_dictionary dictionaries v in
      generalise_list (List.filter (fun v -> not (replaces theta v)
                                  && left v && not (List.exists (alpha_equal v) kept)) named) result

(* The rule's first premise, its outer universals opened apart from the
   variables of [fixed] and of the fact. *)
let first_premise ~fixed rule fact =
  let _, sth = specialise_all_variables (fixed @ free_variables (conclusion rule) @ free_variables (conclusion fact)) rule in
  Option.map fst (as_implication (conclusion sth))

(* A fact's statement [body] read at a premise wherever the two have the
   same shape. At each leaf, the fact's type is read against the
   premise's there, settling the fact's own type variables, those nothing
   of it or of [fixed] ties. A tied type meets the same type, or a type
   variable of the premise, which the match after this reading settles: a
   rule's type variable that no earlier premise fixed, as the [σ] of a
   [tensor_price σ κ β] premise whose [κ] the fact's own [ι] is to take,
   stands apart from the fact's [σ] until the fact is matched. A leaf
   whose types meet in no such way settles nothing. [visit] collects from
   each leaf outside every binder, with the premise's term there. The
   instantiation is returned without the type variables it leaves as they
   are. *)
let read_at_premise ~fixed ?(visit = fun terms _ _ -> terms) fact body premise =
  let types_of vs = List.concat_map (fun v -> type_variables (type_of v)) vs in
  let tied = types_of fixed @ hypothesis_types fact @ types_of (context fact @ free_variables (conclusion fact)) in
  let own ty = not (List.exists (type_equal ty) tied) in
  let rec read theta law target = match law, target with
    | Type_variable _, _ when own law -> type_match_opt law target theta
    | Type_variable _, _ -> if type_equal law target || is_type_variable target then Some theta else None
    | Type_application (c, laws, _), Type_application (c', targets, _)
      when symbol_equal c c' && List.length laws = List.length targets ->
        List.fold_left2 (fun theta law target -> Option.bind theta (fun theta -> read theta law target))
          (Some theta) laws targets
    | Type_application _, _ -> None in
  let typed theta law target = Option.value ~default:theta (read theta (type_of law) (type_of target)) in
  let rec walk ~bound (theta, terms) (law : term) (target : term) = match law, target with
    | Application (f, x, _), Application (g, y, _) -> walk ~bound (walk ~bound (theta, terms) f g) x y
    | Abstraction (v, b, _), Abstraction (w, c, _) ->
        walk ~bound:true (walk ~bound (theta, terms) (var_term v) (var_term w)) b c
    | (Variable _ | Constant _ | Application _ | Abstraction _), _ ->
        (typed theta law target, if bound then terms else visit terms law target) in
  let theta, terms = walk ~bound:false ([], []) body premise in
  List.filter (fun (ty, v) -> not (type_equal ty (v : type_variable :> simple_type))) theta, terms

(* A class law at the types and terms the premise gives it, with its
   dictionaries resolved there, as instantiating it at those terms would
   resolve them ([of z]): a law of fields meeting a premise at [complex α]
   over a complete ordered field [c] is wanted at [field (complex α)] built
   over [c]. Matching cannot find that dictionary, since the premise's is of
   another class, built by applying instances to [c], and unifying does not
   read dictionaries. The law and the premise are read together wherever
   they have the same shape: at each leaf, the law's own type variables,
   those nothing of it or the proof ties, take the premise's types, and an
   outer universal of the law outside every binder takes the premise's term
   there. [None] when no dictionary of the law resolves. *)
let resolved_at_premise ~dictionaries ~fixed rule fact =
  let outer, body = strip_forall (conclusion fact) in
  if not (List.exists (is_dictionary dictionaries) outer) then None
  else
    match first_premise ~fixed rule fact with
    | None -> None
    | Some premise ->
        let parameter v = List.exists (alpha_equal v) outer && not (is_dictionary dictionaries v) in
        let visit terms law target =
          if not (parameter law) || List.exists (fun (v, _) -> alpha_equal v law) terms then terms
          else (law, target) :: terms in
        let theta, terms = read_at_premise ~fixed ~visit fact body premise in
        let fact = instantiate_type_variables theta fact in
        let scope = List.filter_map (function
            | Variable { var_name; var_ty; _ } -> Some (var_name, var_ty)
            | Constant _ | Application _ | Abstraction _ -> None) fixed in
        let avoid = fixed @ free_variables (conclusion fact) @ List.concat_map (fun (_, t) -> free_variables t) terms in
        let variables, opened = specialise_all_variables avoid fact in
        (* The opened variables are the outer universals, in order. *)
        let chosen = List.concat (List.map2 (fun written v ->
            if is_dictionary dictionaries v then
              Option.to_list (Option.map (fun d -> (d, to_variable v)) (resolve_dictionary dictionaries ~scope (type_of v)))
            else
              match List.find_opt (fun (w, _) -> alpha_equal w written) terms with
              | Some (_, t) when type_equal (type_of t) (type_of v) -> [ (t, to_variable v) ]
              | Some _ | None -> []) outer variables) in
        if not (List.exists (fun (_, v) -> is_dictionary dictionaries (var_term v)) chosen) then None
        else
          let instance = conversion_rule (canonical_dictionaries_conversion dictionaries) (instantiate_theorem chosen opened) in
          Some (generalise_list (List.filter (fun v -> not (replaces chosen v)) variables) instance)

(* A fact that does not match the premise as it stands, such as a
   class-generic law quantifying its dictionary, meets it with its own outer
   universals as variables; those the match leaves in the result are
   quantified again, beside the rule's, so that the goal settles them as it
   settles the rule's own, its type variables included. A dictionary the
   premise took in is quantified again too, though nothing mentions it any
   more: left in the context it would hold its class's type fixed, which
   the facts after it or the goal may yet have to settle. The fact's own
   type variables, those no assumption or free variable of it ties, are
   first renamed apart from the goal's and the rule's: a polymorphic law
   stated at α is not about the goal's α, and leaves the type it fills to
   the facts after it. A type variable the rule itself ties, by a free
   variable an earlier fact or an instantiation gave it, is kept: the rule
   is then about that type, and a fact at it, as a base case stated without
   a free variable of the type, meets it there whether or not it is
   polymorphic. A dictionary does not tie its type so: the goal's class
   constraint on α is not a fact about α that a polymorphic law at its own
   α could share, and a local fact using the class at the goal's α carries
   that dictionary itself, which keeps its type. *)
let discharge_premise ?(dictionaries = no_dictionaries) ~fixed rule fact =
  (* Applying the fact imports its whole context and assumptions. Keep the
     rule's independent type variables apart from those dependencies too,
     even when the premise itself does not mention them. *)
  let rule = types_apart_from (conclusion fact :: hypotheses fact @ context fact @ fixed) rule in
  let ties v = not (is_dictionary dictionaries v) in
  let shared = hypothesis_types rule
    @ List.concat_map (fun v -> type_variables (type_of v)) (List.filter ties (context rule @ free_variables (conclusion rule))) in
  let rec discharge ?(resolving = true) fact =
    try discharge_unresolved fact with
    | Refusal.Refused _ as failure when resolving ->
        (* Taken as [of …] takes it, the law meets the premise as such an
           instance does where it is supplied. A dictionary resolved
           through an instance with a context, as a complete ordered field
           [c] is Archimedean by [i c], reaches its ancestors' operations
           through that instance's superclass projections, where the
           premise reaches them along [c]'s own routes: matching compares
           two dictionaries by the root they are coerced from, and [i c] is
           not [c]. The instance's superclass equations take the one route
           to the other, so the law is grounded by them, as a rule settled
           at such an instance is, when it meets the premise only so. *)
        let meet resolved =
          try match_mp ~dictionaries rule resolved with Refusal.Refused _ ->
            discharge ~resolving:false resolved in
        match resolved_at_premise ~dictionaries ~fixed rule fact with
        | Some resolved ->
            (try meet resolved with Refusal.Refused _ ->
             let grounded = conversion_rule (ground_dictionaries_conversion dictionaries) resolved in
             if alpha_equal (conclusion grounded) (conclusion resolved) then raise failure
             else try meet grounded with Refusal.Refused _ -> raise failure)
        | None -> raise failure
  and discharge_unresolved fact =
    try discharge_closed ~dictionaries ~fixed rule fact with
    | Refusal.Refused _ as failure ->
        (* The fact's outer universals, the first [count] of them, as
           variables. *)
        let specialised count =
          let variables, _ = specialise_all_variables (fixed @ free_variables (conclusion rule)) fact in
          let variables = List.filteri (fun index _ -> index < count) variables in
          let fact' = List.fold_left (fun th v -> specialise v th) fact variables in
          let result = discharge_closed ~dictionaries ~fixed rule fact' in
          let kept = free_variables_of_list (hypotheses result) in
          let left v = List.exists (alpha_equal v) (free_variables (conclusion result)) || is_dictionary dictionaries v in
          generalise_list (List.filter (fun v -> left v && not (List.exists (alpha_equal v) kept)) variables) result in
        let outer, _ = strip_forall (conclusion fact) in
        try if outer = [] then raise failure else specialised (List.length outer) with Refusal.Refused _ ->
        try discharge_unifying ~dictionaries ~fixed rule fact with Refusal.Refused _ ->
          (* A premise that is itself universal is met by the fact's inner
             universals, the outer ones being variables: a fact a proof
             exported with its [for] variables quantified outside, as
             [∀N p. p ∈ primes_through N ⇒ …], meets [∀i. i ∈ xs ⇒ …] at
             [xs] the primes through [N]. The fewest outer universals that
             let it meet the premise are taken as variables. They are
             unified when matching cannot settle them: a class law's
             dictionary, quantified outside [∀psi phi. …], is the premise's
             own dictionary, which the goal has fixed. *)
          let rec fewer count =
            if count >= List.length outer then raise failure
            else
              try specialised count with Refusal.Refused _ ->
              try discharge_unifying ~count ~dictionaries ~fixed rule fact with Refusal.Refused _ -> fewer (count + 1) in
          fewer 1 in
  (* A fact at a type variable of its own, as one a proof noted from a
     generic lemma is, meets a premise at another type only by
     unification, and unifying does not read dictionaries: written along
     another route to a dictionary's ancestor than the premise, two routes
     the coherence laws equate, it is refused there although matching
     would join the routes. It is taken at the types the premise gives its
     own type variables, as an explicit [where] would take it, and matched
     through the dictionaries then. [None] when the premise settles none
     of them. *)
  let at_premise_types fact =
    match first_premise ~fixed rule fact with
    | None -> None
    | Some premise ->
        match fst (read_at_premise ~fixed fact (snd (strip_forall (conclusion fact))) premise) with
        | [] -> None
        | theta -> Some (instantiate_type_variables theta fact) in
  let kept = types_apart_from ~shared (conclusion rule :: hypotheses rule @ fixed) fact in
  try discharge kept with
  | Refusal.Refused _ as failure ->
      (* A polymorphic law at its own α, such as [s ⊆ s], is kept at α when
         the rule ties a type variable of that name, and meets the rule
         only where the rule is about α itself. Where the rule has α inside
         a larger type, as [set (α × β)] is, the law is tried again with its
         α renamed apart, for the unifier to fill. *)
      let apart = types_apart_from (conclusion rule :: hypotheses rule @ fixed) fact in
      try if apart == kept then raise failure else discharge apart with Refusal.Refused _ ->
      match at_premise_types kept with
      | Some typed -> (try discharge typed with Refusal.Refused _ -> raise failure)
      | None -> raise failure

let elimination_tactic ?dictionaries ?step ?trace th = apply_elim ?dictionaries ?step ?trace (mk_elim false th)
let destruct_tactic ?dictionaries ?step ?trace th = apply_elim ~what:"drule" ?dictionaries ?step ?trace (mk_elim false (dest_to_elim th))

let split_tactic th s : tactic = conv_tac (Simp.split_conversion th s)

let cases_tactic rules s : tactic =
 fun g ->
  (* A bucket is keyed by the head of the type, so a rule in it may still
     split another instance of that head. *)
  let fits = function
    | {rule_kind = Splitting split; _} ->
        (match type_match_opt (Simp.split_type split) (type_of s) [] with
         | Some _ -> Some split
         | None -> None)
    | {rule_kind = Introduction | Elimination; _} -> Internal_error.violated "a split bucket holds a rule that does not split" in
  match List.find_map fits (bucket rules.rs_splits (type_key (type_of s))) with
  | None -> Refusal.refuse "cases: no split rule for the type of the term"
  | Some split -> conv_tac (Simp.apply_split split s) g

(** {2 The excluded middle as a split rule} *)

let lem_split =
  let d = make_variable ("d", prop_type) in
  let cases =
    generalise d
      (disj_cases (Schemas.lem d)
         (left_disjunction (to_equals_truth (assumption d)) (make_equation (d, falsity_term)))
         (right_disjunction (make_equation (d, truth_term)) (to_equals_falsity (assumption (make_negation d)))))
  in
  Simp.mk_split cases

let beyond left right =
  if left == right then {sets = Keys.empty; heads = []} else
  let sets = Keys.filter_map (fun key rules ->
      let rest = match Keys.find_opt key right.sets with Some known -> Bucket.diff rules known | None -> rules in
      if Bucket.is_empty rest then None else Some rest) left.sets in
  { sets; heads = List.filter (fun key -> Keys.mem key sets) left.heads }

let joined left right = Keys.union (fun _ a b -> Some (Bucket.union a b)) left right

let same_registrations left right =
  let same = List.equal (fun a b -> Syntax.compare_thm a b = 0) in
  same (intro_rules left) (intro_rules right) && same (elim_rules left) (elim_rules right)
  && same (split_rules left) (split_rules right) && same (rules left) (rules right)
  && same (Dictionary_matching.dictionary_equations left.rs_dictionaries)
    (Dictionary_matching.dictionary_equations right.rs_dictionaries)

let difference left right = {
  rs_intros = beyond left.rs_intros right.rs_intros;
  rs_elims = beyond left.rs_elims right.rs_elims;
  rs_splits = beyond left.rs_splits right.rs_splits;
  rs_dictionaries = difference_dictionaries left.rs_dictionaries right.rs_dictionaries;
}

(* The join of [rulesets]. With [previous], [(before, joined)] where
   [joined] is the join of [before] with the same rule sets after the
   first, a part the first shares physically with [before] is [joined]'s,
   which is what joining it again would give. *)
let join ?previous rulesets =
  let every part =
    match previous, rulesets with
    | Some (before, joined), first :: _ when part first == part before -> part joined
    | _ ->
        let sets = List.fold_left (fun sets rs -> joined sets (part rs).sets) Keys.empty rulesets in
        { sets; heads = List.map fst (Keys.bindings sets) } in {
  rs_intros = every (fun rs -> rs.rs_intros);
  rs_elims = every (fun rs -> rs.rs_elims);
  rs_splits = every (fun rs -> rs.rs_splits);
  rs_dictionaries = merge_dictionaries (List.map (fun rs -> rs.rs_dictionaries) rulesets);
}

let merge rulesets = join rulesets

let rejoin ~before ~joined ruleset other =
  if ruleset == before then joined else join ~previous:(before, joined) [ruleset; other]

let disagreement left right =
  let same_buckets left right =
    List.equal String.equal left.heads right.heads
    && List.equal (fun (key, set) (key', set') -> String.equal key key' && List.equal ( == ) (Bucket.elements set) (Bucket.elements set'))
         (Keys.bindings left.sets) (Keys.bindings right.sets) in
  List.find_map (fun (part, same) -> if same then None else Some part) [
    "introduction rules", same_buckets left.rs_intros right.rs_intros;
    "elimination rules", same_buckets left.rs_elims right.rs_elims;
    "split rules", same_buckets left.rs_splits right.rs_splits;
    "dictionaries", same_dictionaries left.rs_dictionaries right.rs_dictionaries;
  ]
