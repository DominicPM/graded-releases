[@@@warning "+4"]

(** Backward chaining with unification over supplied hint rules; see the
    interface for the strategy. *)

open Kernel
open Syntax
open Conversion
open Logic
open Search

let report control fmt = Printf.ksprintf (Search_control.report control ~engine:"backchain") fmt

let show tm = Trace_printing.term tm

(** How a proof of an obligation is built once the search is over: from the
    final substitution and the theorems of the residual obligations, indexed
    in the order they were left. *)
type builder = env -> (int -> thm) -> thm

(** The search so far. Every step is functional, so abandoning a failed
    attempt leaves nothing behind. [residuals] are newest first. *)
type state = { env : env; residuals : term list; count : int }

(** A hint rule: the fact it came from, its statement, and the name of the
    constant heading its conclusion, where it has one, so that a goal is
    resolved only against rules that could meet it. *)
type rule = { origin : fact; head_constant : string; shape : string list }

type context = {
  control : Search_control.t;
  assumptions : term list;
  rules : rule list;
  budget : int;
  path : term list;
      (** The obligations being solved, innermost first, as they stood when
          the rules for each were tried. *)
  stuck : (int * term) option ref;
      (** The deepest obligation that mentions an undetermined variable and
          could not be solved, with the depth it was met at. *)
}

(** The constants heading the arguments of a term, one level down, with the
    empty name where an argument has no constant at its head. Two terms can
    be unified only if their shapes agree wherever both name a constant. *)
let shape env tm =
  let _, arguments = strip_applications (Search.head env tm) in
  List.map (fun a -> head_name (Search.head env a)) arguments

let compatible rule_shape goal_shape =
  List.length rule_shape = List.length goal_shape
  && List.for_all2 (fun r g -> r = "" || g = "" || r = g) rule_shape goal_shape

(** The conclusion of a rule statement, past its quantifiers and premises. *)
let rec conclusion_of tm =
  (* Only a quantifier or an implication has a conclusion inside it. *)
  match[@warning "-4"] connective tm with
  | Forall (_, body) -> conclusion_of body
  | Imp (_, c) -> conclusion_of c
  | _ -> tm

(** Whether an obligation is the same as an earlier one, as it stood then,
    up to renaming the variables still undetermined in each, so that solving
    it inside the other can only repeat the search. The earlier obligation is
    read as it is, its variables being whatever was unknown when it was met. *)
let variant env goal =
  let goal = instantiate env goal in
  fun earlier ->
  let metas = ref [] and unknown = is_meta env in
  let paired table x y = match List.find_opt (fun (p, q) -> p = x || q = y) table with Some (p, q) -> Some (p = x && q = y) | None -> None in
  let rec same bound a b =
    (* Terms of different shapes are never the same. *)
    match[@warning "-4"] (a, b) with
    | Variable { var_name = x; var_ty = s; _ }, Variable { var_name = y; var_ty = t; _ } when type_equal s t -> (
        match paired bound x y with
        | Some answer -> answer
        | None when unknown a && unknown b -> (
            match paired !metas x y with
            | Some answer -> answer
            | None ->
                metas := (x, y) :: !metas;
                true)
        | None -> x = y)
    | Constant (c, s), Constant (d, t) -> symbol_equal c d && type_equal s t
    | Application (f, x, _), Application (g, y, _) -> same bound f g && same bound x y
    | Abstraction ({ var_name = x; var_ty = s; _ }, body, _), Abstraction ({ var_name = y; var_ty = t; _ }, other, _) ->
        type_equal s t && same ((x, y) :: bound) body other
    | _ -> false
  in
  same [] goal earlier

(** An obligation as the user can read it: the variables still undetermined
    are given plain names. *)
let readable env tm =
  let tm = instantiate env tm in
  let unknowns = List.filter (is_meta env) (free_variables tm) in
  substitute
    (List.mapi (fun i m -> (make_variable ("unknown" ^ string_of_int (i + 1), type_of m), to_variable m)) unknowns)
    tm

let ground env tm = not (List.exists (is_meta env) (free_variables (instantiate env tm)))

(** The leaves of a conjunction, and the conjunction rebuilt from their
    proofs. *)
let rec leaves tm = match as_conjunction tm with Some (a, b) -> leaves a @ leaves b | None -> [ tm ]

let rec rebuild tm proofs =
  (* Every other formula is a single leaf with a single proof. *)
  match[@warning "-4"] connective tm with
  | Conj (a, b) ->
      let rec take n l = if n = 0 then ([], l) else match l with x :: rest -> let l, r = take (n - 1) rest in (x :: l, r) | [] -> invalid_arg "backchain: conjunction" in
      let left, right = take (List.length (leaves a)) proofs in
      conj (rebuild a left) (rebuild b right)
  | _ -> (match proofs with proof :: _ -> proof | [] -> Internal_error.violated "a backchain conjunction lost a leaf proof")

(** Whether an obligation is an equation with an undetermined variable for
    a side, such as [?d = c] beside [f′(x) = ?d]: solving it only fixes the
    variable, and fixed first it would decide by unification alone what the
    other obligations should compute. *)
let flexible_equation env goal =
  match as_equation (head env goal) with
  | Some (l, r) -> is_meta env (head env l) || is_meta env (head env r)
  | None -> false

(** Solve one obligation: the state reached and how to prove it, or [None]
    if it cannot be solved yet. [depth] is how many more rules may be applied
    along this chain of premises. *)
let rec solve cx depth st goal : (state * builder) option =
  Search_control.step cx.control;
  let raw = instantiate st.env goal in
  let normal = Matching.beta_norm raw in
  match solve_normal cx depth st normal with
  | None -> None
  | Some (st, build) ->
      if normal == raw then Some (st, build)
      else Some (st, fun e res -> conform (instantiate e goal) (build e res))

and solve_normal cx depth st goal =
  let env = st.env in
  let from_assumption () =
    List.find_map
      (fun a ->
        Search_control.step cx.control;
        if equal env a goal then Some (st, fun e _ -> assumption (instantiate e goal))
        else
          match unify env a goal with
          | Some env -> Some ({ st with env }, fun e _ -> conform (instantiate e goal) (assumption (instantiate e a)))
          | None -> None)
      cx.assumptions
  in
  let decomposed () =
    (* Every other goal is left to the rules. *)
    match[@warning "-4"] connective (head env goal) with
    | Truth -> Some (st, fun _ _ -> truth)
    | Conj _ ->
        let parts = leaves goal in
        Option.map
          (fun (st, builders) -> (st, fun e res -> rebuild (instantiate e goal) (List.map (fun b -> b e res) builders)))
          (solve_all cx depth st parts)
    | Exists (v, body) ->
        let env, y = new_meta env [] (type_of v) in
        let body = substitute [ (y, to_variable v) ] body in
        Option.map
          (fun (st, build) -> (st, fun e res -> witnessed (instantiate e goal) (instantiate e y) (build e res)))
          (solve cx depth { st with env } body)
    | Eq (l, r) when not (type_equal (type_of l) prop_type) ->
        Option.map (fun env -> ({ st with env }, fun e _ -> conform (instantiate e goal) (reflexive (instantiate e l))))
          (unify env l r)
    | _ -> None
  in
  let by_rule () =
    if depth <= 0 || List.exists (variant env goal) cx.path then None
    else
      let goal_head = head_name goal in
      let goal_shape = shape env goal in
      let goal_metas = List.filter (is_meta env) (free_variables (instantiate env goal)) in
      let candidates =
        List.filter_map
          (fun rule ->
            if (rule.head_constant <> "" && goal_head <> "" && rule.head_constant <> goal_head)
               || (goal_head <> "" && rule.head_constant <> "" && not (compatible rule.shape goal_shape))
            then None
            else prepare cx st goal goal_metas rule)
          cx.rules
      in
      (* The rule that fixes the least beyond what the goal already mentions
         is tried first, so that an unknown the goal leaves open is not
         committed to a speculative shape while a rule that merely names it
         applies. *)
      let ordered = List.stable_sort (fun (_, a) (_, b) -> compare a b) candidates in
      List.find_map (fun (attempt, _) -> attempt depth) ordered
  in
  let solved =
    match from_assumption () with
    | Some _ as found -> found
    | None -> ( match decomposed () with Some _ as found -> found | None -> by_rule ())
  in
  match solved with
  | Some _ -> solved
  | None ->
      if ground env goal && not (is_exists goal) then begin
        let index = st.count in
        Some ({ st with residuals = goal :: st.residuals; count = index + 1 }, fun _ res -> res index)
      end
      else begin
        let reached = cx.budget - depth in
        (match !(cx.stuck) with
        | Some (best, _) when best >= reached -> ()
        | _ -> cx.stuck := Some (reached, readable env goal));
        None
      end

(** Unify a rule's conclusion with the goal. The attempt to solve its
    premises, which needs the depth, and the number of undetermined variables
    the unification adds to the goal beyond those it already mentioned. *)
and prepare cx st goal goal_metas rule =
  let env, statement = renew st.env rule.origin in
  let rec prefix env taken tm =
    match as_forall (head env tm) with Some (v, body) ->
        let env, y = new_meta env [] (type_of v) in
        prefix env (y :: taken) (substitute [ (y, to_variable v) ] body)
    | None -> (env, List.rev taken, tm)
  in
  let env, taken, body = prefix env [] statement in
  let rec premises tm acc =
    match as_implication (head env tm) with Some (a, c) -> premises c (a :: acc) | None -> (List.rev acc, head env tm)
  in
  let antecedents, concluded = premises body [] in
  match unify env concluded goal with
  | None -> None
  | Some env ->
      let added =
        List.length
          (List.filter
             (fun v -> is_meta env v && not (List.exists (fun m -> alpha_equal m v) goal_metas))
             (free_variables (instantiate env goal)))
      in
      let attempt depth =
        if Search_control.tracing cx.control then report cx.control "apply %s to %s" (show statement) (show (instantiate env goal));
        let inner = { cx with path = instantiate st.env goal :: cx.path } in
        match solve_all inner (depth - 1) { st with env } antecedents with
        | None -> None
        | Some (st, builders) ->
            Some
              ( st,
                fun e res ->
                  (* A pattern's solution leaves redexes in the kernel's
                     instance of the rule, where the instantiated
                     antecedents and goal have their reducts. *)
                  let theorem =
                    conform (instantiate e body)
                      (List.fold_left (fun th y -> specialise (instantiate e y) th) (assumption (instantiate e statement)) taken)
                  in
                  conform (instantiate e goal) (List.fold_left (fun th build -> modus_ponens th (build e res)) theorem builders) )
      in
      Some (attempt, added)

(** Solve a list of obligations, an unsolvable one waiting for the others
    to fix what it mentions, as long as one of them progresses. In each
    round the flexible equations come last, after the obligations that may
    fix their variables. *)
and solve_all cx depth st goals =
  let found = Array.make (List.length goals) None in
  let rec rounds st pending =
    let rigid, flexible = List.partition (fun (_, goal) -> not (flexible_equation st.env goal)) pending in
    let st, failed, progressed =
      List.fold_left
        (fun (st, failed, progressed) (index, goal) ->
          match solve cx depth st goal with
          | Some (st, build) ->
              found.(index) <- Some build;
              (st, failed, true)
          | None -> (st, (index, goal) :: failed, progressed))
        (st, [], false) (rigid @ flexible)
    in
    match failed with [] -> Some st | _ -> if progressed then rounds st (List.rev failed) else None
  in
  match rounds st (List.mapi (fun index goal -> (index, goal)) goals) with
  | None -> None
  | Some st ->
      let found_of = function Some build -> build | None -> Internal_error.violated "a backchain obligation has no proof" in
      Some (st, List.map found_of (Array.to_list found))

open Tactics

let backchain ?(depth = 1000) ?control ?(dictionaries = Dictionary_matching.no_dictionaries) ?inhabitant ths : tactic =
 fun original ->
  Mechanism_usage.(note_engine Backchaining);
  Proof_trace.span Proof_trace.Engine "backchain" ~detail:(fun () -> show original.w) @@ fun () ->
  if depth < 0 then invalid_arg "search depth must be nonnegative";
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  if Search_control.tracing control then report control "start (depth %d)" depth;
  Search_control.poll control;
  let ths, gl, restore = canonical_forms ~control dictionaries ths original in
  let ths, beyond = within_bound gl ths in
  let own = List.map snd gl.asl in
  let available = own @ ths in
  let env = new_env ((gl.w :: gl.ctx) @ List.map conclusion available) in
  let env, facts =
    List.fold_left
      (fun (env, acc) th ->
        let env, f = fact env th in
        (env, f :: acc))
      (env, []) available
  in
  let facts = List.rev facts in
  let own_facts = List.take (List.length own) facts in
  let supplied = List.drop (List.length own) facts in
  let rules =
    List.map (fun f -> { origin = f; head_constant = head_name (conclusion_of f.formula); shape = shape env (conclusion_of f.formula) }) supplied
  in
  let cx =
    { control; assumptions = List.map (fun f -> f.formula) own_facts; rules; budget = depth; path = []; stuck = ref None }
  in
  match solve cx depth { env; residuals = []; count = 0 } gl.w with
  | None ->
      no_proof "backchain" gl ~beyond
        (match !(cx.stuck) with
        | Some (_, obligation) -> "backchain: no rule or assumption solves " ^ show obligation
        | None -> "backchain: no proof found")
  | Some (st, build) ->
      let e = st.env in
      let residuals = List.rev_map (fun tm -> Matching.beta_norm (instantiate e tm)) st.residuals in
      if List.exists (fun tm -> not (ground e tm)) residuals then
        Refusal.refuse "backchain: a residual obligation mentions a witness nothing determined";
      (match residuals with
      | [ only ] when alpha_equal only gl.w ->
          Refusal.refuse
            (match !(cx.stuck) with
            | Some (_, obligation) -> "backchain: no rule or assumption applies to the goal; the nearest obligation, " ^ show obligation ^ ", has no solution"
            | None -> "backchain: no rule or assumption applies to the goal")
      | _ -> ());
      let placeholders = List.map assumption residuals in
      let inhabitant = Option.value inhabitant ~default:(context_inhabitant gl) in
      let ours v = List.exists (fun w -> alpha_equal v w) gl.ctx in
      let proof =
        reconstruct "backchain" (fun () ->
            let th = build e (fun i -> List.nth placeholders i) in
            inhabit e ~inhabitant ~ours (discharge_by_facts facts th))
      in
      if not (List.for_all ours (context proof)) then
        Refusal.refuse "backchain: a witness was left undetermined, and an empty type cannot supply one";
      let justify theorems =
        let th = List.fold_left2 (fun th placeholder real -> ignore placeholder; cut_hypothesis real th) proof placeholders theorems in
        snd (conclude "backchain" original (restore th)) []
      in
      (List.map (fun w -> { gl with w }) residuals, justify)
