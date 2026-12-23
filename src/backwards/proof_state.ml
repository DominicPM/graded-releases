[@@@warning "+4"]

(** Persistent proof states retain their original obligation and signature.
    Completion reconstructs a kernel theorem before validating that obligation. *)
type priority = Immediate | Deferred of int
(** Earlier presumptions precede later ones; splitting an obligation preserves
    its priority, so genuine ambiguity among its conjuncts remains an error. *)

type obligation = {
  goal : Tactics.goal;
  case : Proof_case.t option;
  (** Focusable branch metadata, carried only while the branch is one goal. *)
  scope : int option;
  (** The named case this obligation belongs to: the branch itself, the goals
      it splits into and the presumptions made inside it. Each named branch
      has its own scope, so a nested case analysis reusing a name is a
      different case. *)
  hidden : string list;
  (** Labels this obligation must not recover from the surrounding context. *)
  priority : priority;
}

(* Validated immutable fact-list tails are shared by successive context goals.
   The bounded cache belongs to one signature, so sharing it never grants a
   declaration admitted only by another signature. Hash buckets are bounded
   even when many labels and theorem conclusions are identical. *)
type facts = (string * Kernel.thm) list

type validation = {
  signature : Kernel.signature;
  lock : Mutex.t;
  tails : (int, facts list) Hashtbl.t;
  order : (int * facts) Queue.t;
}

let maximum_cached_tails = 16_384
let maximum_hash_bucket = 16

let validation signature =
  {signature; lock = Mutex.create (); tails = Hashtbl.create 128; order = Queue.create ()}

let fact_hash = function
  | [] -> 0
  | (label, th) :: _ -> Hashtbl.hash (label, Kernel.term_hash (Kernel.conclusion th))

let cached validation facts =
  let hash = fact_hash facts in
  Mutex.protect validation.lock (fun () ->
      List.exists (fun tail -> tail == facts) (Option.value ~default:[] (Hashtbl.find_opt validation.tails hash)))

let remember validation facts =
  let hash = fact_hash facts in
  Mutex.protect validation.lock (fun () ->
      let bucket = Option.value ~default:[] (Hashtbl.find_opt validation.tails hash) in
      if not (List.exists (fun tail -> tail == facts) bucket) then begin
        let bucket = facts :: List.filteri (fun i _ -> i < maximum_hash_bucket - 1) bucket in
        Hashtbl.replace validation.tails hash bucket;
        Queue.add (hash, facts) validation.order;
        if Queue.length validation.order > maximum_cached_tails then begin
          let old_hash, old = Queue.take validation.order in
          let bucket = Option.value ~default:[] (Hashtbl.find_opt validation.tails old_hash) in
          let remaining = List.filter (fun tail -> tail != old) bucket in
          if remaining = [] then Hashtbl.remove validation.tails old_hash
          else Hashtbl.replace validation.tails old_hash remaining
        end
      end)

type t = {
  signature : Kernel.signature;
  validation : validation;
  original : Tactics.goal;
  pending : obligation list;
  justify : Tactics.justification;
  next_deferred : int;
  next_scope : int;
}

let check_goal (validation : validation) (goal : Tactics.goal) =
  let signature = validation.signature in
  Work_budget.step ();
  let remember_all pending = List.iter (fun tail -> Work_budget.step (); remember validation tail) pending in
  let rec facts pending entries =
    Work_budget.step ();
    match entries with
    | [] -> remember_all pending; true
    | _ when cached validation entries -> remember_all pending; true
    | (_, th) :: rest ->
        if Admission.admits signature th then facts (entries :: pending) rest else false in
  if not (Kernel.Signature.admits_term signature goal.w)
     || not (List.for_all (fun tm -> Work_budget.step (); Kernel.Signature.admits_term signature tm) goal.ctx)
     || not (facts [] goal.asl)
     || not (facts [] goal.ambient) then
    Refusal.refuse "proof: goal refers to declarations outside its signature"

let start ?validation:provided signature goal =
  let validation = match provided with
    | None -> validation signature
    | Some (validation : validation) when validation.signature == signature -> validation
    | Some _ -> invalid_arg "proof: validation belongs to another signature" in
  check_goal validation goal;
  { signature; validation; original = goal; pending = [{goal; case = None; scope = None; hidden = []; priority = Immediate}];
    justify = Tactics.one_just; next_deferred = 0; next_scope = 0 }

let start_beside state =
  let signature = state.signature and validation = state.validation in
  fun goal -> start ~validation signature goal

let goals state = List.map (fun obligation -> Work_budget.step (); obligation.goal) state.pending

let cases state = List.map (fun obligation -> Work_budget.step (); Option.map (fun case -> case.Proof_case.name) obligation.case) state.pending

let deferred state = List.mapi (fun index obligation -> Work_budget.step (); match obligation.priority with
    | Deferred _ -> Some index | Immediate -> None) state.pending |> List.filter_map Fun.id

let refinement state = goals state, state.justify

(* The branches a rule names are new, and come first among the pending
   obligations. A name may repeat only over adjacent branches, a group whose
   members selection by name finds in turn; a name an older pending branch
   also has is shadowed until the new branches are done, since selection by
   name finds the first pending branch that has it. *)
let name_goals cases state =
  let length values = List.fold_left (fun count _ -> Work_budget.step (); count + 1) 0 values in
  let count = length cases in
  if count > length state.pending then Refusal.refuse "case metadata has more branches than the rule";
  let names = Hashtbl.create count in
  ignore (List.fold_left (fun previous case ->
      Work_budget.step ();
      let name = case.Proof_case.name in
      if previous <> Some name then begin
        if Hashtbl.mem names name then Refusal.refuse "the rule's case names must name adjacent branches when they repeat";
        Hashtbl.add names name ()
      end;
      Some name) None cases);
  let rec name_prefix scope named names pending = match names, pending with
    | [], rest -> List.rev_append named rest
    | case :: names, obligation :: rest ->
        Work_budget.step ();
        name_prefix (scope + 1) ({obligation with case = Some case; scope = Some scope} :: named) names rest
    | _ -> Refusal.refuse "case metadata has more branches than the rule" in
  {state with pending = name_prefix state.next_scope [] cases state.pending;
              next_scope = state.next_scope + count}

let named name obligation = match obligation.case with
  | Some case -> case.Proof_case.name = name
  | None -> false

let case name state =
  match List.find_opt (fun obligation -> Work_budget.step (); named name obligation) state.pending with
  | Some {case = Some case; _} -> case
  | _ -> Refusal.refuse ("no pending case named " ^ name)

let focus_index index state =
  let reorder xs =
    let rec select remaining before = function
      | [] -> Internal_error.violated "case focus selected an absent obligation"
      | selected :: rest when remaining = 0 -> selected :: List.rev_append before rest
      | item :: rest -> Work_budget.step (); select (remaining - 1) (item :: before) rest in
    select index [] xs in
  let pending, justify = state.pending, state.justify in
  let restore proofs =
    Work_budget.step ();
    match proofs with
    | [] -> Internal_error.violated "case reconstruction has no theorem"
    | selected :: rest ->
        let before = List.filteri (fun i _ -> Work_budget.step (); i < index) rest in
        let after = List.filteri (fun i _ -> Work_budget.step (); i >= index) rest in
        justify (before @ [selected] @ after) in
  {state with pending = reorder pending; justify = restore}

let focus name state =
  let rec find i = function
    | [] -> Refusal.refuse ("no pending case named " ^ name)
    | obligation :: rest ->
        Work_budget.step ();
        if named name obligation then i else find (i + 1) rest in
  focus_index (find 0 state.pending) state

let split_at count values =
  let rec split n prefix rest =
    if n = 0 then List.rev prefix, rest
    else match rest with
      | value :: tail -> Work_budget.step (); split (n - 1) (value :: prefix) tail
      | [] -> Internal_error.violated "a proof state's justification received too few theorems" in
  split count [] values

type unfinished =
  | Unsolved
  | Unjustified of { origin : Source.range option; reason : string }

(* A refinement's justification that refuses, raised out of the
   reconstruction so that {!finish} can say which refinement made it. *)
exception Refused_justification of Source.range option * string

let attributed origin step theorems =
  match step theorems with
  | theorem -> theorem
  | exception Refusal.Refused reason ->
      raise (Refused_justification (origin, reason))

let apply ?origin tactic state =
  match state.pending with
  | [] -> Refusal.refuse "proof: no remaining goals"
  | obligation :: rest ->
      let subgoals, step = tactic obligation.goal in
      let step = attributed origin step in
      List.iter (check_goal state.validation) subgoals;
      (* The reconstruction keeps the justification it extends, not the
         state, whose pending obligations it no longer needs. *)
      let justify = state.justify in
      let reconstruct theorems =
        Work_budget.step ();
        let mine, others = split_at (List.length subgoals) theorems in
        justify (step mine :: others) in
      let case = match subgoals with [_] -> obligation.case | _ -> None in
      let pending = List.map (fun goal -> {obligation with goal; case}) subgoals @ rest in
      {state with pending; justify = reconstruct}

let apply_all ?origin tactic state =
  let refinements = List.map (fun obligation ->
      Work_budget.step ();
      let goals, justify = tactic obligation.goal in
      let justify = attributed origin justify in
      List.iter (check_goal state.validation) goals;
      let case = match goals with [_] -> obligation.case | _ -> None in
      List.map (fun goal -> {obligation with goal; case}) goals,
      (List.length goals, justify)) state.pending in
  let pending = List.concat_map fst refinements and justify = state.justify in
  let reconstruct theorems =
    Work_budget.step ();
    let proofs, remaining = List.fold_left (fun (proofs, remaining) (_, (count, justify)) ->
        Work_budget.step ();
        let mine, rest = split_at count remaining in
        justify mine :: proofs, rest) ([], theorems) refinements in
    if remaining <> [] then Internal_error.violated "a proof state's justification received too many theorems";
    justify (List.rev proofs) in
  {state with pending; justify = reconstruct}

let defer ?origin ?(hidden = []) tactic state =
  match state.pending with
  | [] -> Refusal.refuse "proof: no remaining goal for a presumption"
  | obligation :: rest ->
      let subgoals, step = tactic obligation.goal in
      let step = attributed origin step in
      List.iter (check_goal state.validation) subgoals;
      match subgoals with
      | [main; deferred] ->
          (* A presumption made inside a case joins that case's obligations;
             one made outside every case waits after all of them. *)
          let rec within count = function
            | other :: rest when other.scope = obligation.scope -> Work_budget.step (); within (count + 1) rest
            | _ -> count in
          let position = if obligation.scope = None then
              List.fold_left (fun count _ -> Work_budget.step (); count + 1) 0 rest
            else within 0 rest in
          let before, after = split_at position rest in
          let delayed = {goal = deferred; case = None; scope = obligation.scope;
                         hidden = hidden @ obligation.hidden; priority = Deferred state.next_deferred} in
          let pending = {obligation with goal = main} :: before @ delayed :: after and justify = state.justify in
          let reconstruct proofs =
            Work_budget.step ();
            match proofs with
            | main :: remaining ->
                let before, remaining = split_at position remaining in
                (match remaining with
                 | proof :: after -> justify (step [main; proof] :: before @ after)
                 | [] -> Internal_error.violated "a presumption's justification received no deferred proof")
            | [] -> Internal_error.violated "a presumption's justification received no main proof" in
          {state with pending; justify = reconstruct; next_deferred = state.next_deferred + 1}
      | _ -> Internal_error.violated "a presumption's tactic produced other than a main and a deferred obligation"

let hidden state = match state.pending with obligation :: _ -> obligation.hidden | [] -> []

(* Goals are the same when nothing a proof could use tells them apart:
   their conclusions, variables, allowance, labelled assumptions and
   ambient facts. A theorem's context and grade matter as well as its
   conclusion and hypotheses; labels determine what later methods may cite. *)
let same a b = Tactics.compare_goal a b = 0

let rec same_goals a b =
  match a, b with
  | [], [] -> true
  | x :: xs, y :: ys -> Work_budget.step (); same x y && same_goals xs ys
  | _ -> false

exception Unmatched

let refine_unique ?origin alternatives state =
  let indexed = List.mapi (fun index obligation -> Work_budget.step (); index, obligation) state.pending in
  let candidates = match state.pending with
    | {scope = Some scope; _} :: _ -> List.filter (fun (_, obligation) -> Work_budget.step (); obligation.scope = Some scope) indexed
    | _ -> indexed in
  let candidates = List.stable_sort (fun (_, a) (_, b) -> Work_budget.step (); compare a.priority b.priority) candidates in
  let ambiguous () = Refusal.refuse "show matches more than one obligation; prove the combined claim or select a case explicitly" in
  (* Every match at the first priority that has one, in pending order. *)
  let rec choose selected = function
    | [] -> List.rev selected
    | (index, obligation) :: rest ->
        Work_budget.step ();
        match selected with
        | (first, _, _) :: _ when first.priority <> obligation.priority -> List.rev selected
        | _ ->
        match alternatives obligation.goal with
        | [] -> choose selected rest
        | refinement :: others ->
            (* Alternatives within one obligation that leave the same
               obligations, as closing either half of p ∧ p does, cannot be
               told apart; which is taken is immaterial. *)
            if not (List.for_all (fun (goals, _) -> Work_budget.step (); same_goals (fst refinement) goals) others) then ambiguous ();
            choose ((obligation, index, refinement) :: selected) rest in
  match choose [] candidates with
  | [] when state.pending = [] -> Refusal.refuse "there is nothing left to show: every obligation has been discharged"
  | [] -> raise Unmatched
  | (first, index, refinement) :: others ->
      (* Obligations that are alpha-equivalent, as the two halves of p ∧ p
         are, cannot be told apart, so which is discharged is immaterial. *)
      if not (List.for_all (fun (other, _, _) -> Work_budget.step (); same first.goal other.goal) others) then ambiguous ();
      apply ?origin (fun _ -> refinement) (focus_index index state)

let finish state =
  match state.pending with
  | _ :: _ -> Error Unsolved
  | [] ->
      match state.justify [] with
      | exception Refused_justification (origin, reason) -> Error (Unjustified {origin; reason})
      | theorem ->
          match Tactics.finalisation_failure state.original theorem with
          | Some failure -> Error (Unjustified {origin = None; reason = Tactics.explain_finalisation_failure failure})
          | None when not (Kernel.Signature.admits state.signature theorem) ->
              Error (Unjustified {origin = None; reason = "proof: theorem requires declarations outside the original signature"})
          | None -> Ok theorem

let unsolved = "proof: unsolved goals"

let theorem state =
  match finish state with
  | Ok theorem -> theorem
  | Error Unsolved -> Refusal.refuse unsolved
  | Error (Unjustified {reason; _}) -> Refusal.refuse reason

let accept_certificate state ~operation certificate =
  state |> apply (Tactics.accept_as operation certificate) |> theorem

let certify signature goal ~operation theorem =
  accept_certificate (start signature goal) ~operation theorem

type certificate_failure = Foreign_declarations | Excessive_support | Invalid_result of Tactics.finalisation_failure

let explain_certificate_failure = function
  | Foreign_declarations -> "proof: theorem requires declarations outside the receiving signature"
  | Excessive_support -> "proof: theorem support exceeds the goal's grade"
  | Invalid_result failure -> Tactics.explain_finalisation_failure failure

let try_certify signature goal ~operation theorem =
  (* Validate the real goal before considering any optional certificate. Do
     not turn an invalid owner input or an ancestor callback fault into a miss. *)
  let state = start signature goal in
  if not (Kernel.Signature.admits signature theorem) then Error Foreign_declarations
  else if not (World.leq (Tactics.support theorem) goal.Tactics.bound) then Error Excessive_support
  else match Tactics.finalisation_failure goal theorem with
    | Some failure -> Error (Invalid_result failure)
    | None -> Ok (accept_certificate state ~operation theorem)
