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

(* Pending obligations and the theorems that reconstruct them are lists whose
   length is in their type, so that every refinement which replaces, reorders
   or defers obligations rearranges their theorems alike, and a
   reconstruction can receive neither too few theorems nor too many. *)
module Counted = struct
  type zero = |
  type 'n succ = |

  type (_, _) t =
    | [] : ('a, zero) t
    | ( :: ) : 'a * ('a, 'n) t -> ('a, 'n succ) t

  (* [(m, n, k) sum] witnesses that [m + n = k]. *)
  type (_, _, _) sum =
    | Zero : (zero, 'n, 'n) sum
    | Succ : ('m, 'n, 'k) sum -> ('m succ, 'n, 'k succ) sum

  (* [(n, m) removal] takes one member from a list of length [n], leaving [m]. *)
  type (_, _) removal =
    | Here : ('n succ, 'n) removal
    | There : ('n, 'm) removal -> ('n succ, 'm succ) removal

  type 'a any = Any : ('a, 'n) t -> 'a any

  type ('a, 'm, 'n) appended = Appended : ('m, 'n, 'k) sum * ('a, 'k) t -> ('a, 'm, 'n) appended

  type ('a, 'k) parted = Parted : ('m, 'n, 'k) sum * ('a, 'm) t * ('a, 'n) t -> ('a, 'k) parted

  type 'n position = Position : ('n, 'm) removal -> 'n position

  let rec of_list : 'a list -> 'a any = function
    | List.[] -> Any []
    | List.(value :: values) -> let Any rest = of_list values in Any (value :: rest)

  let rec to_list : type n. ('a, n) t -> 'a list = function
    | [] -> List.[]
    | value :: rest -> List.(value :: to_list rest)

  let rec map : type n. ('a -> 'b) -> ('a, n) t -> ('b, n) t = fun f -> function
    | [] -> []
    | value :: rest -> Work_budget.step (); let value = f value in value :: map f rest

  let rec append : type m n. ('a, m) t -> ('a, n) t -> ('a, m, n) appended = fun front back ->
    match front with
    | [] -> Appended (Zero, back)
    | value :: rest -> let Appended (sum, joined) = append rest back in Appended (Succ sum, value :: joined)

  let rec split : type m n k. (m, n, k) sum -> ('a, k) t -> ('a, m) t * ('a, n) t = fun sum values ->
    match sum, values with
    | Zero, values -> [], values
    | Succ sum, value :: rest -> Work_budget.step (); let front, back = split sum rest in value :: front, back

  let rec join : type m n k. (m, n, k) sum -> ('a, m) t -> ('a, n) t -> ('a, k) t = fun sum front back ->
    match sum, front with
    | Zero, [] -> back
    | Succ sum, value :: rest -> value :: join sum rest back

  (* The longest prefix whose members satisfy [wanted], and the rest. *)
  let rec prefix : type k. ('a -> bool) -> ('a, k) t -> ('a, k) parted = fun wanted values ->
    match values with
    | value :: rest when wanted value ->
        Work_budget.step ();
        let Parted (sum, front, back) = prefix wanted rest in
        Parted (Succ sum, value :: front, back)
    | [] | _ :: _ -> Parted (Zero, [], values)

  let rec take : type n m. (n, m) removal -> ('a, n) t -> 'a * ('a, m) t = fun removal values ->
    match removal, values with
    | Here, value :: rest -> value, rest
    | There removal, value :: rest -> Work_budget.step (); let taken, others = take removal rest in taken, value :: others

  let rec put : type n m. (n, m) removal -> 'a -> ('a, m) t -> ('a, n) t = fun removal taken values ->
    match removal, values with
    | Here, values -> taken :: values
    | There removal, value :: rest -> Work_budget.step (); value :: put removal taken rest

  (* The first position whose member satisfies [wanted]. *)
  let rec find : type n. ('a -> bool) -> ('a, n) t -> n position option = fun wanted -> function
    | [] -> None
    | value :: rest ->
        Work_budget.step ();
        if wanted value then Some (Position Here)
        else Option.map (fun (Position removal) -> Position (There removal)) (find wanted rest)

  (* Each member with its position, built only for the members asked. *)
  let positions : type n. ('a, n) t -> ((unit -> n position) * 'a) list = fun values ->
    let rec go : type m. (m position -> n position) -> ('a, m) t -> ((unit -> n position) * 'a) list =
      fun outer -> function
        | [] -> List.[]
        | value :: rest ->
            Work_budget.step ();
            List.(((fun () -> outer (Position Here)), value)
                  :: go (fun (Position removal) -> outer (Position (There removal))) rest) in
    go Fun.id values
end

type 'n state = {
  signature : Kernel.signature;
  validation : validation;
  original : Tactics.goal;
  pending : (obligation, 'n) Counted.t;
  justify : (Kernel.thm, 'n) Counted.t -> Kernel.thm;
  next_deferred : int;
  next_scope : int;
}

type t = State : 'n state -> t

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
  State { signature; validation; original = goal;
          pending = Counted.[{goal; case = None; scope = None; hidden = []; priority = Immediate}];
          justify = (fun Counted.[theorem] -> theorem); next_deferred = 0; next_scope = 0 }

let start_beside (State state) =
  let signature = state.signature and validation = state.validation in
  fun goal -> start ~validation signature goal

let goals (State state) = Counted.to_list (Counted.map (fun obligation -> obligation.goal) state.pending)

let cases (State state) =
  Counted.to_list (Counted.map (fun obligation -> Option.map (fun case -> case.Proof_case.name) obligation.case) state.pending)

let deferred (State state) = List.mapi (fun index obligation -> Work_budget.step (); match obligation.priority with
    | Deferred _ -> Some index | Immediate -> None) (Counted.to_list state.pending) |> List.filter_map Fun.id

(* The pending goals and their reconstruction, for a caller holding them as
   lists, which must give the reconstruction one theorem for each goal. *)
let refinement (State state) =
  let rec counted : type n. (obligation, n) Counted.t -> Kernel.thm list -> (Kernel.thm, n) Counted.t =
    fun pending theorems -> match pending, theorems with
      | Counted.[], [] -> Counted.[]
      | Counted.(_ :: pending), theorem :: theorems -> Counted.(theorem :: counted pending theorems)
      | Counted.[], _ :: _ | Counted.(_ :: _), [] ->
          Internal_error.violated "a proof state's reconstruction received another number of theorems than its goals" in
  goals (State state), fun theorems -> state.justify (counted state.pending theorems)

(* The branches a rule names are new, and come first among the pending
   obligations. A name may repeat only over adjacent branches, a group whose
   members selection by name finds in turn; a name an older pending branch
   also has is shadowed until the new branches are done, since selection by
   name finds the first pending branch that has it. *)
let name_goals cases (State state) =
  let length values = List.fold_left (fun count _ -> Work_budget.step (); count + 1) 0 values in
  let count = length cases in
  if count > length (Counted.to_list state.pending) then Refusal.refuse "case metadata has more branches than the rule";
  let names = Hashtbl.create count in
  ignore (List.fold_left (fun previous case ->
      Work_budget.step ();
      let name = case.Proof_case.name in
      if previous <> Some name then begin
        if Hashtbl.mem names name then Refusal.refuse "the rule's case names must name adjacent branches when they repeat";
        Hashtbl.add names name ()
      end;
      Some name) None cases);
  let rec name_prefix : type n. int -> Proof_case.t list -> (obligation, n) Counted.t -> (obligation, n) Counted.t =
    fun scope names pending -> match names, pending with
      | [], rest -> rest
      | case :: names, Counted.(obligation :: rest) ->
          Work_budget.step ();
          Counted.({obligation with case = Some case; scope = Some scope} :: name_prefix (scope + 1) names rest)
      | _ :: _, Counted.[] -> Refusal.refuse "case metadata has more branches than the rule" in
  State {state with pending = name_prefix state.next_scope cases state.pending;
                    next_scope = state.next_scope + count}

let named name obligation = match obligation.case with
  | Some case -> case.Proof_case.name = name
  | None -> false

let case name (State state) =
  match List.find_opt (fun obligation -> Work_budget.step (); named name obligation) (Counted.to_list state.pending) with
  | Some {case = Some case; _} -> case
  | _ -> Refusal.refuse ("no pending case named " ^ name)

(* Bring the obligation at a position to the front, and its theorem back to
   that position in the reconstruction. *)
let focus_position (type n) (state : n state) (Counted.Position removal : n Counted.position) =
  let selected, others = Counted.take removal state.pending and justify = state.justify in
  let restore Counted.(theorem :: theorems) = Work_budget.step (); justify (Counted.put removal theorem theorems) in
  State {state with pending = Counted.(selected :: others); justify = restore}

let focus name (State state) =
  match Counted.find (named name) state.pending with
  | Some position -> focus_position state position
  | None -> Refusal.refuse ("no pending case named " ^ name)

type unfinished =
  | Unsolved
  | Unjustified of { origin : Source.range option; reason : string }

(* A refinement's justification that refuses, raised out of the
   reconstruction so that {!finish} can say which refinement made it. *)
exception Refused_justification of Source.range option * string

let attributed origin step theorems =
  match step theorems with
  | theorem -> theorem
  | exception Refusal.Refused {reason; _} ->
      raise (Refused_justification (origin, reason))

(* The obligations a refinement of one obligation leaves, counted. *)
let refined obligation subgoals =
  let case = match subgoals with [_] -> obligation.case | _ -> None in
  Counted.of_list (List.map (fun goal -> {obligation with goal; case}) subgoals)

let apply ?origin tactic (State state) =
  match state.pending with
  | Counted.[] -> Refusal.refuse "proof: no remaining goals"
  | Counted.(obligation :: rest) ->
      let subgoals, step = tactic obligation.goal in
      let step = attributed origin step in
      List.iter (check_goal state.validation) subgoals;
      let Counted.Any subgoals = refined obligation subgoals in
      let Counted.Appended (sum, pending) = Counted.append subgoals rest in
      (* The reconstruction keeps the justification it extends, not the
         state, whose pending obligations it no longer needs. *)
      let justify = state.justify in
      let reconstruct theorems =
        Work_budget.step ();
        let mine, others = Counted.split sum theorems in
        justify Counted.(step (Counted.to_list mine) :: others) in
      State {state with pending; justify = reconstruct}

(* Obligations refined, and the reconstruction of the original ones' theorems
   from theirs. *)
type 'n refinements =
  | Refinements : (obligation, 'k) Counted.t * ((Kernel.thm, 'k) Counted.t -> (Kernel.thm, 'n) Counted.t) -> 'n refinements

let apply_all ?origin tactic (State state) =
  let rec refine : type n. (obligation, n) Counted.t -> n refinements = function
    | Counted.[] -> Refinements (Counted.[], fun Counted.[] -> Counted.[])
    | Counted.(obligation :: rest) ->
        Work_budget.step ();
        let goals, justify = tactic obligation.goal in
        let justify = attributed origin justify in
        List.iter (check_goal state.validation) goals;
        let Counted.Any goals = refined obligation goals in
        let Refinements (later, reconstruct_later) = refine rest in
        let Counted.Appended (sum, pending) = Counted.append goals later in
        Refinements (pending, fun theorems ->
            Work_budget.step ();
            let mine, others = Counted.split sum theorems in
            let proof = justify (Counted.to_list mine) in
            Counted.(proof :: reconstruct_later others)) in
  let Refinements (pending, reconstruct) = refine state.pending in
  let justify = state.justify in
  State {state with pending; justify = (fun theorems -> Work_budget.step (); justify (reconstruct theorems))}

let defer ?origin ?(hidden = []) tactic (State state) =
  match state.pending with
  | Counted.[] -> Refusal.refuse "proof: no remaining goal for a presumption"
  | Counted.(obligation :: rest) ->
      let subgoals, step = tactic obligation.goal in
      let step = attributed origin step in
      List.iter (check_goal state.validation) subgoals;
      match subgoals with
      | [main; deferred] ->
          (* A presumption made inside a case joins that case's obligations;
             one made outside every case waits after all of them. *)
          let within other = obligation.scope = None || other.scope = obligation.scope in
          let Counted.Parted (sum, before, after) = Counted.prefix within rest in
          let delayed = {goal = deferred; case = None; scope = obligation.scope;
                         hidden = hidden @ obligation.hidden; priority = Deferred state.next_deferred} in
          let Counted.Appended (sum', later) = Counted.append before Counted.(delayed :: after) in
          let justify = state.justify in
          let reconstruct Counted.(main_proof :: theorems) =
            Work_budget.step ();
            let before, after = Counted.split sum' theorems in
            let Counted.(deferred_proof :: after) = after in
            let proof = step List.[main_proof; deferred_proof] in
            justify Counted.(proof :: join sum before after) in
          State {state with pending = Counted.({obligation with goal = main} :: later); justify = reconstruct;
                            next_deferred = state.next_deferred + 1}
      | _ -> Internal_error.violated "a presumption's tactic produced other than a main and a deferred obligation"

let hidden (State state) = match state.pending with Counted.(obligation :: _) -> obligation.hidden | Counted.[] -> []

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

let refine_unique ?origin alternatives (State state) =
  let indexed = Counted.positions state.pending in
  let candidates = match state.pending with
    | Counted.({scope = Some scope; _} :: _) ->
        List.filter (fun (_, obligation) -> Work_budget.step (); obligation.scope = Some scope) indexed
    | Counted.({scope = None; _} :: _) | Counted.[] -> indexed in
  let candidates = List.stable_sort (fun (_, a) (_, b) -> Work_budget.step (); compare a.priority b.priority) candidates in
  let ambiguous () = Refusal.refuse "show matches more than one obligation; prove the combined claim or select a case explicitly" in
  (* Every match at the first priority that has one, in pending order. *)
  let rec choose selected = function
    | [] -> List.rev selected
    | (position, obligation) :: rest ->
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
            choose ((obligation, position, refinement) :: selected) rest in
  match choose [] candidates, state.pending with
  | [], Counted.[] -> Refusal.refuse "there is nothing left to show: every obligation has been discharged"
  | [], Counted.(_ :: _) -> raise Unmatched
  | (first, position, refinement) :: others, _ ->
      (* Obligations that are alpha-equivalent, as the two halves of p ∧ p
         are, cannot be told apart, so which is discharged is immaterial. *)
      if not (List.for_all (fun (other, _, _) -> Work_budget.step (); same first.goal other.goal) others) then ambiguous ();
      apply ?origin (fun _ -> refinement) (focus_position state (position ()))

let finish (State state) =
  match state.pending with
  | Counted.(_ :: _) -> Error Unsolved
  | Counted.[] ->
      match state.justify Counted.[] with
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
