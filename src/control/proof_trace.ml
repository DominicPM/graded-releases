[@@@warning "+4"]

(** Recorders are domain-local; a process-wide count of installed recorders
    lets every hook return after one atomic read when there are none. *)

type level = Spans | Events

let level_of_string = function
  | "1" | "spans" -> Some Spans
  | "2" | "events" -> Some Events
  | _ -> None

let level_name = function Spans -> "spans" | Events -> "events"

type kind = Declaration | Method | Engine | Phase | Depth | Branch | Conversion | Condition | Congruence | Event

let kind_name = function
  | Declaration -> "declaration" | Method -> "method" | Engine -> "engine" | Phase -> "phase"
  | Depth -> "depth" | Branch -> "branch" | Conversion -> "conversion" | Condition -> "condition"
  | Congruence -> "congruence" | Event -> "event"

type outcome = Running | Succeeded | Failed of string | Exhausted of string | Cancelled

type place = ..

type location = { place : place; display : unit -> string }

type span = {
  kind : kind;
  label : string;
  detail : unit -> string;
  location : string;
  start_steps : int;
  start_time : float;
  mutable steps : int;
  mutable work : int;
  mutable seconds : float;
  mutable depth : int;
  mutable children : span list;
  mutable omitted : int;
  mutable outcome : outcome;
}

type origin = Fact | Assumption | Procedure | Intro | Elim | Separation | Weakest_precondition | Specification

let origin_name = function
  | Fact -> "fact" | Assumption -> "assumption" | Procedure -> "procedure" | Intro -> "intro" | Elim -> "elim"
  | Separation -> "sep" | Weakest_precondition -> "wp" | Specification -> "spec"

type rule_key = Theorem of Kernel.thm | Named of string

type rule = {
  key : rule_key;
  origin : origin;
  show : unit -> string;
  mutable attempts : int;
  mutable matches : int;
  mutable successes : int;
  mutable failed_conditions : int;
  mutable condition_steps : int;
  mutable growing : int;
  mutable largest : int;
  mutable reasons : (string * int) list;
}

type cycle_kind = Loop | Growth

type cycle = { cycle_kind : cycle_kind; rules : string list; mutable occurrences : int; example : string }

let max_cycles = 32

type report = {
  root : span;
  level : level;
  rules : rule list;
  cycles : cycle list;
  recorded : int;
  dropped : int;
  hang : string list;
  location : location option;
}

module Checkpoints = struct
  type installed = Recorder | Source | Deferred | Cancellation | Span | Chained
  let hook = Domain.DLS.new_key (fun () -> fun (_ : installed) -> ())
  let with_installed callback action =
    let previous = Domain.DLS.get hook in
    let restore () = Domain.DLS.set hook previous in
    Control_exception.cleanup_first ~finally:restore (fun () -> Domain.DLS.set hook callback; action ())
  let installed phase = (Domain.DLS.get hook) phase
end

(* Live views must be removable without allocating a filtered list. Nodes and
   both lock callbacks are prepared before publication; unlinking changes only
   pointers. Snapshot copies hold the lock briefly and never call a printer. *)
module Live = struct
  type 'a node = {
    mutable value : 'a option;
    mutable previous : 'a node;
    mutable next : 'a node;
    mutable linked : bool;
  }
  type 'a t = {head : 'a node; lock : Mutex.t}
  type entry = {publish : unit -> unit; remove : unit -> unit}
  let create () =
    let rec head = {value = None; previous = head; next = head; linked = true} in
    {head; lock = Mutex.create ()}
  let entry registry value =
    let rec node = {value = Some value; previous = node; next = node; linked = false} in
    let publish () =
      node.previous <- registry.head;
      node.next <- registry.head.next;
      registry.head.next.previous <- node;
      registry.head.next <- node;
      node.linked <- true in
    let remove () =
      if node.linked then (
        node.previous.next <- node.next;
        node.next.previous <- node.previous;
        node.previous <- node;
        node.next <- node;
        node.linked <- false);
      node.value <- None in
    {publish = (fun () -> Mutex.protect registry.lock publish);
     remove = (fun () -> Mutex.protect registry.lock remove)}
  let values registry = Mutex.protect registry.lock (fun () ->
      let rec collect node values =
        if node == registry.head then values
        else match node.value with
          | Some value -> collect node.next (value :: values)
          | None -> collect node.next values in
      collect registry.head.next [])
end

(** {2 Summaries} *)

let summary_limit = 160

(* Runs of white space become single spaces; squeezing stops one byte past
   the limit, which is enough to tell whether the text must be truncated. *)
let summary text =
  let buffer = Buffer.create (min (String.length text) (summary_limit + 8)) in
  let space = ref false in
  (try String.iter (fun c ->
       if Buffer.length buffer > summary_limit then raise Exit;
       match c with
       | ' ' | '\n' | '\t' | '\r' -> space := true
       | c ->
           if !space && Buffer.length buffer > 0 then Buffer.add_char buffer ' ';
           space := false;
           Buffer.add_char buffer c) text
   with Exit -> ());
  Text.truncate ~bytes:summary_limit (Buffer.contents buffer)

let recoverable exn =
  not (Control_exception.is_control exn)
  && (match exn with Internal_error.Violated _ -> false | _ -> true)

let safely show =
  try show () with exn when recoverable exn -> "<unprintable: " ^ Printexc.to_string exn ^ ">"

(* The printer a deferred summary was captured with, while it is forced. *)
let forcing : (Kernel.term -> string) option Domain.DLS.key = Domain.DLS.new_key (fun () -> None)

(** {2 Rules as keys} *)

(* A rule is the theorem it was given as: two theorems with one conclusion
   but different hypotheses or grades are different rules.  The hash of the
   conclusion is consistent with physical equality, and constant-time. *)
module Rules = Hashtbl.Make (struct
  type t = rule_key
  let equal a b = match a, b with
    | Theorem a, Theorem b -> a == b
    | Named a, Named b -> String.equal a b
    | Theorem _, Named _ | Named _, Theorem _ -> false
  let hash = function Theorem th -> Kernel.term_hash (Kernel.conclusion th) | Named name -> Hashtbl.hash name
end)

(* Redexes up to structural equality. *)
module Redexes = Hashtbl.Make (struct
  type t = Kernel.term
  let equal = Kernel.term_equal
  let hash = Kernel.term_hash
end)

let term_size tm =
  let rec visit count = function
    | [] -> count
    | _ when count >= 20_000 -> count
    | Kernel.Application (f, x, _) :: rest -> visit (count + 1) (f :: x :: rest)
    | Abstraction (_, b, _) :: rest -> visit (count + 1) (b :: rest)
    | (Variable _ | Constant _) :: rest -> visit (count + 1) rest in
  visit 0 [tm]

(** {2 Recorders} *)

(* One entry for every rewrite whose result is being normalised. *)
type link = { redex : Kernel.term; by : rule option; size : int }

type recorder = {
  level : level;
  max_nodes : int;
  root : span;
  location : location option;
  domain : int;
  mutable nodes : int;
  mutable dropped : int;
  mutable stack : span list;  (* innermost first, root last *)
  rules : rule Rules.t;
  mutable rule_order : rule list;  (* first attempt first, reversed *)
  mutable cycles : cycle list;
  mutable chain : link list;
  mutable chain_length : int;
  pending : int ref Redexes.t;  (* the redexes of [chain], counted *)
  mutable last : rule option;  (* the rule of the latest rewrite *)
  mutable reason : string;
  mutable current : (rule * (Kernel.term -> string) * Kernel.term) option;
  (** The rule being tried, on a term, with the printer its engine falls back on. *)
  mutable hang : string list;
  mutable print : (Kernel.term -> string) option;
}

type domain_state = {
  mutable recorder : recorder option;
  mutable charged : int;
  mutable local_reports : report list;
}

let installed = Atomic.make 0

let state = Domain.DLS.new_key (fun () -> {recorder = None; charged = 0; local_reports = []})

(* Recorders installed anywhere, for the live view. *)
let registry : recorder Live.t = Live.create ()

let[@inline] current () =
  if Atomic.get installed = 0 then None else (Domain.DLS.get state).recorder

let on () = Option.is_some (current ())

let use_printer print = match current () with
  | Some r -> r.print <- Some print
  | None -> ()

(* Printing never fails an engine: a printer that refuses a term, as the
   theory's may when two free variables share a name, gives way to the
   caller's [fallback], and that to a placeholder.  A summary being forced
   uses the printer it was captured with, and otherwise the recorder's
   printer is preferred to the fallback. Printing lives above this module,
   so each caller names the printer it falls back on. *)
let print ~fallback tm =
  let fallback () =
    try fallback tm with exn when recoverable exn -> "<unprintable term>" in
  let chosen = match Domain.DLS.get forcing with
    | Some print -> Some print
    | None -> Option.bind (current ()) (fun r -> r.print) in
  match chosen with
  | Some print -> (try print tm with exn when recoverable exn -> fallback ())
  | None -> fallback ()

(* A summary printed only when a report or the live view asks for it, with
   the printer in force when it was recorded, and then kept. Two domains
   forcing it at once both print it, harmlessly. *)
let deferred captured show =
  let cell = ref None in
  fun () -> match !cell with
    | Some text -> text
    | None ->
        let previous = Domain.DLS.get forcing in
        let restore () = Domain.DLS.set forcing previous in
        let text = Control_exception.cleanup_first ~finally:restore (fun () ->
            (match captured with Some _ -> Domain.DLS.set forcing captured | None -> ());
            Checkpoints.installed Checkpoints.Deferred;
            summary (safely show)) in
        cell := Some text;
        text

let no_detail () = ""

let show_term ~fallback tm = summary (safely (fun () -> print ~fallback tm))

let events () = match current () with
  | Some r -> r.level = Events && r.nodes < r.max_nodes
  | None -> false

let steps_now () = (Domain.DLS.get state).charged

(* Charging [count] steps at once is charging them one by one: nothing runs
   between them, and a recorder on this domain is counted in [installed]. *)
let steps count =
  if count > 0 && Atomic.get installed <> 0 then
    let st = Domain.DLS.get state in
    if Option.is_some st.recorder then st.charged <- st.charged + count

let classifiers : (exn -> outcome option) list Atomic.t = Atomic.make []

let rec classify classifier =
  let current = Atomic.get classifiers in
  if not (Atomic.compare_and_set classifiers current (classifier :: current)) then classify classifier

let outcome_of exn =
  match List.find_map (fun classify -> classify exn) (Atomic.get classifiers) with
  | Some outcome -> outcome
  | None -> match exn with
    | Refusal.Refused {reason = message; _} -> Failed (summary message)
    | exn -> Failed (summary (Printexc.to_string exn))

let display = function Some location -> location.display () | None -> ""

(* A source-only live view does not record terms, rules or search events. Each
   checking domain publishes an immutable stack, so readers need no checker
   lock and a stalled tactic cannot prevent its location being displayed. *)
type source_frame = { source_kind : kind; source_label : string; source_location : string; source_started : float }
type source_view = { source_domain : int; source_frames : source_frame list Atomic.t }
type source_watch = { report : (kind -> label:string -> location:string -> seconds:float -> unit) option }

let source_watching : source_watch option Atomic.t = Atomic.make None
let source_views : source_view Live.t = Live.create ()
let source_view = Domain.DLS.new_key (fun () ->
    {source_domain = (Domain.self () :> int); source_frames = Atomic.make []})

let watch_source ?report enabled =
  Atomic.set source_watching (if enabled then Some {report} else None)

(* The collector of the warnings automation on this domain gives the author,
   with the location of the innermost source scope open within it. *)
type concern = Fallback | Variable_conclusion
type warning = { at : location option; concern : concern; message : string }
type collector = { deliver : warning -> unit; mutable innermost : location option }

let collector : collector option Domain.DLS.key = Domain.DLS.new_key (fun () -> None)

let collect_warnings deliver action =
  let previous = Domain.DLS.get collector in
  let restore () = Domain.DLS.set collector previous in
  Control_exception.cleanup_first ~finally:restore (fun () ->
      Domain.DLS.set collector (Some {deliver; innermost = None});
      action ())

(* The scope is the innermost location of a warning given within it. *)
let located ~location action =
  match Domain.DLS.get collector with
  | None -> action ()
  | Some collector ->
      let before = collector.innermost in
      Control_exception.cleanup_first ~finally:(fun () -> collector.innermost <- before) (fun () ->
          collector.innermost <- Some location;
          action ())

let source_scope kind label ~location action =
  let action () = located ~location action in
  match Atomic.get source_watching with
  | None -> action ()
  | Some {report} ->
    let view = Domain.DLS.get source_view in
    let before = Atomic.get view.source_frames in
    let frame = {source_kind = kind; source_label = label;
                 source_location = location.display (); source_started = Unix.gettimeofday ()} in
    let frames = frame :: before in
    let entry = if List.is_empty before then Some (Live.entry source_views view) else None in
    let restore () =
      Atomic.set view.source_frames before;
      match entry with Some entry -> entry.remove () | None -> () in
    let result = Control_exception.cleanup_first ~finally:restore (fun () ->
        Atomic.set view.source_frames frames;
        (match entry with Some entry -> entry.publish () | None -> ());
        Checkpoints.installed Checkpoints.Source;
        action ()) in
    Option.iter (fun report ->
        report kind ~label ~location:frame.source_location
          ~seconds:(max 0. (Unix.gettimeofday () -. frame.source_started))) report;
    result

let source_snapshot () =
  let now = Unix.gettimeofday () in
  List.concat_map (fun view ->
      Printf.sprintf "domain %d source:" view.source_domain ::
      List.map (fun frame -> Printf.sprintf "  %s %s at %s — %.1f s"
          (kind_name frame.source_kind) frame.source_label frame.source_location
          (now -. frame.source_started)) (List.rev (Atomic.get view.source_frames)))
    (Live.values source_views)

let fresh_span ~steps kind label detail location =
  {kind; label; detail; location; start_steps = steps; start_time = Unix.gettimeofday ();
   steps = 0; work = 0; seconds = 0.; depth = 0; children = []; omitted = 0; outcome = Running}

let top r = match r.stack with s :: _ -> s | [] -> r.root

let open_span r steps kind label detail location =
  let parent = top r in
  let span = fresh_span ~steps kind label detail location in
  let stack = span :: r.stack in
  let children = if r.nodes < r.max_nodes then span :: parent.children else parent.children in
  if r.nodes < r.max_nodes then (r.nodes <- r.nodes + 1; parent.children <- children)
  else (r.dropped <- r.dropped + 1; parent.omitted <- parent.omitted + 1);
  r.stack <- stack;
  span

let finish_span steps span outcome =
  span.steps <- steps - span.start_steps;
  span.seconds <- Unix.gettimeofday () -. span.start_time;
  span.outcome <- outcome

let close r steps span outcome =
  finish_span steps span outcome;
  (* Pop through the span itself, closing anything an exception left open. *)
  let rec pop = function
    | [] -> []
    | s :: rest when s == span -> rest
    | s :: rest -> if s.outcome = Running then finish_span steps s outcome; pop rest in
  if List.memq span r.stack then r.stack <- pop r.stack

(** {2 The live view} *)

(* The live view renders each piece of text, a rule, a term or a span's
   detail, through [render], which a cancellation snapshot bounds. *)
let rendered text = text ()

let describe_current ?(render = rendered) r = match r.current with
  | None -> []
  | Some (rule, fallback, tm) ->
      [Printf.sprintf "    now trying %s rule %s" (origin_name rule.origin) (render (fun () -> summary (safely rule.show)));
       Printf.sprintf "      on %s" (render (fun () -> show_term ~fallback tm))]

let frames ?(render = rendered) r =
  let now = Unix.gettimeofday () in
  let steps = (Domain.DLS.get state).charged in
  let own_domain = (Domain.self () :> int) = r.domain in
  let line indent (s : span) =
    let spent = if own_domain then Printf.sprintf ", %d steps" (steps - s.start_steps) else "" in
    Printf.sprintf "%s%s%s%s%s — %.1f s%s" (String.make (2 * indent) ' ') (kind_name s.kind)
      (if String.equal s.label "" then "" else " " ^ s.label)
      (if String.equal s.location "" then "" else " at " ^ s.location)
      (let detail = render s.detail in if String.equal detail "" then "" else ": " ^ detail) (now -. s.start_time) spent in
  let stack = List.rev r.stack in
  line 0 r.root :: List.mapi (fun i s -> line (i + 1) s) stack

let hot_rules ?(render = rendered) r count =
  let rules = List.sort (fun a b -> compare b.attempts a.attempts) r.rule_order in
  List.filteri (fun i _ -> i < count) rules
  |> List.map (fun rule -> Printf.sprintf "    hot rule %s (%d attempts, %d rewrites): %s"
                  (origin_name rule.origin) rule.attempts rule.successes (render (fun () -> summary (safely rule.show))))

let snapshot_of ?render r = frames ?render r @ describe_current ?render r @ hot_rules ?render r 3

(* Cancellation snapshots are best effort: ordinary printer failures or an
   exhausted outer budget do not replace cancellation. Fatal runtime exceptions
   propagate after the enclosing span or recorder has been closed. *)
let capturing_cancellation = Domain.DLS.new_key (fun () -> false)
let in_cancellation_snapshot () = Domain.DLS.get capturing_cancellation

(* The work units a cancellation snapshot may spend rendering text, and
   how often it counts them. Nothing observes a cancellation while the
   snapshot renders, so without a bound of its own a term too large to
   print would keep a cancelled check running. *)
let snapshot_work = 1 lsl 20

let snapshot_cadence = 64

exception Snapshot_bound

(* The snapshot with every piece of text rendered within one bound: its
   work is counted apart from the cancelled computation's budgets, and a
   piece the bound cuts short, with every piece after it, is replaced by a
   mark, and a last line says so. *)
let bounded_snapshot r =
  let remaining = ref (snapshot_work / snapshot_cadence) and cut = ref false in
  let count () = decr remaining; if !remaining < 0 then raise Snapshot_bound in
  let render text =
    if !cut then "…"
    else
      try Work_budget.uncharged (fun () ->
          Work_budget.with_limit ~steps:max_int ~poll_every:snapshot_cadence ~observe:count ~poll:count text)
      with Snapshot_bound -> cut := true; "…" in
  let lines = snapshot_of ~render r in
  if !cut then lines @ [Printf.sprintf "    text omitted (…): rendering it took over %d work units" snapshot_work]
  else lines

let capture_cancellation r =
  if List.is_empty r.hang then begin
    let previous = Domain.DLS.get capturing_cancellation in
    let restore () = Domain.DLS.set capturing_cancellation previous in
    Control_exception.cleanup_first ~finally:restore (fun () ->
        Domain.DLS.set capturing_cancellation true;
        Checkpoints.installed Checkpoints.Cancellation;
        try r.hang <- bounded_snapshot r with
        | (Out_of_memory | Stack_overflow | Sys.Break) as exn -> raise exn
        | _ -> ())
  end


let snapshot () =
  match Live.values registry with
  | [] -> ["no automation is being traced"]
  | recorders -> List.concat_map (fun r ->
      Printf.sprintf "domain %d:" r.domain :: List.map (fun line -> "  " ^ line) (snapshot_of r)) recorders

(** {2 Hooks} *)

let span kind label ?detail ?location action =
  match current () with
  | None -> action ()
  | Some r ->
      let st = Domain.DLS.get state in
      let detail = match detail with Some show -> deferred r.print show | None -> no_detail in
      (* Prepare the guard before opening the span; its mutable slot needs no
         allocation after the span has been linked. *)
      let opened = ref false and current_span = ref r.root in
      let interrupted = Failed "trace interrupted" in
      let close_interrupted () =
        if !opened && (!current_span).outcome = Running then
          close r st.charged !current_span interrupted in
      Control_exception.cleanup_first ~finally:close_interrupted (fun () ->
          let span = open_span r st.charged kind label detail (display location) in
          current_span := span;
          opened := true;
          Checkpoints.installed Checkpoints.Span;
          match action () with
          | value -> close r st.charged span Succeeded; value
          | exception exn ->
              (* This capture is inside the already-installed cleanup guard. *)
              let backtrace = Printexc.get_raw_backtrace () in
              let outcome = outcome_of exn in
              if outcome = Cancelled then capture_cancellation r;
              close r st.charged span outcome;
              Printexc.raise_with_backtrace exn backtrace)

let event kind label detail =
  match current () with
  | Some r when r.level = Events ->
      let parent = top r in
      if r.nodes < r.max_nodes then (
        r.nodes <- r.nodes + 1;
        let steps = (Domain.DLS.get state).charged in
        let span = fresh_span ~steps kind label (deferred r.print detail) "" in
        span.outcome <- Succeeded;
        parent.children <- span :: parent.children)
      else (r.dropped <- r.dropped + 1; parent.omitted <- parent.omitted + 1)
  | _ -> ()

let concern_code = function
  | Fallback -> "proof.fallback"
  | Variable_conclusion -> "proof.variable_conclusion"

(* With no collector, the warning still reaches whoever runs the process,
   as one whole line on the standard error. *)
let warn ?at concern message =
  event Event "warning" (fun () -> message);
  match Domain.DLS.get collector with
  | Some collector ->
      let at = match at with Some _ -> at | None -> collector.innermost in
      collector.deliver {at; concern; message}
  | None ->
      let place = match display at with "" -> "" | shown -> " at " ^ shown in
      Stderr_line.print (Printf.sprintf "warning [%s]%s: %s" (concern_code concern) place message)

let work amount = match current () with
  | Some r -> let s = top r in s.work <- s.work + amount
  | None -> ()

let depth reached = match current () with
  | Some r -> let s = top r in if reached > s.depth then s.depth <- reached
  | None -> ()

(** {2 Rules} *)

let rule_of r key origin show =
  match Rules.find_opt r.rules key with
  | Some rule -> Some rule
  | None when Rules.length r.rules >= r.max_nodes ->
      r.dropped <- r.dropped + 1; None
  | None ->
      (* A rule is printed once, with the recorder's printer, however often a
         cycle or report names it. *)
      let show = deferred r.print show in
      let rule = {key; origin; show; attempts = 0; matches = 0; successes = 0; failed_conditions = 0;
                  condition_steps = 0; growing = 0; largest = 0; reasons = []} in
      Rules.replace r.rules key rule;
      r.rule_order <- rule :: r.rule_order;
      Some rule

let attempt key origin show ~fallback tm =
  match current () with
  | None -> None
  | Some r ->
      let rule = rule_of r key origin show in
      Option.iter (fun rule -> rule.attempts <- rule.attempts + 1; r.current <- Some (rule, fallback, tm)) rule;
      let s = top r in
      s.work <- s.work + 1;
      rule

let matched = function Some rule -> rule.matches <- rule.matches + 1 | None -> ()

let condition_failure reason = match current () with
  | Some r -> r.reason <- reason
  | None -> ()

let conditions_failed rule ~steps = match rule, current () with
  | Some rule, Some r ->
      rule.failed_conditions <- rule.failed_conditions + 1;
      rule.condition_steps <- rule.condition_steps + steps;
      let reason = if String.equal r.reason "" then "unproved" else r.reason in
      r.reason <- "";
      let count = Option.value ~default:0 (List.assoc_opt reason rule.reasons) in
      if List.mem_assoc reason rule.reasons || List.length rule.reasons < 16 then
        rule.reasons <- (reason, count + 1) :: List.remove_assoc reason rule.reasons
  | _ -> ()

let conditions_steps rule ~steps = match rule with
  | Some rule -> rule.condition_steps <- rule.condition_steps + steps
  | None -> ()

let label_of = function
  | Some rule -> summary (safely rule.show)
  | None -> "?"

(* A loop is the same wherever it is entered: start it at its least rule. *)
let canonical rules =
  match rules with
  | [] -> []
  | first :: _ ->
      let least = List.fold_left min first rules in
      let rec rotate before = function
        | x :: after when x = least -> x :: after @ List.rev before
        | x :: after -> rotate (x :: before) after
        | [] -> rules in
      rotate [] rules

let add_cycle r kind rules example =
  let rules = if kind = Loop then canonical rules else rules in
  match List.find_opt (fun c -> c.cycle_kind = kind && c.rules = rules) r.cycles with
  | Some cycle -> cycle.occurrences <- cycle.occurrences + 1
  | None ->
      if List.length r.cycles < max_cycles then
        r.cycles <- {cycle_kind = kind; rules; occurrences = 1; example = example ()} :: r.cycles

(* The chain window a growing rewrite sequence is judged over. *)
let growth_window = 48

let check_growth r ~fallback =
  if r.chain_length >= growth_window && r.chain_length mod 16 = 0 then
    let rec take n = function x :: rest when n > 0 -> x :: take (n - 1) rest | _ -> [] in
    let window = take growth_window r.chain in
    let rules = List.sort_uniq compare (List.map (fun link -> label_of link.by) window) in
    match window, List.rev window with
    | newest :: _, oldest :: _ when List.length rules <= 3 && newest.size > 2 * oldest.size ->
        add_cycle r Growth rules (fun () -> show_term ~fallback oldest.redex)
    | _ -> ()

let rewritten rule ~show redex result =
  match current () with
  | None -> ()
  | Some r ->
      let size = term_size result in
      (match rule with
       | Some rule ->
           rule.successes <- rule.successes + 1;
           if size > rule.largest then rule.largest <- size;
           if size > term_size redex then rule.growing <- rule.growing + 1
       | None -> ());
      r.last <- rule;
      if (match Redexes.find_opt r.pending result with Some count -> !count > 0 | None -> false) then (
        (* The rules from the entry for the result round to this one. *)
        let rec around acc = function
          | [] -> acc
          | link :: rest ->
              let acc = label_of link.by :: acc in
              if Kernel.term_equal link.redex result || List.length acc >= 8 then acc else around acc rest in
        let rules = around [] r.chain @ [label_of rule] in
        add_cycle r Loop rules (fun () -> summary (safely (fun () -> show result))));
      if r.level = Events then
        event Event ("rewrite by " ^ label_of rule) (fun () -> show redex ^ " ~> " ^ show result)

let chained ~fallback redex action =
  match current () with
  | None -> action ()
  | Some r ->
      let link = {redex; by = r.last; size = term_size redex} in
      let previous_chain = r.chain and previous_length = r.chain_length in
      let chain = link :: previous_chain in
      let count, fresh = match Redexes.find_opt r.pending redex with
        | Some count -> count, false
        | None -> ref 0, true in
      let previous_count = !count in
      let leave () =
        r.chain <- previous_chain;
        r.chain_length <- previous_length;
        count := previous_count;
        if fresh then Redexes.remove r.pending redex in
      Control_exception.cleanup_first ~finally:leave (fun () ->
          count := previous_count + 1;
          if fresh then Redexes.add r.pending redex count;
          r.chain <- chain;
          r.chain_length <- previous_length + 1;
          Checkpoints.installed Checkpoints.Chained;
          check_growth r ~fallback;
          action ())

let used = function Some rule -> rule.successes <- rule.successes + 1 | None -> ()

(** {2 Installing recorders} *)

type request = {
  request_level : level;
  max_nodes : int;
  select : name:string -> location:location -> bool;
  deliver : report -> unit;
}

let configuration : request option Atomic.t = Atomic.make None

let configure request = Atomic.set configuration request

let requested () = Option.is_some (Atomic.get configuration) || on ()

let create ~level ~max_nodes kind label location steps =
  {level; max_nodes; root = fresh_span ~steps kind label no_detail (display location); location;
   domain = (Domain.self () :> int); nodes = 1; dropped = 0; stack = []; rules = Rules.create 64;
   rule_order = []; cycles = []; chain = []; chain_length = 0; pending = Redexes.create 16; last = None;
   reason = ""; current = None; hang = []; print = None}

let report_of (r : recorder) : report =
  {root = r.root; level = r.level; rules = List.rev r.rule_order; cycles = List.rev r.cycles;
   recorded = r.nodes; dropped = r.dropped; hang = r.hang; location = r.location}

(* Install a fresh recorder on this domain for the action, restoring the
   previous one afterwards. *)
let install ?(outcome = fun _ -> Succeeded) ~level ~max_nodes kind label location action =
  let st = Domain.DLS.get state in
  let previous = st.recorder in
  let r = create ~level ~max_nodes kind label location st.charged in
  let entry = Live.entry registry r in
  let recorder = Some r and counted = ref false in
  let release () =
    st.recorder <- previous;
    entry.remove ();
    if !counted then (counted := false; Atomic.decr installed) in
  let finish outcome =
    finish_span st.charged r.root outcome;
    List.iter (fun s -> if s.outcome = Running then finish_span st.charged s outcome) r.stack;
    r.stack <- [];
    r.current <- None in
  let interrupted = Failed "trace interrupted" in
  let result =
    match Control_exception.cleanup_first ~finally:release (fun () ->
        st.recorder <- recorder;
        Atomic.incr installed;
        counted := true;
        entry.publish ();
        Checkpoints.installed Checkpoints.Recorder;
        match let value = action () in value, outcome value with
        | value, outcome -> finish outcome; Ok value
        | exception exn ->
            (* Preserve the action's trace before diagnostic callbacks can
               raise internally. Allocation failure is enclosed by release. *)
            let backtrace = Printexc.get_raw_backtrace () in
            let outcome = outcome_of exn in
            if outcome = Cancelled then capture_cancellation r;
            finish outcome;
            Error (exn, backtrace)) with
    | result -> result
    | exception exn ->
        let backtrace = Printexc.get_raw_backtrace () in
        finish interrupted;
        Error (exn, backtrace) in
  result, report_of r

let reraise = function
  | Ok value -> value
  | Error (exn, backtrace) -> Printexc.raise_with_backtrace exn backtrace

let declaration ?outcome ~name ~location action =
  source_scope Declaration name ~location (fun () ->
    match Atomic.get configuration with
    | None -> action ()
    | Some request ->
        if on () || not (request.select ~name ~location) then action ()
        else
          let result, report = install ?outcome ~level:request.request_level ~max_nodes:request.max_nodes
              Declaration name (Some location) action in
          request.deliver report;
          reraise result)

let record ?(level = Events) ?(max_nodes = 2000) kind label ?location action =
  (* An outer recorder sees the whole computation as one span. *)
  if on () then span kind label ?location (fun () -> install ~level ~max_nodes kind label location action)
  else install ~level ~max_nodes kind label location action

let local ~label ~location action =
  if on () then span Method label ~location action
  else
    let result, report = install ~level:Events ~max_nodes:1000 Method label (Some location) action in
    let st = Domain.DLS.get state in
    st.local_reports <- report :: st.local_reports;
    reraise result

let take_local () =
  let st = Domain.DLS.get state in
  let reports = st.local_reports in
  st.local_reports <- [];
  List.rev reports

let clear_local () =
  let st = Domain.DLS.get state in
  st.local_reports <- []

module For_test = struct
  include Checkpoints
  let chain_usage () = match current () with
    | Some r -> r.chain_length, Redexes.length r.pending
    | None -> 0, 0
end
