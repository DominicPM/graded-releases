[@@@warning "+4"]

(** Reports are computed from a finished recording; nothing here runs while
    automation is being traced, except through {!Proof_trace.snapshot}. *)

open Proof_trace
module Json = Graded_wire.Json

type names = Kernel.thm -> string option

let no_names _ = None

let names facts =
  let table = ref None in
  let build () =
    let names = Term_table.create 4096 in
    List.iter (fun (name, theorems) ->
        List.iter (fun theorem ->
            (try List.iter (fun rule -> if not (Term_table.mem names rule) then Term_table.replace names rule name)
                   (Kernel.conclusion theorem :: Simp.made_rules theorem)
             with Failure _ | Kernel.Refused _ | Refusal.Refused _ | Invalid_argument _ -> ())) theorems) facts;
    names in
  fun theorem ->
    let names = match !table with
      | Some names -> names
      | None -> let names = build () in table := Some names; names in
    Term_table.find_opt names (Kernel.conclusion theorem)

(** {2 Aggregates} *)

type aggregate = { kind : kind; label : string; calls : int; steps : int; seconds : float }

let aggregated = function Method | Engine | Phase | Depth | Conversion -> true | Declaration | Branch | Condition | Congruence | Event -> false

let aggregates (report : report) =
  let table = Hashtbl.create 32 in
  let rec visit open_keys (span : span) =
    let key = span.kind, span.label in
    let open_keys =
      if not (aggregated span.kind) then open_keys
      else
        let calls, steps, seconds = Option.value ~default:(0, 0, 0.) (Hashtbl.find_opt table key) in
        (* Only the outermost run of a key counts its steps and time. *)
        let outermost = not (List.mem key open_keys) in
        Hashtbl.replace table key
          (calls + 1, (if outermost then steps + span.steps else steps),
           (if outermost then seconds +. span.seconds else seconds));
        key :: open_keys in
    List.iter (visit open_keys) span.children in
  List.iter (visit []) report.root.children;
  Hashtbl.fold (fun (kind, label) (calls, steps, seconds) acc -> {kind; label; calls; steps; seconds} :: acc) table []
  |> List.sort (fun a b -> match compare b.steps a.steps with 0 -> compare b.seconds a.seconds | c -> c)

let by_steps (a : span) (b : span) = match compare b.steps a.steps with 0 -> compare b.seconds a.seconds | c -> c

let hot_path span =
  let rec go acc (span : span) =
    match List.sort by_steps (List.filter (fun (child : span) -> child.kind <> Event) span.children) with
    | child :: _ when child.steps > 0 -> go (child :: acc) child
    | _ -> List.rev acc in
  go [span] span

let exhausted (report : report) =
  let rec find (span : span) =
    match span.outcome with
    | Exhausted _ -> Some span
    | Running | Succeeded | Failed _ | Cancelled -> List.find_map find (List.rev span.children) in
  find report.root

let rec fold f acc (span : span) = List.fold_left (fold f) (f acc span) span.children

(** {2 Text} *)

let take count items = List.filteri (fun i _ -> i < count) items

let top count compare items = take count (List.stable_sort compare items)

let outcome_text = function
  | Running -> "running"
  | Succeeded -> "succeeded"
  | Failed message -> "failed: " ^ message
  | Exhausted message -> "budget exhausted: " ^ message
  | Cancelled -> "cancelled"

let headline (report : report) =
  let root = report.root in
  Printf.sprintf "%s %s%s: %s — %d steps, %.3f s" (kind_name root.kind) root.label
    (if String.equal root.location "" then "" else " (" ^ root.location ^ ")")
    (outcome_text root.outcome) root.steps root.seconds

let percent part whole = if whole <= 0 then 0. else 100. *. float_of_int part /. float_of_int whole

let recoverable exn =
  not (Control_exception.is_control exn)
  && (match exn with Internal_error.Violated _ -> false | _ -> true)

let rule_label names (rule : rule) =
  let statement = summary (try rule.show () with exn when recoverable exn -> "?") in
  match rule.key with
  | Theorem theorem when rule.origin <> Assumption ->
      (match (try names theorem with exn when recoverable exn -> None) with
       | Some name -> name ^ ": " ^ statement
       | None -> statement)
  | Theorem _ | Named _ -> statement

(* A span's detail, which a printer supplied by the traced code computes:
   one that fails costs its line its detail, not the report. *)
let detail_of detail = match detail () with
  | text -> text
  | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason) -> "(no detail: " ^ reason ^ ")"

let span_line ?(indent = 0) ~total (span : span) =
  let notes = List.filter (fun note -> not (String.equal note "")) [
      (match span.outcome with Succeeded | Running -> "" | (Failed _ | Exhausted _ | Cancelled) as outcome -> outcome_text outcome);
      (if span.depth > 0 then Printf.sprintf "depth %d" span.depth else "");
      (if span.work > 0 then Printf.sprintf "work %d" span.work else "");
      (if span.omitted > 0 then Printf.sprintf "%d children left out" span.omitted else "")] in
  let detail = detail_of span.detail in
  Printf.sprintf "%s%s%s — %d steps (%.0f%%), %.3f s%s%s" (kind_name span.kind)
    (if String.equal span.label "" then "" else " " ^ span.label)
    (if String.equal span.location "" then "" else " at " ^ span.location) span.steps (percent span.steps total) span.seconds
    (if List.is_empty notes then "" else "; " ^ String.concat "; " notes)
    (if String.equal detail "" then "" else "\n" ^ String.make (2 * indent + 4) ' ' ^ detail)

type output = { buffer : Buffer.t; limit : int; mutable lines : int; mutable cut : int }

let emit out text =
  List.iter (fun line ->
      if out.lines < out.limit then (Buffer.add_string out.buffer line; Buffer.add_char out.buffer '\n'; out.lines <- out.lines + 1)
      else out.cut <- out.cut + 1) (String.split_on_char '\n' text)

(* The costly part of the tree: at each span its most expensive children,
   down to a bounded depth, the rest summarised. *)
let where_steps_went out (report : report) =
  let total = max 1 report.root.steps in
  let threshold = total / 100 + if total mod 100 = 0 then 0 else 1 in
  let rec visit indent (span : span) =
    let children = List.sort by_steps (List.filter (fun (child : span) -> child.kind <> Event) span.children) in
    let shown, rest = List.partition (fun (child : span) ->
        child.steps >= threshold || child.seconds >= 0.05 *. max 0.001 report.root.seconds) children in
    ignore rest;
    let shown = take 6 shown in
    let hidden = List.filter (fun child -> not (List.memq child shown)) children in
    List.iter (fun child ->
        emit out (String.make (2 * indent) ' ' ^ span_line ~indent ~total child);
        if indent < 14 then visit (indent + 1) child) shown;
    if not (List.is_empty hidden) then
      emit out (Printf.sprintf "%s… %d more spans, %d steps" (String.make (2 * indent) ' ')
                  (List.length hidden) (List.fold_left (fun n (child : span) -> n + child.steps) 0 hidden)) in
  visit 1 report.root

let tree_lines out (report : report) =
  (* Past the bound a span is counted, not formatted: each is a line at
     least. *)
  let rec count (span : span) = List.fold_left (fun n child -> n + 1 + count child) 0 span.children in
  let rec visit indent (span : span) =
    List.iter (fun (child : span) ->
        if out.lines >= out.limit then out.cut <- out.cut + 1 + count child else
        let line = match child.kind with
          | Event -> Printf.sprintf "%s: %s" child.label (detail_of child.detail)
          | Declaration | Method | Engine | Phase | Depth | Branch | Conversion | Condition | Congruence -> span_line ~indent ~total:(max 1 report.root.steps) child in
        (emit out (String.make (2 * indent) ' ' ^ line);
         visit (indent + 1) child)) (List.rev span.children);
    if span.omitted > 0 then
      emit out (Printf.sprintf "%s… %d more spans and events not kept" (String.make (2 * indent) ' ') span.omitted) in
  visit 1 report.root


let rules_section out names (report : report) =
  let tried = List.filter (fun (rule : rule) -> rule.attempts > 0) report.rules in
  if not (List.is_empty tried) then (
    emit out (Printf.sprintf "Rules (%d tried; the most attempted first):" (List.length tried));
    emit out "  attempts  matched  rewrote  cond.failed  cond.steps  origin      rule";
    List.iter (fun (rule : rule) ->
        emit out (Printf.sprintf "  %8d  %7d  %7d  %11d  %10d  %-10s  %s" rule.attempts rule.matches rule.successes
                    rule.failed_conditions rule.condition_steps (origin_name rule.origin) (rule_label names rule)))
      (top 15 (fun (a : rule) (b : rule) -> compare b.attempts a.attempts) tried);
    let costly = top 5 (fun (a : rule) (b : rule) -> compare b.condition_steps a.condition_steps)
        (List.filter (fun (rule : rule) -> rule.condition_steps > 0) tried) in
    if not (List.is_empty costly) then (
      emit out "  Side conditions costing the most steps:";
      List.iter (fun (rule : rule) ->
          emit out (Printf.sprintf "    %d steps, %d failures (%s): %s" rule.condition_steps rule.failed_conditions
                      (String.concat ", " (List.map (fun (reason, count) -> Printf.sprintf "%s ×%d" reason count) rule.reasons))
                      (rule_label names rule))) costly);
    let growing = List.filter (fun (rule : rule) -> rule.growing > 20 && rule.growing * 2 > rule.successes) tried in
    List.iter (fun (rule : rule) ->
        emit out (Printf.sprintf "  Growing: %d of %d rewrites enlarged the term (largest %d): %s" rule.growing rule.successes
                    rule.largest (rule_label names rule))) (top 5 (fun (a : rule) (b : rule) -> compare b.growing a.growing) growing))

let cycle_text (cycle : cycle) =
  Printf.sprintf "%s ×%d: %s (at %s)" (match cycle.cycle_kind with Loop -> "loop" | Growth -> "growth")
    cycle.occurrences (String.concat " → " cycle.rules) cycle.example

let cycles_section out (report : report) =
  if not (List.is_empty report.cycles) then (
    emit out "Rewrite cycles:";
    List.iter (fun cycle -> emit out ("  " ^ cycle_text cycle))
      (List.sort (fun (a : cycle) (b : cycle) -> compare b.occurrences a.occurrences) report.cycles))

let budget_section out names (report : report) =
  match exhausted report with
  | None -> ()
  | Some span ->
      emit out (Printf.sprintf "Budget exhausted in %s %s%s (%s). Its %d steps went:" (kind_name span.kind) span.label
                  (if String.equal span.location "" then "" else " at " ^ span.location) (outcome_text span.outcome) span.steps);
      List.iteri (fun i (step : span) ->
          if i > 0 then begin
            let detail = detail_of step.detail in
            emit out (Printf.sprintf "  %s→ %s %s — %d steps (%.0f%%)%s" (String.make (2 * (i - 1)) ' ')
                        (kind_name step.kind) step.label step.steps (percent step.steps span.steps)
                        (if String.equal detail "" then "" else ": " ^ detail))
          end) (hot_path span);
      let hot = top 5 (fun (a : rule) (b : rule) -> compare (b.attempts + b.condition_steps) (a.attempts + a.condition_steps))
          (List.filter (fun (rule : rule) -> rule.attempts > 0) report.rules) in
      List.iter (fun (rule : rule) ->
          emit out (Printf.sprintf "  hot rule: %d attempts, %d rewrites, %d steps in its conditions: %s" rule.attempts
                      rule.successes rule.condition_steps (rule_label names rule))) hot;
      List.iter (fun cycle -> emit out ("  cycle: " ^ cycle_text cycle)) report.cycles

let search_section out (report : report) =
  let searches = fold (fun acc (span : span) -> if span.kind = Engine then span :: acc else acc) [] report.root in
  let deepest = List.filter_map (fun (engine : span) ->
      let depth = fold (fun d (span : span) -> max d span.depth) 0 engine in
      if depth > 0 then Some (engine, depth) else None) searches in
  let branches = fold (fun acc (span : span) -> if span.kind = Branch then span :: acc else acc) [] report.root in
  if not (List.is_empty deepest) || not (List.is_empty branches) then (
    emit out "Searches:";
    List.iter (fun ((engine : span), depth) ->
        emit out (Printf.sprintf "  %s reached depth %d in %d steps%s" engine.label depth engine.steps
                    (if String.equal engine.location "" then "" else " at " ^ engine.location)))
      (top 5 (fun (_, a) (_, b) -> compare b a) deepest);
    List.iter (fun (branch : span) ->
        emit out (Printf.sprintf "  costly branch: %s — %d steps: %s" branch.label branch.steps (detail_of branch.detail)))
      (top 5 by_steps branches))

let text ?(names = no_names) ?(tree = false) ?(max_lines = 200) (report : report) =
  let out = {buffer = Buffer.create 4096; limit = max 1 max_lines; lines = 0; cut = 0} in
  emit out (headline report);
  if report.dropped > 0 then
    emit out (Printf.sprintf "  (%s level; %d spans and events kept, %d left out by the bound)" (level_name report.level)
                report.recorded report.dropped);
  if not (List.is_empty report.hang) then (emit out "Stack when cancelled:"; List.iter (fun line -> emit out ("  " ^ line)) report.hang);
  budget_section out names report;
  if not (List.is_empty report.root.children) then (emit out "Where the steps went:"; where_steps_went out report);
  let aggregates = List.filter (fun a -> a.steps > 0 || a.seconds >= 0.001) (aggregates report) in
  if List.length aggregates > 1 then (
    emit out "By method, engine and phase (outermost runs):";
    List.iter (fun a -> emit out (Printf.sprintf "  %-10s %-40s %5d runs %9d steps %8.3f s" (kind_name a.kind)
                                    (summary a.label) a.calls a.steps a.seconds)) (take 12 aggregates));
  rules_section out names report;
  cycles_section out report;
  search_section out report;
  if tree then (emit out "Trace:"; tree_lines out report);
  if out.cut > 0 then Buffer.add_string out.buffer (Printf.sprintf "… report truncated: %d more lines\n" out.cut);
  Buffer.contents out.buffer

(** {2 JSON} *)

(* Structured output carries valid UTF-8 whatever a printer produced. *)
let str text = Json.String (Text.repair text)
let int n = Json.integer n
let seconds value = Json.Number (Printf.sprintf "%.4f" value)

let outcome_json = function
  | Running -> ["outcome", str "running"]
  | Succeeded -> ["outcome", str "succeeded"]
  | Failed message -> ["outcome", str "failed"; "message", str message]
  | Exhausted message -> ["outcome", str "exhausted"; "message", str message]
  | Cancelled -> ["outcome", str "cancelled"]

let rec span_json level (span : span) =
  let children = List.rev span.children in
  let detail = detail_of span.detail in
  let kept, extra = if level >= 40 then [], List.length children
    else List.filteri (fun i _ -> i < 64) children, max 0 (List.length children - 64) in
  Json.Object ([
      "kind", str (kind_name span.kind); "label", str span.label]
    @ (if String.equal detail "" then [] else ["detail", str detail])
    @ (if String.equal span.location "" then [] else ["location", str span.location])
    @ ["steps", int span.steps; "work", int span.work; "seconds", seconds span.seconds]
    @ (if span.depth > 0 then ["depth", int span.depth] else [])
    @ outcome_json span.outcome
    @ (if List.is_empty kept then [] else ["children", Json.Array (List.map (span_json (level + 1)) kept)])
    @ (if span.omitted + extra > 0 then ["omitted", int (span.omitted + extra)] else []))

let json ?(names = no_names) (report : report) =
  let root = report.root in
  let rule_json (rule : rule) =
    Json.Object ([
        "rule", str (rule_label names rule); "origin", str (origin_name rule.origin);
        "attempts", int rule.attempts; "matches", int rule.matches; "rewrites", int rule.successes;
        "conditionFailures", int rule.failed_conditions; "conditionSteps", int rule.condition_steps;
        "growing", int rule.growing]
      @ (if List.is_empty rule.reasons then [] else
           ["conditionReasons", Json.Object (List.map (fun (reason, count) -> reason, int count) rule.reasons)])) in
  let tried = List.filter (fun (rule : rule) -> rule.attempts > 0) report.rules in
  let exhaustion = match exhausted report with
    | None -> []
    | Some span -> ["exhaustion", Json.Object [
        "span", str (kind_name span.kind ^ " " ^ span.label);
        "location", str span.location;
        "message", str (outcome_text span.outcome);
        "hotPath", Json.Array (List.map (fun (step : span) ->
            Json.Object ["kind", str (kind_name step.kind); "label", str step.label; "steps", int step.steps;
                         "detail", str (detail_of step.detail)]) (hot_path span))]] in
  Json.Object ([
      "headline", str (headline report);
      "kind", str (kind_name root.kind); "label", str root.label; "location", str root.location;
      "steps", int root.steps; "seconds", seconds root.seconds;
      "level", str (level_name report.level); "recorded", int report.recorded; "dropped", int report.dropped]
    @ outcome_json root.outcome
    @ ["aggregates", Json.Array (List.map (fun a -> Json.Object [
          "kind", str (kind_name a.kind); "label", str a.label; "calls", int a.calls; "steps", int a.steps;
          "seconds", seconds a.seconds]) (take 32 (aggregates report)));
       "rules", Json.Array (List.map rule_json (top 25 (fun (a : rule) (b : rule) -> compare b.attempts a.attempts) tried));
       "rulesTried", int (List.length tried);
       "cycles", Json.Array (List.map (fun (cycle : cycle) -> Json.Object [
           "kind", str (match cycle.cycle_kind with Loop -> "loop" | Growth -> "growth");
           "rules", Json.Array (List.map str cycle.rules); "occurrences", int cycle.occurrences;
           "example", str cycle.example]) report.cycles)]
    @ exhaustion
    @ (if List.is_empty report.hang then [] else ["hang", Json.Array (List.map str report.hang)])
    @ ["tree", span_json 0 root])
