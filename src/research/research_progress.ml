[@@@warning "+4"]

(** What one research operation is doing while it loads theories; see the interface. *)
open Graded
module J = Graded_wire.Json

type state = Queued | Checking | Surveying | Awaiting of string

type entry = {
  state : state;
  commands : int;
  command : (int * string) option;  (* The line, from zero, and the first line of the command being checked. *)
  warnings : Diagnostic.t list;  (* What the theory's check has warned about so far, latest first. *)
  since : Deadline.timer;  (* When the theory entered its state. *)
  latest : Deadline.timer;  (* When it last reported anything. *)
}

type t = {
  lock : Mutex.t;
  theories : (string, entry) Hashtbl.t;  (* By name, the theories under way. *)
  mutable checked : int;
  mutable closure : int;  (* The theories of the loads' closures, over every load. *)
  mutable failed : string list;  (* The theories whose checks failed, latest first. *)
  mutable holder : string option;  (* Whose hold on the theory lock is awaited. *)
  mutable discovery : (int * int * string) option;  (* How far discovery has read, until the closure is known. *)
  mutable recorded : bool;
}

let create () =
  {lock = Mutex.create (); theories = Hashtbl.create 16; checked = 0; closure = 0; failed = []; holder = None;
   discovery = None; recorded = false}

(* The warnings kept for each theory: a check that warns more says so
   once it has finished. *)
let kept_warnings = 5

(* A warning is kept once, the first time it is given. Once as many are
   kept as reported, a misread name displaces the earliest warning of
   another kind, since it says first why a check is slow. *)
let warned entry (warning : Diagnostic.t) =
  let same (kept : Diagnostic.t) =
    kept.code = warning.code && kept.message = warning.message
    && Source.uri kept.primary.source = Source.uri warning.primary.source
    && kept.primary.start = warning.primary.start && kept.primary.stop = warning.primary.stop in
  let rec without_earliest_other = function
    | [] -> None
    | kept :: rest -> match without_earliest_other rest with
      | Some rest -> Some (kept :: rest)
      | None -> if Research_diagnostic.misreading kept then None else Some rest in
  if List.exists same entry.warnings then entry
  else if List.length entry.warnings < kept_warnings then {entry with warnings = warning :: entry.warnings}
  else if not (Research_diagnostic.misreading warning) then entry
  else match without_earliest_other entry.warnings with
    | Some rest -> {entry with warnings = warning :: rest}
    | None -> entry

(* What a theory has warned about, those saying that a name was misread first. *)
let warnings entry = Research_diagnostic.misreadings_first (List.rev entry.warnings)

(* Longer first lines of a command are cut, as a heading says no more than it needs. *)
let heading_bytes = 100

let locate (range : Source.range) =
  let text = Source.text range.source in
  let rec first_line_end offset =
    if offset = range.stop || text.[offset] = '\n' then offset
    else first_line_end (offset + 1) in
  let stop = first_line_end range.start in
  let first = String.sub text range.start (stop - range.start) in
  (Source.position range.source range.start).line, Text.truncate ~bytes:heading_bytes (String.trim first)

let record progress (activity : Theory_loader.activity) =
  Mutex.protect progress.lock (fun () ->
      progress.recorded <- true;
      let fresh state =
        {state; commands = 0; command = None; warnings = []; since = Deadline.start (); latest = Deadline.start ()} in
      (* A theory reports from the processor it is checked on; one found in
         another state, or not at all, is taken to be checking. A theory
         surveyed past its failures goes on reporting while surveyed. *)
      let update theory change =
        let key = Theory_name.to_string theory in
              let entry = match Hashtbl.find_opt progress.theories key with
              | Some entry when entry.state = Checking || entry.state = Surveying -> {entry with latest = Deadline.start ()}
              | _ -> fresh Checking in
        Hashtbl.replace progress.theories key (change entry) in
      match activity with
      | Discovering {read; found; latest} -> progress.discovery <- Some (read, found, Theory_name.to_string latest)
      | Closure count -> progress.discovery <- None; progress.closure <- progress.closure + count
      | Queued theory -> Hashtbl.replace progress.theories (Theory_name.to_string theory) (fresh Queued)
      | Checking theory -> Hashtbl.replace progress.theories (Theory_name.to_string theory) (fresh Checking)
      | Commands (theory, commands, next) ->
          update theory (fun entry -> {entry with commands; command = Option.map locate next})
      | Warned (theory, warning) -> update theory (fun entry -> warned entry warning)
      | Awaiting (theory, requester) ->
          Hashtbl.replace progress.theories (Theory_name.to_string theory) (fresh (Awaiting requester))
      | Finished theory -> Hashtbl.remove progress.theories (Theory_name.to_string theory)
      | Checked _ -> progress.checked <- progress.checked + 1
      | Check_failed theory -> progress.failed <- Theory_name.to_string theory :: progress.failed
      | Surveying (theory, commands, next) ->
          let key = Theory_name.to_string theory in
          (* What the theory warned about while checked stays reported. *)
          let entry = match Hashtbl.find_opt progress.theories key with
            | Some entry when entry.state = Surveying -> {entry with latest = Deadline.start ()}
            | Some entry -> {(fresh Surveying) with warnings = entry.warnings}
            | None -> fresh Surveying in
          Hashtbl.replace progress.theories key {entry with commands; command = Option.map locate next}
      | Waiting holder -> progress.holder <- Some holder
      | Acquired _ -> progress.holder <- None)

(* Those on a processor first. *)
let rank = function Checking -> 0 | Surveying -> 1 | Awaiting _ -> 2 | Queued -> 3

(* The theories under way, those on a processor first, then by name. *)
let under_way progress =
  Hashtbl.fold (fun name entry theories -> (name, entry) :: theories) progress.theories []
  |> List.sort (fun (a, left) (b, right) -> match Int.compare (rank left.state) (rank right.state) with
      | 0 -> String.compare a b
      | order -> order)

(* What a theory not on a processor waits for. *)
let waits_for name = function
  | Queued -> Some (Research_environment.processor_for (Theory_name.of_string name))
  | Awaiting requester -> Some (Research_environment.check_of requester (Theory_name.of_string name))
  | Checking | Surveying -> None

let seconds timer = J.integer (int_of_float (Deadline.elapsed timer))

let json progress = Mutex.protect progress.lock (fun () ->
    if not progress.recorded then J.Null else
      let theories = under_way progress in
      let at entry =
        (if entry.commands > 0 then ["commands", J.integer entry.commands] else [])
        @ (match entry.command with
            | Some (line, heading) -> ["line", J.integer line; "command", J.String heading]
            | None -> []) in
      let warned entry = match warnings entry with
        | [] -> []
        | warnings -> ["warnings", J.Array (List.map Research_diagnostic.render warnings)] in
      let describe (name, entry) =
        let state, fields = match entry.state with
          | Checking -> "checking", at entry @ warned entry
          | Surveying -> "surveying", at entry @ warned entry
          | Queued -> "queued", ["for", J.String (Option.get (waits_for name Queued))]
          | Awaiting requester ->
              "awaiting", ["for", J.String (Option.get (waits_for name entry.state)); "holder", J.String requester] in
        J.Object (["theory", J.String name; "state", J.String state; "seconds", seconds entry.since;
                   "quietSeconds", seconds entry.latest] @ fields) in
      let activity =
        if Option.is_some progress.holder then "waiting"
        else if Option.is_some progress.discovery then "discovering"
              else match theories with
              | (_, {state = Checking; _}) :: _ -> "checking"
              | (_, {state = Surveying; _}) :: _ -> "surveying"
              | (_, {state = Queued | Awaiting _; _}) :: _ -> "waiting"
              | [] -> "checked" in
      J.Object (["activity", J.String activity; "theories", J.Array (List.map describe theories)]
                @ (match progress.discovery with
                    | Some (read, found, latest) ->
                        ["discovery", J.Object ["read", J.integer read; "found", J.integer found; "latest", J.String latest]]
                    | None -> [])
                @ (if progress.closure > 0 then ["closureTheories", J.integer progress.closure] else [])
                @ (if progress.checked > 0 then ["checkedTheories", J.integer progress.checked] else [])
                @ (if progress.failed = [] then []
                   else ["failedTheories", J.Array (List.rev_map (fun name -> J.String name) progress.failed)])
                @ (match progress.holder with
                    | Some holder -> ["lock", J.Object ["for", J.String "the theory lock"; "holder", J.String holder]]
                    | None -> [])))

let text progress = Mutex.protect progress.lock (fun () ->
    if not progress.recorded then None else
      let theories = under_way progress in
      let in_state state = List.filter (fun (_, entry) -> rank entry.state = rank state) theories in
      let shown items =
        let first = List.filteri (fun index _ -> index < 3) items in
        String.concat ", " first ^ (if List.length items > 3 then Printf.sprintf " and %d more" (List.length items - 3) else "") in
      let located state = List.map (fun (name, entry) ->
          match entry.command with
          | Some (line, _) when entry.commands > 0 ->
              Printf.sprintf "%s (%d commands, line %d for %d s)" name entry.commands line
                (int_of_float (Deadline.elapsed entry.latest))
          | _ -> name) (in_state state) in
      let checking = located Checking and surveying = located Surveying in
      let waiting = List.filter_map (fun (name, entry) -> waits_for name entry.state)
          (in_state (Awaiting "") @ in_state Queued) in
      let parts =
        (match progress.holder with Some holder -> ["waiting for the theory lock, held by " ^ holder] | None -> [])
        @ (match progress.discovery with
            | Some (read, found, latest) ->
                [Printf.sprintf "discovering imports: %d of the %d theories found so far read, %s last" read found latest]
            | None -> [])
        @ (if checking = [] then [] else ["checking " ^ shown checking])
        @ (if surveying = [] then [] else ["checking past their failures " ^ shown surveying])
        (* A warning of a theory on a processor, a misread name before
           anything else, may say why its check is slow. *)
        @ (let warned = List.filter_map (fun (name, entry) -> match warnings entry with
            | warning :: _ -> Some (name, warning)
            | [] -> None) (in_state Checking @ in_state Surveying) in
           let first = match List.find_opt (fun (_, warning) -> Research_diagnostic.misreading warning) warned with
             | Some found -> Some found
             | None -> List.nth_opt warned 0 in
           match first with
           | Some (name, warning) -> [name ^ " warned: " ^ Research_diagnostic.text warning]
           | None -> [])
        @ (if waiting = [] then [] else ["waiting for " ^ shown waiting])
        @ (if progress.checked = 0 then []
           else if progress.closure > 0 then [Printf.sprintf "%d of %d theories checked" progress.checked progress.closure]
           else [Printf.sprintf "%d theories checked" progress.checked])
        @ (match List.rev progress.failed with
            | [] -> []
            | failed -> [Printf.sprintf "%d failed: %s" (List.length failed) (shown failed)]) in
      Some (if parts = [] then "loading" else String.concat "; " parts))
