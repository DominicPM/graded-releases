[@@@warning "+4"]

open Graded
open Graded_wire.Json

type imports = { checked : int; total : int; current : Theory_name.t list }

type discovery = { read : int; found : int; latest : Theory_name.t }

type loading = Discovering of discovery | Importing of imports

type reason = Held of Diagnostic.t | Crashed of Diagnostic.t

type status = {
  source : Source.t;
  generation : int;
  state : Checking_state.document;
  reason : reason option;
  queued_behind : string option;
  loading : loading option;
}

type progress = { source : Source.t; generation : int; commands : (Source.range * Checking_state.command) list }

type standing =
  | Decided of Checking_state.document
  | Outdated of { verdict : Checking_state.verdict; changed : string option }
  | Unchecked

type theory = { state : standing; imports : string list }

type t =
  | Status of status
  | Progress of progress
  | Theories of { generation : int; theories : (string * theory) list }
  | Checks of { finished : int; total : int }

let state value = String (Checking_state.to_string value)

(* How many of the theories a tally's check is checking a status names:
   the earliest begun, which have run longest, and then only how many more
   there are, so that a status stays small however many processors check. *)
let named_theories = 3

let imports_json {checked; total; current} =
  let named = List.map (fun name -> String (Theory_name.to_string name)) (List.take named_theories current) in
  Object ["checked", integer checked; "total", integer total; "current", Array named;
          "more", integer (List.length current - List.length named)]

let discovery_json {read; found; latest} =
  Object ["read", integer read; "found", integer found; "latest", String (Theory_name.to_string latest)]

(* The URI and version of the document a notification describes, and the
   session's generation. *)
let document source generation =
  ["uri", String (Source.uri source); "version", integer (Source.version source); "generation", integer generation]

let reason_json reason =
  let kind, (diagnostic : Diagnostic.t) = match reason with Held diagnostic -> "held", diagnostic | Crashed diagnostic -> "crashed", diagnostic in
  Object ["kind", String kind; "message", String (Lsp_json.sentence diagnostic.message)]

let theory_json (uri, {state = standing; imports}) =
  let name, details = match standing with
    | Decided decided -> state decided, []
    | Outdated {verdict; changed} ->
        state `Outdated, ("verdict", state verdict) :: Option.fold ~none:[] ~some:(fun uri -> ["changed", String uri]) changed
    | Unchecked -> state `Unchecked, [] in
  Object (["uri", String uri; "state", name; "imports", Array (List.map (fun uri -> String uri) imports)] @ details)

let encode = function
  | Status {source; generation; state = decided; reason; queued_behind; loading} ->
      Lsp_json.notification "graded/status" (Object (document source generation @ ["state", state decided]
          @ Option.fold ~none:[] ~some:(fun reason -> ["reason", reason_json reason]) reason
          @ Option.fold ~none:[] ~some:(fun uri -> ["queuedBehind", String uri]) queued_behind
          @ (match loading with
              | Some (Discovering discovery) -> ["discovery", discovery_json discovery]
              | Some (Importing imports) -> ["imports", imports_json imports]
              | None -> [])))
  | Progress {source; generation; commands} ->
      Lsp_json.notification "graded/progress" (Object (document source generation @ [
          "commands", Array (List.map (fun (range, command) ->
              Object ["range", Lsp_json.range range; "state", state command]) commands)]))
  | Theories {generation; theories} ->
      Lsp_json.notification "graded/theories" (Object [
          "generation", integer generation; "theories", Array (List.map theory_json theories)])
  | Checks {finished; total} -> Lsp_json.notification "graded/checks" (Object ["done", integer finished; "total", integer total])
