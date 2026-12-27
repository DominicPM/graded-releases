[@@@warning "+4"]

(** Protocol positions are UTF-16; the document engine owns byte coordinates. *)
open Graded
open Graded_wire.Json

let position (p : Source.position) = Object ["line", integer p.line; "character", integer p.character]

let read_position json : Source.position =
  {line = as_integer (member "line" json); character = as_integer (member "character" json)}

(* A range in a theory's source as a client sees it: one held from a
   check a recheck superseded without changing the interface is shown where
   it now lies ({!Source_forwarding}). *)
let forwarded_range (r : Source.range) = Object [
    "start", position (Source.position r.source r.start);
    "end", position (Source.position r.source r.stop)]

let range r = forwarded_range (Source_forwarding.forward r)

let cite (r : Source.range) =
  let r = Source_forwarding.forward r in
  let path = Workspace.display (Source.uri r.source) in
  let name = match String.rindex_opt path '/' with
    | Some i -> String.sub path (i + 1) (String.length path - i - 1) | None -> path in
  let p = Source.position r.source r.start in
  Printf.sprintf "%s:%d:%d" name (p.line + 1) (p.character + 1)

let sentence text =
  let text = String.trim text in
  (* An internal operation name such as [Source.offset:] or [accept_tac:]
     means nothing to an author; the explanation after it does. *)
  let internal name = name <> "" && String.for_all (function
      | 'A'..'Z' | 'a'..'z' | '0'..'9' | '_' | '.' -> true | _ -> false) name
      && (String.contains name '_' || String.contains name '.') in
  let text = match String.index_opt text ':' with
    | Some index when internal (String.sub text 0 index) && index + 1 < String.length text && text.[index + 1] = ' ' ->
        String.trim (String.sub text (index + 1) (String.length text - index - 1))
    | _ -> text in
  if text = "" then text else
  let text = String.capitalize_ascii text in
  (* Lines after the first quote material, such as compiler output or a
     usage summary, which a full stop would not end. *)
  if String.contains text '\n' then text else
  match text.[String.length text - 1] with '.' | '?' | '!' -> text | _ -> text ^ "."

let location r =
  let r = Source_forwarding.forward r in
  Object ["uri", String (Source.uri r.Source.source); "range", forwarded_range r]

(* Proof observations are bounded at their source, but extension-supplied
   details need not be. Keep protocol messages readable and bounded too,
   without rewriting an author's source or replacing mathematical text. *)
let bounded_diagnostic text =
  let limit = 32 * 1024 in
  if String.length text <= limit then text else
  let marker = "\n[diagnostic details truncated]" in
  Text.prefix ~bytes:(limit - String.length marker) text ^ marker

let diagnostic ~related (diagnostic : Diagnostic.t) =
  let detail = function
    | Diagnostic.Expected_actual {expected; actual} -> "Expected: " ^ expected ^ "\nActual: " ^ actual
    | Candidates names -> "Candidates: " ^ String.concat ", " (List.map fst names)
    | Goals goals -> "Remaining goals:\n" ^ String.concat "\n" goals
    | Proof_state goals -> "Remaining goals:\n" ^ String.concat "\n" (List.map (fun goal -> goal.Diagnostic.conclusion) goals)
    | Explanation text -> text in
  let message = bounded_diagnostic (String.concat "\n" (sentence diagnostic.message :: List.map detail diagnostic.details)) in
  (* A client fades a range that nothing needs, and a hint is the severity
     it expects for it and for advice. *)
  let presentation = Diagnostic.presentation diagnostic.code in
  let fading = presentation = Diagnostic.Unnecessary in
  let severity = match presentation, diagnostic.severity with
    | (Advice | Unnecessary), _ -> 4
    | (Plain | Performance), Error -> 1 | (Plain | Performance), Warning -> 2 | (Plain | Performance), Information -> 3 in
  let fields = ["range", range diagnostic.primary; "severity", integer severity;
                "source", String "graded"; "code", String (Diagnostic.code_name diagnostic.code); "message", String message]
               @ (if fading then ["tags", Array [integer 1]] else []) in
  let information = if related then List.map (fun (item : Diagnostic.related) ->
      Object ["location", location item.range; "message", String (bounded_diagnostic (sentence item.message))]) diagnostic.related else [] in
  Object (if information = [] then fields else ("relatedInformation", Array information) :: fields)

let response id result = Object ["jsonrpc", String "2.0"; "id", id; "result", result]

type error_code =
  | Parse_error
  | Invalid_request
  | Method_not_found
  | Invalid_params
  | Internal_error
  | Server_not_initialized
  | Request_cancelled
  | Content_modified
  | Request_failed

let error_number = function
  | Parse_error -> -32700
  | Invalid_request -> -32600
  | Method_not_found -> -32601
  | Invalid_params -> -32602
  | Internal_error -> -32603
  | Server_not_initialized -> -32002
  | Request_cancelled -> -32800
  | Content_modified -> -32801
  | Request_failed -> -32803

let error id code message = Object ["jsonrpc", String "2.0"; "id", id;
    "error", Object ["code", integer (error_number code); "message", String message]]

let notification method_ params = Object ["jsonrpc", String "2.0"; "method", String method_; "params", params]

type severity = Error | Warning | Info | Log

let log severity text =
  let number = match severity with Error -> 1 | Warning -> 2 | Info -> 3 | Log -> 4 in
  notification "window/logMessage" (Object ["type", integer number; "message", String text])
