[@@@warning "+4"]

(** The one shape of every failed tool call; see the interface. *)
module J = Graded_wire.Json

type t = { code : string; error : string; diagnostic : J.t option; errors : J.t list; retryable : bool;
           retry_after : int option; usage : J.t option; trace : J.t option; profile : J.t option; load : J.t option }

exception Failed of t

let make ?diagnostic ?(errors = []) ?(retryable = false) ?retry_after code error =
  {code; error; diagnostic; errors; retryable = retryable || Option.is_some retry_after; retry_after;
   usage = None; trace = None; profile = None; load = None}

let fail ?diagnostic ?retryable ?retry_after code error = raise (Failed (make ?diagnostic ?retryable ?retry_after code error))

let invalid_argument error = fail "argument.invalid" error

let of_exception exn =
  let failure code error = Some (make code error) in
  match exn with
  | Failed failure -> Some failure
  | J.Schema {path; message} -> failure "argument.invalid" (J.schema_message path message)
  | Failure message | Graded.Kernel.Refused message | Graded.Refusal.Refused message -> failure "operation.failed" message
  | Sys_error message -> failure "workspace.io" message
  | Unix.Unix_error (error, operation, argument) ->
      failure "workspace.io" ((if argument = "" then operation else operation ^ " " ^ argument)
                              ^ ": " ^ Unix.error_message error)
  | exn when Graded.Control_exception.confined exn ->
      (match Graded.Control_exception.exhaustion exn with
       | Some {code; message; transient} -> Some (make ~retryable:transient code message)
       | None -> failure Graded.Internal_error.code (Graded.Internal_error.describe exn))
  | _ -> None

let to_json failure =
  let fields = (["code", J.String failure.code; "error", J.String failure.error]
            @ Option.fold ~none:[] ~some:(fun diagnostic -> ["diagnostic", diagnostic]) failure.diagnostic
            @ (if failure.errors = [] then [] else ["errors", J.Array failure.errors])
            @ (if failure.retryable then ["retryable", J.Bool true] else [])
            @ Option.fold ~none:[] ~some:(fun seconds -> ["retryAfterSeconds", J.integer seconds]) failure.retry_after
            @ Option.fold ~none:[] ~some:(fun usage -> ["usage", usage]) failure.usage
            @ Option.fold ~none:[] ~some:(fun load -> ["load", load]) failure.load) in
  let plain = J.Object fields in
  match failure.trace, failure.profile with
  | None, None -> plain
  | trace, profile ->
      (* Optional diagnostics must not turn the original failure into an
         oversized managed-job result. The ordinary envelope is unchanged. *)
      (try
         let detailed = J.Object (fields
             @ Option.fold ~none:[] ~some:(fun value -> ["trace", value]) trace
             @ Option.fold ~none:[] ~some:(fun value -> ["profile", value]) profile) in
         ignore (J.encoded_size ~max_depth:120 ~max_bytes:(1024 * 1024) detailed);
         detailed
       with J.Unencodable _ | Out_of_memory | Stack_overflow -> plain)
