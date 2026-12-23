[@@@warning "+4"]

(** The one shape of every failed tool call; see the interface. *)
module J = Graded_wire.Json

module Code = struct
  type t =
    | Argument_invalid
    | Branch_claim_limit
    | Branch_foreign
    | Branch_open
    | Branch_proved
    | Capacity
    | Capacity_saturated
    | Checkpoint_format
    | Checkpoint_source_changed
    | Checkpoint_unresumable
    | Commit_applied
    | Commit_batch
    | Commit_breaks
    | Commit_dependency_changed
    | Commit_destination_changed
    | Commit_documentation
    | Commit_editor
    | Commit_embedded_ml
    | Commit_errors
    | Commit_import_index
    | Commit_importers
    | Commit_indeterminate
    | Commit_key_conflict
    | Commit_links
    | Commit_record_too_large
    | Commit_refused
    | Commit_replacement
    | Commit_source_changed
    | Commit_source_encoding
    | Commit_source_limit
    | Commit_structure
    | Commit_style
    | Commit_text_file
    | Commit_text_file_changed
    | Commit_unsaved
    | Context_stale
    | Handle_in_use
    | Handle_kind
    | Handle_limit
    | Handle_memory_limit
    | Handle_shared
    | Handle_unknown
    | Internal_exception
    | Job_limit
    | Job_no_profile
    | Job_running
    | Operation_failed
    | Request_resource_limit
    | Research_aborted
    | Research_cancelled
    | Research_timeout
    | Research_unavailable
    | Resource_memory_exhausted
    | Resource_memory_pressure
    | Resource_stack_exhausted
    | Response_unencodable
    | Source_context_unavailable
    | Source_unavailable
    | Source_version
    | Workspace_io
    | Diagnostic of string

  let to_string = function
    | Argument_invalid -> "argument.invalid"
    | Branch_claim_limit -> "branch.claim_limit"
    | Branch_foreign -> "branch.foreign"
    | Branch_open -> "branch.open"
    | Branch_proved -> "branch.proved"
    | Capacity -> "capacity"
    | Capacity_saturated -> "capacity.saturated"
    | Checkpoint_format -> "checkpoint.format"
    | Checkpoint_source_changed -> "checkpoint.source_changed"
    | Checkpoint_unresumable -> "checkpoint.unresumable"
    | Commit_applied -> "commit.applied"
    | Commit_batch -> "commit.batch"
    | Commit_breaks -> "commit.breaks"
    | Commit_dependency_changed -> "commit.dependency_changed"
    | Commit_destination_changed -> "commit.destination_changed"
    | Commit_documentation -> "commit.documentation"
    | Commit_editor -> "commit.editor"
    | Commit_embedded_ml -> "commit.embedded_ml"
    | Commit_errors -> "commit.errors"
    | Commit_import_index -> "commit.import_index"
    | Commit_importers -> "commit.importers"
    | Commit_indeterminate -> "commit.indeterminate"
    | Commit_key_conflict -> "commit.key_conflict"
    | Commit_links -> "commit.links"
    | Commit_record_too_large -> "commit.record_too_large"
    | Commit_refused -> "commit.refused"
    | Commit_replacement -> "commit.replacement"
    | Commit_source_changed -> "commit.source_changed"
    | Commit_source_encoding -> "commit.source_encoding"
    | Commit_source_limit -> "commit.source_limit"
    | Commit_structure -> "commit.structure"
    | Commit_style -> "commit.style"
    | Commit_text_file -> "commit.text_file"
    | Commit_text_file_changed -> "commit.text_file_changed"
    | Commit_unsaved -> "commit.unsaved"
    | Context_stale -> "context.stale"
    | Handle_in_use -> "handle.in_use"
    | Handle_kind -> "handle.kind"
    | Handle_limit -> "handle.limit"
    | Handle_memory_limit -> "handle.memory_limit"
    | Handle_shared -> "handle.shared"
    | Handle_unknown -> "handle.unknown"
    | Internal_exception -> "internal.exception"
    | Job_limit -> "job.limit"
    | Job_no_profile -> "job.no_profile"
    | Job_running -> "job.running"
    | Operation_failed -> "operation.failed"
    | Request_resource_limit -> "request.resource_limit"
    | Research_aborted -> "research.aborted"
    | Research_cancelled -> "research.cancelled"
    | Research_timeout -> "research.timeout"
    | Research_unavailable -> "research.unavailable"
    | Resource_memory_exhausted -> "resource.memory_exhausted"
    | Resource_memory_pressure -> "resource.memory_pressure"
    | Resource_stack_exhausted -> "resource.stack_exhausted"
    | Response_unencodable -> "response.unencodable"
    | Source_context_unavailable -> "source.context_unavailable"
    | Source_unavailable -> "source.unavailable"
    | Source_version -> "source.version"
    | Workspace_io -> "workspace.io"
    | Diagnostic code -> code

  let of_string = function
    | "argument.invalid" -> Argument_invalid
    | "branch.claim_limit" -> Branch_claim_limit
    | "branch.foreign" -> Branch_foreign
    | "branch.open" -> Branch_open
    | "branch.proved" -> Branch_proved
    | "capacity" -> Capacity
    | "capacity.saturated" -> Capacity_saturated
    | "checkpoint.format" -> Checkpoint_format
    | "checkpoint.source_changed" -> Checkpoint_source_changed
    | "checkpoint.unresumable" -> Checkpoint_unresumable
    | "commit.applied" -> Commit_applied
    | "commit.batch" -> Commit_batch
    | "commit.breaks" -> Commit_breaks
    | "commit.dependency_changed" -> Commit_dependency_changed
    | "commit.destination_changed" -> Commit_destination_changed
    | "commit.documentation" -> Commit_documentation
    | "commit.editor" -> Commit_editor
    | "commit.embedded_ml" -> Commit_embedded_ml
    | "commit.errors" -> Commit_errors
    | "commit.import_index" -> Commit_import_index
    | "commit.importers" -> Commit_importers
    | "commit.indeterminate" -> Commit_indeterminate
    | "commit.key_conflict" -> Commit_key_conflict
    | "commit.links" -> Commit_links
    | "commit.record_too_large" -> Commit_record_too_large
    | "commit.refused" -> Commit_refused
    | "commit.replacement" -> Commit_replacement
    | "commit.source_changed" -> Commit_source_changed
    | "commit.source_encoding" -> Commit_source_encoding
    | "commit.source_limit" -> Commit_source_limit
    | "commit.structure" -> Commit_structure
    | "commit.style" -> Commit_style
    | "commit.text_file" -> Commit_text_file
    | "commit.text_file_changed" -> Commit_text_file_changed
    | "commit.unsaved" -> Commit_unsaved
    | "context.stale" -> Context_stale
    | "handle.in_use" -> Handle_in_use
    | "handle.kind" -> Handle_kind
    | "handle.limit" -> Handle_limit
    | "handle.memory_limit" -> Handle_memory_limit
    | "handle.shared" -> Handle_shared
    | "handle.unknown" -> Handle_unknown
    | "internal.exception" -> Internal_exception
    | "job.limit" -> Job_limit
    | "job.no_profile" -> Job_no_profile
    | "job.running" -> Job_running
    | "operation.failed" -> Operation_failed
    | "request.resource_limit" -> Request_resource_limit
    | "research.aborted" -> Research_aborted
    | "research.cancelled" -> Research_cancelled
    | "research.timeout" -> Research_timeout
    | "research.unavailable" -> Research_unavailable
    | "resource.memory_exhausted" -> Resource_memory_exhausted
    | "resource.memory_pressure" -> Resource_memory_pressure
    | "resource.stack_exhausted" -> Resource_stack_exhausted
    | "response.unencodable" -> Response_unencodable
    | "source.context_unavailable" -> Source_context_unavailable
    | "source.unavailable" -> Source_unavailable
    | "source.version" -> Source_version
    | "workspace.io" -> Workspace_io
    | code -> Diagnostic code
end

type t = { code : Code.t; error : string; diagnostic : J.t option; errors : J.t list; retryable : bool;
           retry_after : int option; usage : J.t option; trace : J.t option; profile : J.t option; load : J.t option }

exception Failed of t

let make ?diagnostic ?(errors = []) ?(retryable = false) ?retry_after code error =
  {code; error; diagnostic; errors; retryable = retryable || Option.is_some retry_after; retry_after;
   usage = None; trace = None; profile = None; load = None}

let fail ?diagnostic ?retryable ?retry_after code error = raise (Failed (make ?diagnostic ?retryable ?retry_after code error))

let invalid_argument error = fail Code.Argument_invalid error

let of_exception exn =
  let failure code error = Some (make code error) in
  match exn with
  | Failed failure -> Some failure
  | J.Schema {path; message} -> failure Code.Argument_invalid (J.schema_message path message)
  | Graded.Refusal.Refused message -> failure Code.Operation_failed message
  | Sys_error message -> failure Code.Workspace_io message
  | Unix.Unix_error (error, operation, argument) ->
      failure Code.Workspace_io ((if argument = "" then operation else operation ^ " " ^ argument)
                              ^ ": " ^ Unix.error_message error)
  | exn when Graded.Control_exception.confined exn ->
      (match Graded.Control_exception.exhaustion exn with
       | Some {code; message; transient} -> Some (make ~retryable:transient (Code.of_string code) message)
       | None -> failure (Code.of_string Graded.Internal_error.code) (Graded.Internal_error.describe exn))
  | _ -> None

let to_json failure =
  let fields = (["code", J.String (Code.to_string failure.code); "error", J.String failure.error]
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
