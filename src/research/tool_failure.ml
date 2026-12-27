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
    | Commit_build_mismatch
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
    | Commit_read_only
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
    | Handle_lost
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
    | Research_authority_lost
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
    | Commit_build_mismatch -> "commit.build_mismatch"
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
    | Commit_read_only -> "commit.read_only"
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
    | Handle_lost -> "handle.lost"
    | Handle_unknown -> "handle.unknown"
    | Internal_exception -> "internal.exception"
    | Job_limit -> "job.limit"
    | Job_no_profile -> "job.no_profile"
    | Job_running -> "job.running"
    | Operation_failed -> "operation.failed"
    | Request_resource_limit -> "request.resource_limit"
    | Research_aborted -> "research.aborted"
    | Research_authority_lost -> "research.authority_lost"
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

  let all =
    [Argument_invalid; Branch_claim_limit; Branch_foreign; Branch_open; Branch_proved; Capacity;
     Capacity_saturated; Checkpoint_format; Checkpoint_source_changed; Checkpoint_unresumable;
     Commit_applied; Commit_batch; Commit_breaks; Commit_build_mismatch; Commit_dependency_changed;
     Commit_destination_changed; Commit_documentation; Commit_editor; Commit_embedded_ml; Commit_errors;
     Commit_import_index; Commit_importers; Commit_indeterminate; Commit_key_conflict; Commit_links;
     Commit_read_only; Commit_record_too_large; Commit_refused; Commit_replacement; Commit_source_changed;
     Commit_source_encoding; Commit_source_limit; Commit_structure; Commit_style; Commit_text_file;
     Commit_text_file_changed; Commit_unsaved; Context_stale; Handle_in_use; Handle_kind; Handle_limit;
     Handle_lost; Handle_memory_limit; Handle_shared; Handle_unknown; Internal_exception; Job_limit; Job_no_profile;
     Job_running; Operation_failed; Request_resource_limit; Research_aborted; Research_authority_lost;
     Research_cancelled; Research_timeout; Research_unavailable; Resource_memory_exhausted;
     Resource_memory_pressure; Resource_stack_exhausted; Response_unencodable; Source_context_unavailable;
     Source_unavailable; Source_version; Workspace_io]

  (* The reading of each wire text, from the one spelling [to_string] gives;
     built once as the module starts, and only read thereafter. *)
  let named = let table = Hashtbl.create 64 in List.iter (fun code -> Hashtbl.replace table (to_string code) code) all; table

  let of_string text = match Hashtbl.find_opt named text with
    | Some code -> code
    | None -> Diagnostic text
end

module Outcome = struct
  type t = Failed | Exhausted | Timeout | Cancelled | Defect | Refused

  let to_string = function
    | Failed -> "failed"
    | Exhausted -> "exhausted"
    | Timeout -> "timeout"
    | Cancelled -> "cancelled"
    | Defect -> "defect"
    | Refused -> "refused"

  let all = [Failed; Exhausted; Timeout; Cancelled; Defect; Refused]
end

type t = { code : Code.t; error : string; diagnostic : J.t option; errors : J.t list; retryable : bool;
           retry_after : int option; exhausted : bool; usage : J.t option; trace : J.t option; profile : J.t option;
           load : J.t option }

exception Failed of t

let make ?diagnostic ?(errors = []) ?(retryable = false) ?retry_after ?(exhausted = false) code error =
  {code; error; diagnostic; errors; retryable = retryable || Option.is_some retry_after; retry_after; exhausted;
   usage = None; trace = None; profile = None; load = None}

let fail ?diagnostic ?retryable ?retry_after code error = raise (Failed (make ?diagnostic ?retryable ?retry_after code error))

(* Each code's outcome is listed, so that a code added to [Code.t] must be
   classified here before it compiles. *)
let outcome failure : Outcome.t = match failure.code with
  | Diagnostic _ -> if failure.exhausted then Outcome.Exhausted else Outcome.Failed
  | Request_resource_limit | Resource_memory_exhausted | Resource_stack_exhausted -> Outcome.Exhausted
  | Commit_breaks | Commit_documentation | Commit_errors | Commit_importers | Commit_links | Commit_structure
  | Commit_style | Operation_failed -> Outcome.Failed
  | Research_timeout -> Outcome.Timeout
  | Research_aborted | Research_authority_lost | Research_cancelled | Commit_indeterminate -> Outcome.Cancelled
  | Internal_exception -> Outcome.Defect
  | Argument_invalid | Branch_claim_limit | Branch_foreign | Branch_open | Branch_proved | Capacity
  | Capacity_saturated | Checkpoint_format | Checkpoint_source_changed | Checkpoint_unresumable | Commit_applied
  | Commit_batch | Commit_build_mismatch | Commit_dependency_changed | Commit_destination_changed | Commit_editor
  | Commit_embedded_ml | Commit_import_index | Commit_key_conflict | Commit_read_only | Commit_record_too_large
  | Commit_refused | Commit_replacement | Commit_source_changed | Commit_source_encoding | Commit_source_limit
  | Commit_text_file | Commit_text_file_changed | Commit_unsaved | Context_stale | Handle_in_use | Handle_kind
  | Handle_limit | Handle_lost | Handle_memory_limit | Handle_shared | Handle_unknown | Job_limit | Job_no_profile
  | Job_running | Research_unavailable | Resource_memory_pressure | Response_unencodable
  | Source_context_unavailable | Source_unavailable | Source_version | Workspace_io -> Outcome.Refused

let invalid_argument error = fail Code.Argument_invalid error

let of_exception exn =
  let failure code error = Some (make code error) in
  match exn with
  | Failed failure -> Some failure
  | J.Schema {path; message} -> failure Code.Argument_invalid (J.schema_message path message)
  | Graded.Refusal.Refused {origin; reason = message} ->
      (match origin with
       | Fault -> failure (Code.of_string Graded.Internal_error.code) (Graded.Internal_error.describe exn)
       | Kernel_condition | Grade_exceeded | Not_applicable -> failure Code.Operation_failed message)
  | Sys_error message -> failure Code.Workspace_io message
  | Unix.Unix_error (error, operation, argument) ->
      failure Code.Workspace_io ((if argument = "" then operation else operation ^ " " ^ argument)
                              ^ ": " ^ Unix.error_message error)
  | exn when Graded.Control_exception.confined exn ->
      (match Graded.Control_exception.exhaustion exn with
       | Some {code; message; transient} -> Some (make ~retryable:transient ~exhausted:true (Code.of_string code) message)
       | None -> failure (Code.of_string Graded.Internal_error.code) (Graded.Internal_error.describe exn))
  | _ -> None

let to_json failure =
  let fields = (["code", J.String (Code.to_string failure.code); "outcome", J.String (Outcome.to_string (outcome failure));
                 "error", J.String failure.error]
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
