(** Versioned JSON requests for the checked kernel service. Payload schemas
    describe operations and references; no payload contains a kernel object. *)

(** A request, indexed by the result its reply carries. *)
type _ request =
  | Batch : Kernel_request.operation list -> Kernel_request.reference list list request
      (** The references each operation produced, in order. *)
  | Inspect : Kernel_request.reference -> Kernel_service.description request
      (** An object's immediate parts, by new references. *)
  | Kinds : Kernel_request.reference list -> Kernel_service.kind list request
      (** The kind of each reference, in order. *)
  | Render : Kernel_request.reference -> string request
      (** An object as text in the notation of the current theory. *)

val reply : 'a request -> 'a Graded_wire.Codec.t
(** The schema of a request's result, by which a client reads its reply. *)

val world : World.t Graded_wire.Codec.t
(** A world by its stable name. *)

val reference : Kernel_request.reference Graded_wire.Codec.t

val operation : Kernel_request.operation Graded_wire.Codec.t

val encode_request : id:int -> 'a request -> Graded_wire.Json.t

val handle : ?max_steps:int -> ?poll:(unit -> unit) ->
  Kernel_service.t -> Graded_wire.Json.t -> Graded_wire.Json.t
(** Reject malformed envelopes and unsupported versions before executing a
    request. Errors contain stable codes and the failing batch step if known.
    Host computation is limited to [max_steps] work charges (default one
    million); referenced and produced syntax is limited to 65,536 unfolded
    nodes plus name bytes, and depth 256; rendered output is capped at 128 KiB.
    [poll] runs during traversal and may raise to cancel
    or enforce a deadline. Such exceptions propagate, preserving rollback,
    as do control exceptions ({!Control_exception.is_control}); every other
    exception, such as {!Internal_error.Violated}, becomes an error response
    under {!Internal_error.code} with {!Internal_error.describe}'s text. *)
