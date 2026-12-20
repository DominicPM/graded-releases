(** Extension lifecycle messages. Goals carry references to host-owned syntax
    and assumptions; replies carry a reference that the host must finalise
    against its original goal. *)
type argument = Term of Kernel_request.reference | Facts of Kernel_request.reference list
(** Tags distinguish term references from named theorem bundles. The receiving
    worker checks each reference's kind through the host service. *)

type goal = {
  arguments : argument list;
  context : Kernel_request.reference list;
  assumptions : (string * Kernel_request.reference) list;
  conclusion : Kernel_request.reference;
  bound : World.t;
}

type message =
  | Ready of Ident.t list
  | Checkpoint of int * Ident.t list
  | Advance of int
  | Quote of int
  | Quoted of int * Kernel_request.reference list
  | Quote_failed of int * string
  | Invoke of { id : int; method_name : Ident.t; goal : goal }
  | Returned of int * Kernel_request.reference
  | Failed of int * string
  | Initialiser_failed of int * string
  | Stop
(** [Failed] answers one invocation and leaves the worker serving.
    [Initialiser_failed (stage, reason)] reports that the OCaml initialiser of
    an advanced source stage raised; the worker then exits. *)

val message : message Graded_wire.Codec.t
