(** Fail-closed capability checks for consumers that implement only the two
    builtin external-contract providers. This grants no source, native or byte
    certification and does not replace provider/current-context validation. *)
val require_external_entries : ?control:Graded.Search_control.t ->
  backend:string -> consumer:string -> Mapping_entry.t list -> (unit, Problem.t list) result
(** Provider identity is nominal, never inferred from its printed name. Unknown
    providers produce located diagnostics; cancellation and resource exhaustion
    propagate, including on empty selections. Diagnostics are bounded. *)

val require_external : ?control:Graded.Search_control.t ->
  backend:string -> consumer:string -> Mapping.t -> (unit, Problem.t list) result
(** Check every retained generic entry, including providers hidden by the
    compatibility queries for external operations and representations. *)

type support = control:Graded.Search_control.t -> Mapping_entry.t -> (unit, Problem.t list) result
(** A concrete generator's implementation capability, not source admission or
    native correctness evidence. Implementations must recognize actual nominal
    providers and inspect every payload field they use. *)

val require_supported_entries : ?control:Graded.Search_control.t ->
  support:support -> Mapping_entry.t list -> (unit, Problem.t list) result
val require_supported : ?control:Graded.Search_control.t ->
  support:support -> Mapping.t -> (unit, Problem.t list) result
(** Invoke the actual generator's capability hook on every entry with the same
    request control, preserving its diagnostics and locations. Current-context
    provider validation remains a separate mandatory obligation. *)
