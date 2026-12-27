(** Explicit checked interfaces for untrusted quotation and certificate adapters.
    Registries belong to immutable theory snapshots; they retain no theory,
    request, callback or process-wide lookup table. *)

type entry = private {
  name : Ident.t;
  handler : string;
  carrier : Kernel.simple_type;
  checker : Kernel.term;
  interpretation : Kernel.term;
  soundness : Kernel.thm;
  terms : (string * Kernel.term) list;
  facts : (string * Kernel.thm) list;
  equations : Kernel.thm list;
  origin : Source.range option;
  procedure : Reflective.t;
  bytes : int;
}
(** A named procedure and explicitly bound quotation vocabulary. Every term
    and fact is closed and admitted; soundness has the exact statement
    required by {!Reflective.create}. Adapter-specific roles still need their
    own semantic validation before use. Grades are retained unchanged. *)

val entry : ?control:Search_control.t -> ?equations:Kernel.thm list ->
  ?definitions:(string * Kernel.thm list) list -> Kernel.signature -> name:Ident.t ->
  handler:string -> carrier:Kernel.simple_type -> checker:Kernel.term ->
  interpretation:Kernel.term -> soundness:Kernel.thm ->
  terms:(string * Kernel.term) list -> facts:(string * Kernel.thm) list ->
  ?origin:Source.range -> unit -> entry
(** Construct a sealed interface. Names are bounded, at most
    {!Reflection_spec.max_roles} vocabulary
    roles and at most 128 explicit closed computation theorems are admitted,
    and the complete syntax of its types, terms and facts
    may use at most 100000 node occurrences and depth 128. Preflight precedes
    structural comparison, including for compact DAGs with huge expansions.
    [definitions] are the own equations the checker reaches
    ({!Reflective.checker_definitions}); they are no part of that syntax
    bound, but count toward the metadata reservation.
    Resource exhaustion and cancellation propagate unchanged. *)

val procedure : entry -> Reflective.t
val term : entry -> string -> Kernel.term
val fact : entry -> string -> Kernel.thm

val validate : ?control:Search_control.t -> Kernel.signature -> entry -> unit
(** Recheck declaration identities in a receiving signature without rebuilding
    the immutable procedure or repeating its admission preflight. *)

type t

val empty : t
val register : ?control:Search_control.t -> t -> entry -> t
(** Add an interface atomically. A name is idempotent only for identical
    evidence, including actual axiom dependencies. A handler and nominal
    carrier head may index several structurally disjoint carrier schemes;
    overlapping schemes are refused rather than selected by import order.
    Scheme variables are independent even when their names coincide, and
    comparison preserves repeated-variable constraints and nominal identities
    without materialising unified types. Comparison work is bounded by the
    existing syntax allowance and polls caller cancellation. Metadata reservations
    in one registry are bounded by 16 MiB. *)

val find : t -> Ident.t -> entry option
val select : ?control:Search_control.t -> t -> handler:string ->
  Kernel.simple_type -> (entry * (Kernel.simple_type * Kernel.type_variable) list) option
(** Indexed lookup by nominal carrier head, followed by bounded one-way type
    matching within its disjoint scheme bucket. Actual type variables remain
    rigid; more than one matching interface is a refusal. A carrier pattern
    must have a concrete type-constructor head.
    Lookup never scans the theory's facts or enumerates other interfaces. *)

val entries : t -> entry list
val merge : ?control:Search_control.t -> t list -> t
val difference : t -> t -> t
val map_origins : (Source.range -> Source.range) -> t -> t
(** Relocate only provenance, preserving identity when nothing changes. No
    old origin is retained by a changed registry. *)

val same_names : t -> t -> bool
(** Whether two registries hold interfaces of the same names. *)

val reserved_bytes : t -> int
(** Conservative reservation for metadata and evidence syntax, excluding
    source snapshots and shared kernel certificate/proof graphs; this is not
    process RSS. Reservation is constant-time and sources are listed separately. *)

val sources : t -> Source.t list
(** Origin snapshots retained by the registry, for existing shared-source
    accounting. Duplicates may be removed by the receiving accounting layer. *)
