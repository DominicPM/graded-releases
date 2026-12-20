(** Bound expanded quoted syntax before substituting a polymorphic interface.
    Type substitutions are simultaneous; replacements are not substituted a
    second time. Sharing does not bypass the expanded node or label bounds. *)

type limits = { nodes : int; depth : int; bytes : int }
val default_limits : limits
(** 100000 expanded nodes, depth 128 and 16 MiB of labels. *)

type usage = private { nodes_used : int; depth_used : int; bytes_used : int }
val empty_usage : usage
(** Integer-only cumulative accounting; no syntax or callback is retained. *)

exception Limit_exceeded of string

val check : ?limits:limits ->
  ?types:(Kernel.simple_type * Kernel.type_variable) list ->
  step:(unit -> unit) -> Kernel.term list -> unit
(** Inspect the substituted shape without constructing it. Bound and validate
    at most 128 distinct type-substitution keys before inspecting roots.
    Invalid bounds/duplicate keys raise [Invalid_argument]; exceeded syntax
    bounds raise [Limit_exceeded]. Caller faults and budgets propagate.
    The callback and input syntax are not retained after return. *)

val measure : ?limits:limits ->
  ?types:(Kernel.simple_type * Kernel.type_variable) list -> ?initial:usage ->
  step:(unit -> unit) -> Kernel.term list -> usage
(** Validate as {!check}, adding new expanded syntax to [initial]. The
    aggregate node/label totals and maximum depth must fit the receiving
    bounds, even if a later call supplies smaller bounds. Failed measurements
    leave the prior immutable accounting unchanged. *)
