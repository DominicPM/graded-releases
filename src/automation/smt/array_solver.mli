(** The checked descriptor of a registered total-array interface, by which
    the engine route of [smt] quotes stores and constant arrays and replays
    reads. Each law is the interface's source theorem instantiated at actual
    operands through the kernel's rules; no index distinctness,
    extensionality witness or element inhabitant is guessed. *)

type limits = { syntax : int; depth : int; bytes : int; reads : int; lemmas : int }
val default_limits : limits

type t
(** A source-free descriptor retaining only the actual update term and checked
    law templates. It retains no theory, registry, source, signature or control. *)

val create : ?limits:limits ->
  ?instantiation:(Kernel.simple_type * Kernel.type_variable) list ->
  control:Search_control.t -> signature:Kernel.signature -> Reflection_registry.entry -> t
(** Bind handler [arrays], term role [update] (possibly applied to closed
    dictionary arguments), and closed fact roles [read_same]
    and [read_other]. Their exact universally quantified schemas, nominal
    operation, fixed dictionary prefix and typed operands are checked. Registry
    type instantiation is preflighted before expansion and applies only to the
    registration's own carrier/term vocabulary. Partial applications and stores
    are not reads: an observed source read must have the complete dictionary
    prefix required by its checked source schemas. Law theorem schemes are
    instantiated independently from actual operands. Optional term role
    [constant] (possibly applied to closed dictionary arguments) comes with fact
    [read_constant], exactly the closed source scheme
    [forall v j. constant v j = v]; one is refused without the other. Its
    nominal operation, dictionary arity, operands and entry and index types
    are checked as for [update]; it gives constant arrays to
    {!constant_array} and {!read_constant}.
    The generic reflective procedure is not
    invoked: proof authority comes from these actual source law theorems. *)

(** {2 Reading a descriptor}

    The checked vocabulary of a descriptor, for a quotation that replays
    certificates about reads, stores and constant arrays. Recognition is by
    the bound operations, with their complete dictionary prefixes, at the
    admitted carrier, never by a declaration name; partial applications and
    other instances are not recognised. The laws are the source theorems
    instantiated at actual operands. *)

val carrier : t -> Kernel.simple_type
(** The admitted array carrier, after the registry instantiation. *)

val dictionaries : t -> Kernel.simple_type list
(** The types of the dictionaries that the bound update role leaves
    unapplied, at the admitted carrier, in order: a store of the carrier
    supplies them, as the decidable equality of its index type. Empty when
    the role is bound at its complete dictionary prefix. *)

val binds_constant : t -> bool
(** Whether the interface binds the optional constant role. *)

val store : control:Search_control.t -> t -> Kernel.term -> (Kernel.term * Kernel.term * Kernel.term) option
(** [store descriptor term] is [Some (array, index, entry)] when [term] is a
    complete store of the bound update at an array of the carrier. *)

val constant_array : control:Search_control.t -> t -> Kernel.term -> Kernel.term option
(** [constant_array descriptor term] is [Some entry] when [term] is the bound
    constant role, with its complete dictionary prefix, applied to [entry]
    at the carrier; [None] without the role. *)

val read_same : ?limits:limits -> control:Search_control.t -> t -> Kernel.term -> Kernel.thm
(** [read_same descriptor read], for a [read] of a complete store at its own
    index, is the [read_same] law instantiated at its operands: [read = entry]. *)

val read_other : ?limits:limits -> control:Search_control.t -> t -> Kernel.term -> Kernel.thm
(** [read_other descriptor read], for a [read] of a complete store of [array]
    at the index [index] read at [j], is the [read_other] law instantiated
    at its operands, with its guard as the source states it:
    [¬(j = index) ⇒ read = array j]. *)

val read_constant : ?limits:limits -> control:Search_control.t -> t -> Kernel.term -> Kernel.thm
(** [read_constant descriptor read], for a [read] of a constant array of the
    bound constant role at an index, is the [read_constant] law instantiated
    at its operands: [read = entry]. Refused when the interface binds no
    constant role. *)
