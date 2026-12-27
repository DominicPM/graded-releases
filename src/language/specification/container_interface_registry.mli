(** An optional operation of a container interface: [equal_by], [compare_by]
    or [total] of {!Container_interface_spec.t}. *)
type kind = Equal_by | Compare_by | Total

val kind_name : kind -> string
(** The name an adopting request binds the operation to, as [equal_by]. *)

(** An optional operation: a constant at the interface's value type, and
    the closed facts that mention it, among which a derivation recognises
    the laws it needs by their shapes. *)
type operation = private { constant : Kernel.term; laws : Kernel.thm list }

val operation : kind -> value_type:Kernel.simple_type -> parameter:Kernel.simple_type ->
  target_parameter:Kernel.simple_type -> facts:Kernel.thm list -> Kernel.term -> operation
(** [operation kind ~value_type ~parameter ~target_parameter ~facts term]:
    the constant [term] at its instance for the interface, with those of
    [facts] that mention it. [equal_by] has type
    [(α → β → τ) → F α → F β → τ], [compare_by] type
    [(α → β → τ → τ) → F α → F β → τ → τ] and [total] type [F ν → ν], where
    [F α] is [value_type], [α] the [parameter] and [β] the
    [target_parameter], and [τ] and [ν] mention neither. Fails, naming the
    operation, on another term. *)

val restore_operation : constant:Kernel.term -> laws:Kernel.thm list -> operation
(** The operation with exactly these parts, as a theory image recorded one
    {!operation} made. *)

val with_constant : operation -> Kernel.term -> operation
(** The operation at another instance of its constant, with its laws. *)

val mentions : Kernel.term -> Kernel.thm -> bool
(** Whether the conclusion of a fact mentions the constant, at any instance. *)

val result_type : kind -> Kernel.term -> Kernel.simple_type option
(** The type [τ] or [ν] of an operation's results, or [None] when the term's
    type has too few arrows to be of that form. *)

val checked : kind -> value_type:Kernel.simple_type -> parameter:Kernel.simple_type ->
  target_parameter:Kernel.simple_type -> Kernel.term -> Kernel.term option
(** The term at its instance for the interface, as {!operation} takes it, or
    [None] when it is of no such instance. *)

(** Immutable public datatype interface hints. Reuse still reconstructs the
    container and operation compatibility proofs at the requested instance. *)
type entry = private {
  value_type : Kernel.simple_type;
  parameter : Kernel.simple_type;
  target_parameter : Kernel.simple_type;
  mapping : Kernel.term;
  map_equations : Kernel.thm list;
  lifting : Kernel.term;
  related_equations : Kernel.thm list;
  member : Kernel.term;
  member_equations : Kernel.thm list;
  every : Kernel.term;
  every_equations : Kernel.thm list;
  monotone : Kernel.thm list;
      (** Monotonicity laws of the universal predicate and the relation lift,
          each [⊢ ∀vs. (∀x̄. P x̄ ⇒ Q x̄) ⇒ op a[P] ⇒ op a[Q]], where [op] is a
          constant and [a[P]] and [a[Q]] are its arguments, which differ
          only in one position, the variable [P] or [Q] there. *)
  invariance : Kernel.thm option;
      (** For a comprehension of a certified host type, the invariance of
          its predicate under the host's public map,
          [⊢ ∀f v. P (map f v) = P v], from which reuse recertifies the
          comprehension as a container ({!Container_comprehension}); the
          equations then state each operation of [rep v] through the host's
          public operation, one equation each. [None] for a datatype. *)
  equal_by : operation option;
  compare_by : operation option;
  total : operation option;
}

val make : ?invariance:Kernel.thm -> ?equal_by:operation -> ?compare_by:operation -> ?total:operation -> Kernel.signature -> value_type:Kernel.simple_type -> parameter:Kernel.simple_type ->
  target_parameter:Kernel.simple_type -> mapping:Kernel.term -> map_equations:Kernel.thm list ->
  lifting:Kernel.term -> related_equations:Kernel.thm list -> member:Kernel.term ->
  member_equations:Kernel.thm list -> every:Kernel.term -> every_equations:Kernel.thm list ->
  monotone:Kernel.thm list -> entry
(** Check nominal signature membership, operation types, independent target
    variables and closed equation hints. This metadata alone certifies no
    representability, productivity, preservation or membership property.
    The monotonicity laws are closed theorems of the signature, so they are
    checked facts however they are used. So are the optional operations
    and their laws, whose types are checked against the interface as by
    {!operation}. *)

val optional : entry -> kind -> operation option
(** The entry's optional operation of that kind, if it records one. *)

val instance : entry -> kind -> value_type:Kernel.simple_type -> target_parameter:Kernel.simple_type -> operation option
(** The entry's optional operation of that kind at [value_type], an instance
    of the entry's own found by {!find}, with the type variable
    [target_parameter] for the entry's target parameter; the operation's
    other type variables are renamed apart from both. Its laws are kept as
    recorded, polymorphic. *)

val validate : Kernel.signature -> entry -> unit
(** Recheck an existing hint bundle against the signature receiving it. *)

type state
val empty : state
val entries : state -> entry list
val register : state -> entry -> state
val find : state -> value_type:Kernel.simple_type -> parameter:Kernel.simple_type -> entry option
val merge : state list -> state
val difference : state -> state -> state

val same_entries : state -> state -> bool
(** Whether two states hold the same interfaces, by key and alike. *)
