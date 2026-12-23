(** Proof-producing admission of explicitly selected source representation facts.
    This module does not install a mapping or grant execution authority. *)

val declare : ?control:Search_control.t -> ?world:World.t -> Theory.t -> Native_mapping_spec.t ->
  origin:Source.range option -> Target_mapping_package.t
(** Resolve ordinary arithmetic-model and representation facts. Reconstruct
    their actual definition bodies and check the constructor and representation
    laws. A ground view proves its width equality through ordinary
    simplification; a family, declared over a class context, is checked at its
    dictionaries and has no width until an instance fixes one. Invalid source
    input raises {!Refusal.Refused}; cancellation and resource exhaustion propagate.
    All source facts, definition witnesses and derived proofs remain attached
    to the admitted package.
    A datatype presentation is checked by {!datatype}, an arbitrary-precision
    natural presentation by {!natural}, and a recursion model by
    {!recursion}, or by {!branching} when its first law is a [settle] law. *)

val datatype : ?control:Search_control.t -> ?world:World.t -> Theory.t -> name:Ident.t ->
  source_type:Kernel.simple_type -> presentation:Native_datatype_package.presentation ->
  operations:(Native_datatype_package.operation * Ident.t * Source.range) list ->
  targets:Native_datatype_package.target list -> origin:Source.range option -> Native_datatype_package.entry
(** The presentation {!declare} admits for a datatype. The source type must
    instantiate a checked datatype declaration, and the presented constructors,
    instantiated at it, must be exactly that declaration's constructors. The
    datatype's own exhaustion theorem is the package's evidence. A Boolean's
    reflection must be stated over the source type, and its laws
    [reflection truth = ⊤] and [reflection falsity = ⊥] are proved from its own
    checked equations, so a polarity is never taken from a name. Each
    connective or scan fact must select one theorem, which
    {!Native_datatype_package.make} checks against its short-circuit
    definition; a list's scans answer in the truth values of the one Boolean
    presentation in scope for their result type. Invalid source input raises
    {!Refusal.Refused}. *)

val natural : ?control:Search_control.t -> ?world:World.t -> Theory.t -> name:Ident.t ->
  source_type:Kernel.simple_type -> laws:(Native_natural_package.role * Ident.t * Source.range) list ->
  targets:Native_natural_package.target list -> origin:Source.range option -> Native_natural_package.entry
(** The presentation {!declare} admits for the natural numbers. Each law fact
    must select one theorem, which {!Native_natural_package.make} checks
    against its constructor-anchored definition. The equality law's truth
    value is that of the one Boolean presentation of its result type in scope,
    and the division law's pair the constructor of the one tuple presentation
    of its result, instantiated there; a missing or ambiguous presentation is
    refused. Invalid source input raises {!Refusal.Refused}. *)

val array : ?control:Search_control.t -> ?world:World.t -> Theory.t -> name:Ident.t ->
  source_type:Kernel.simple_type -> wrap:Kernel.term ->
  laws:(Native_array_package.role * Ident.t * Source.range) list ->
  targets:Native_array_package.target list -> origin:Source.range option -> Native_array_package.entry
(** The presentation {!declare} admits for a datatype wrapping a list. The
    written constructor must be the source datatype's only one, and the list
    it wraps a checked datatype of two constructors. Each law fact must select
    one theorem, which {!Native_array_package.make} checks against its
    constructor-anchored definition; the index law's option constructors are
    those of the one option presentation of its result type in scope.
    Invalid source input raises {!Refusal.Refused}. *)

val recursion : ?control:Search_control.t -> ?world:World.t -> Theory.t -> name:Ident.t ->
  source_type:Kernel.simple_type -> relation:Kernel.term ->
  laws:(Native_recursion_package.role * Ident.t * Source.range) list -> origin:Source.range option ->
  Native_recursion_package.entry
(** The recursion model {!declare} admits. The source type must be a checked
    datatype at two distinct type variables, whose three constructors, in
    order, return, recur and make calls; the list type is the one the
    many-call constructor holds, a checked datatype of two constructors. Each
    law fact must select one theorem. {!Native_recursion_package.make} checks
    the constants' types and the laws. Invalid source input raises
    {!Refusal.Refused}. *)

val branching : ?control:Search_control.t -> ?world:World.t -> Theory.t -> name:Ident.t ->
  source_type:Kernel.simple_type -> relation:Kernel.term ->
  laws:(Native_recursion_package.role * Ident.t * Source.range) list -> origin:Source.range option ->
  Native_recursion_package.branching
(** The branching model {!declare} admits. The source type must be a checked
    datatype at three distinct type variables, whose two constructors, in
    order, settle and branch. {!Native_recursion_package.make_branching}
    checks the constants' types and the laws. Invalid source input raises
    {!Refusal.Refused}. *)

val unsigned : ?control:Search_control.t -> ?world:World.t -> ?evaluation:Ident.t -> Theory.t -> name:Ident.t ->
  source_type:Kernel.simple_type -> width:int -> encode:Kernel.term -> decode:Kernel.term ->
  model:Ident.t -> certificate:Ident.t -> requests:Native_mapping_registry.request list ->
  origin:Source.range option -> Native_mapping_registry.entry
(** The ground view {!declare} admits for a static width, from resolved facts.
    An [evaluation] fact is the model's law of finite addition evaluation,
    checked by {!Native_natural_model.make}. *)

val family : ?control:Search_control.t -> ?world:World.t -> ?evaluation:Ident.t -> Theory.t -> name:Ident.t ->
  source_type:Kernel.simple_type -> dictionaries:Kernel.term list -> width:Kernel.term ->
  encode:Kernel.term -> decode:Kernel.term -> model:Ident.t -> certificate:Ident.t ->
  requests:Native_mapping_registry.request list -> origin:Source.range option -> Native_mapping_registry.family
(** The view family {!declare} admits over a class context. *)

val width_equality : ?control:Search_control.t -> ?world:World.t -> Theory.t -> Kernel.term -> int -> Kernel.thm
(** A kernel proof, by the theory's simplifier, that a closed natural term
    equals {!Native_mapping_registry.width_numeral} of the width. Raises
    {!Refusal.Refused} when simplification does not prove it. *)

type refusal =
  | Not_instance  (** The type is not a ground instance of the family's source type. *)
  | Dictionary of string  (** No canonical class dictionary exists at the instance. *)
  | Width of string  (** The width does not evaluate to a provable numeral from 1 to 4096. *)
  | Storage of string  (** Some backend lists no container as wide as the width. *)
  | Evidence of string  (** The instantiated certificate or package fails its checks. *)

val instantiate : ?control:Search_control.t -> ?world:World.t -> Theory.t -> Native_mapping_registry.family ->
  Kernel.simple_type -> (Native_mapping_registry.entry, refusal) result
(** The family's ground package at an actual source type, in the family's
    declaring [theory]. Each class dictionary is the canonical one
    {!Dictionary.resolve} gives at the instance. The width is evaluated by the
    theory's simplifier to a closed numeral, which must lie between 1 and
    4096, and the kernel then proves the width equal to it. Nothing is
    defaulted; cancellation and resource exhaustion propagate. *)
