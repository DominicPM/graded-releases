(** The deriving driver: the built-in handlers, the registration of
    [derivation] declarations, and the derivations a [deriving] request
    asks for.

    Nothing here names a library constant. A handler is reached only through
    a registration, which supplies and checks the vocabulary it uses, and a
    request names registrations, not handlers. *)

open Kernel

val handlers : (module Derivation_handler.S) list
(** The built-in handlers, by the names a [derivation] declaration writes
    after [by]. *)

val register : Environment.t -> scope:Namespace.t -> type_class:Type_class.t option -> Derivation_spec.registration ->
  facts:thm list -> Derivation_registry.registration
(** Check a [derivation] declaration and record its registration: the
    handler must exist, each of its roles must be bound exactly once and no
    other, and the handler must accept the terms and the facts cited, which
    are given resolved, in the order written. [type_class] is the class the
    declaration names, if it names one. Diagnostics spell terms as [scope]
    does. *)

val obligation :
  Environment.t -> scope:Namespace.t -> resolve:(hole:simple_type -> simple_type -> term) -> Derivation_spec.request -> term
(** The invariance a request at a comprehension type proves after [by]:
    for the map it adopts, [∀f value. P (map_H f value) = P value], with
    [map_H] the public map [resolve] gives for the host type in the map's
    live parameter (see {!Functor_derivation.comprehension_obligation}).
    A request at a datatype, or one adopting no map, is refused. *)

val derive :
  ?invariance:thm -> Environment.t -> scope:Namespace.t -> type_class:(Ident.t -> Type_class.t) ->
  define_instance:(Type_class.t -> Instance_spec.t -> thm -> Type_class.instance) -> tuple:(module Tuple.S) ->
  register_container:(Environment.t -> name:Ident.t -> Container_interface_spec.t -> facts:thm list -> unit) option ->
  containers:(Environment.t -> name:Ident.t -> hole:simple_type -> simple_type -> Datatype_registry.nesting) option ->
  facts:thm list -> Derivation_spec.request -> (Derivation_registry.registration * Derivation_handler.product) list
(** Make the derivations a request asks for at its datatype, in the order
    written, recording each, and return what each makes for publication.
    A derivation name is resolved in [scope] among the registrations; one
    that names nothing registered, one already made at the datatype, and a
    datatype the registry does not know are refused. A binding of the
    request names a derivation it asks for, written as the request writes
    it, and hands that derivation the operation to adopt, with [facts], the
    facts the request cites, resolved; a binding naming no derivation of
    the request is refused. A sort of a group of datatypes declared
    together derives nothing, as its declaration cannot ask for derivations
    either: each derivation sees one sort, and would read its siblings as
    fields whose instances do not exist yet. The derivations are
    made together or not at all: a failure leaves the environment as it
    was. Derived declarations are named in [scope]. [containers], where
    the theory resolves containers, gives each derivation the resolution
    of a field's type to its certified container in a parameter, at the
    environment it is made in.

    A request at a comprehension type, rather than a datatype, adopts the
    four operations of {!Functor_derivation.comprehension} and registers
    its container interface, given [invariance], the proof of
    {!obligation}; a proof given for a datatype is refused. *)
