(** The [register] declaration: the built-in automation handlers and the
    checking and recording of the vocabularies the library supplies them.

    Nothing here names a library constant. A handler is reached only through
    a declaration, which supplies and checks the vocabulary it uses. *)

open Kernel

val handlers : (module Registration_handler.S) list
(** The built-in handlers, by the names a [register] declaration writes. *)

val instantiable : parameters:term list -> assumptions:term list -> Derivation_registry.bindings ->
  Derivation_registry.bindings
(** A locale's vocabulary over every instance: each term abstracted over the
    [parameters] and each fact exported as [∀p₁ … pₙ. A ⇒ c], with [A] the
    conjoined [assumptions], whenever the registration is
    {!Derivation_registry.conditional}, so that every fact is closed. The
    [instance] term is the condition. *)

val register : Environment.t -> scope:Namespace.t -> parameters:term list -> assumptions:term list -> Derivation_spec.vocabulary ->
  facts:thm list -> Derivation_registry.registration
(** Check a [register] declaration and record its registration under the
    handler's name qualified in [scope], where a namespace or locale
    registers a handler at most once. The handler must exist, each role
    written must be one of its roles and be bound once, every required role
    must be bound, and the handler must accept the terms and the facts
    cited, which are given resolved, in the order written. In a locale's
    context the terms may mention its parameters and the facts may rest on
    its assumptions; the registration is then stated over every instance
    of the locale, as {!Registration_handler} describes. Diagnostics spell
    terms as [scope] does. *)
