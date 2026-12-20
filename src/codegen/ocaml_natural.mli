(** The inline arithmetic of hybrid naturals in generated OCaml.

    A natural model whose representation is {!Natural_model.Hybrid} holds a
    natural that fits an [int] as that [int] itself, unboxed, and every
    unboxed value of its type is such a natural, as Zarith's integers are.
    A generated unit using it declares one support module, [Hybrid_natural],
    first among its items. Each of its operations tests whether its operands
    are unboxed and computes on them natively when the result cannot
    overflow; otherwise, and for every boxed operand, it calls the model's
    own operation for the role. Equality alone decides an unboxed operand
    against a boxed one without the call: every natural that fits an [int]
    is unboxed, so the two are different. Every test of whether a value is
    unboxed is made on a value of the model's own type, never on an [int]
    computed from one, so that no compiler that knows every [int] to be
    unboxed can fold the test away. The module is in the generated unit, so its
    operations are inlined into the code that calls them whether or not the
    compiler can inline across the runtime library's interface. The model's
    operations keep their meaning: these are the same functions, computed on
    small operands without the call. *)

val module_name : string
(** The support module's name, [Hybrid_natural]. *)

val route : Natural_model.t -> Natural_model.t
(** The model whose roles with a native fast path are the support module's
    operations; a decimal literal is still parsed by the model's own. *)

val division : Natural_model.t -> (string list * string list * string list) option
(** For a hybrid model with a division, before {!route}, the support
    module's paths of the division's pair and of its quotient and remainder
    alone, each of which computes its component without the pair. *)

val implementation : spell_type:(string list -> string) -> spell_value:(string list -> string) ->
  Natural_model.t -> string
(** The support module with its signature, for a generated implementation,
    given the model before {!route} and the spellings of external type and
    value paths in the unit's scope. *)

val interface : spell_type:(string list -> string) -> Natural_model.t -> string
(** The support module's signature, for a generated interface. *)

val assumption : string
(** The representation the support module assumes, for a manifest. *)
