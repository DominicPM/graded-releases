(** The equality test by which a literal pattern is matched.

    A literal pattern [l] at a type [τ] matches a value [x] when the test
    [x == l] succeeds. The test is not named by the prover: it is the
    method of the class whose derivation is registered with the
    [structural_equality] handler, which has checked by shape that the
    method [m : α → α → β] reflects equality through the registered
    [reflection : β → prop], [reflection (m x y) = (x = y)], and that the
    registered [truth] and [falsity] reflect [⊤] and [⊥]. The library
    registers its class [eq] of decidable equality so, with the Boolean
    vocabulary, and the test is then [x == l] at [τ]'s instance of [eq],
    resolved once for the type. *)

open Kernel

module Vocabulary : sig
  type t = {
    method_ : term;  (** The class's test, [m : α → α → β]. *)
    truth : term;
    falsity : term;
    conjunction : term;
    reflection : term;  (** [reflection : β → prop]. *)
    law : thm;  (** [reflection (m x y) = (x = y)], the class's law. *)
    truth_rule : thm;  (** [reflection truth] rewrites to [⊤]. *)
    falsity_rule : thm;  (** [reflection falsity] rewrites to [⊥]. *)
    conjunction_rule : thm;  (** [reflection] of a conjunction distributes. *)
  }
  (** What a [structural_equality] derivation is registered with. It is read
      here as well as by the handler, so it is owned here. *)

  val encode : t -> Derivation_registry.bindings
  (** The vocabulary under its roles, as the registry stores it. *)

  val decode : Derivation_registry.registration -> t
  (** The vocabulary of a registration of the [structural_equality] handler. *)
end

type t = private {
  test : term;
      (** The method at [τ] applied to [τ]'s dictionary, of type
          [τ → τ → β]. *)
  truth : term;  (** The value of the test on equal arguments. *)
  falsity : term;  (** The value of the test on distinct arguments. *)
  reflection : term;  (** The proposition a test value reflects. *)
  law : thm;  (** [⊢ ∀x y. reflection (test x y) = (x = y)]. *)
  truth_reflects : thm;  (** [⊢ reflection truth = ⊤]. *)
  falsity_reflects : thm;  (** [⊢ reflection falsity = ⊥]. *)
}

val handler : string
(** ["structural_equality"], the derivation handler whose registrations
    give the test: {!Equality_derivation} registers under it. *)

val show_type : simple_type -> string
(** A type as a diagnostic about literal patterns names it, each
    constructor by its short name, as [list char] or [nat → nat]. The
    printer, which reads notation, lies above the parser, and so above the
    compilation and validation of patterns that report on literals. *)

val method_ : Syntax_context.t -> string option
(** The constant of the first registered test's method: the head of the
    test {!find} gives at every type with an instance of its class, which
    in the library is every type with literal patterns. *)

val find : Syntax_context.t -> ?scope:(string * simple_type) list -> simple_type -> (t, string) result
(** The equality test at a type, from the first registered derivation of a
    class of decidable equality that has an instance there, with the
    dictionaries of [scope] available at type variables as
    {!Dictionary.resolve} takes them. When there is none, the reason names
    the type and the class, ["literal patterns at ℕ → ℕ need an `eq`
    instance"], each type constructor by its short name, or, when no derivation of a class of decidable equality is
    visible, asks for the import of the theory that registers one. *)
