(** The contract between the [register] declaration and a built-in
    automation handler that reads a vocabulary from the library.

    A [register handler where role = term, … using facts] declaration
    supplies a handler with the library's terms for the roles it names and
    facts about them, as a [derivation] declaration supplies a deriving
    handler; but such a handler derives nothing at datatypes. It checks each
    term by its role and each fact by its statement's shape when the
    declaration is read, so that it applies to any vocabulary of that shape
    and identifies nothing by its library name, and an automation later
    reads the checked vocabulary from {!Derivation_registry}.

    A declaration made in a locale's context names the locale's parameters
    in its terms and cites the locale's facts. Its registration is stated
    over every instance of the locale: the role {!Derivation_registry.instance_role} records
    the parameters with the conjunction [A] of the locale's assumptions,
    each term is abstracted over the parameters, and each fact [c] is
    stated as [∀p₁ … pₙ. A ⇒ c], so that an instance discharges [A] once
    for every fact, also in a locale with assumptions but no parameters. A
    declaration outside a locale has no parameters, its instance is truth
    and its facts are as cited ({!Derivation_registry.conditional}). *)

open Kernel

type role = {
  role : string;
  description : string;
  required : bool;  (** Whether every declaration must bind the role. *)
}
(** A term role of a handler, and what the term must be. *)

module type S = sig
  val name : string
  (** The name a [register] declaration writes after the keyword. *)

  val roles : role list
  (** The term roles a declaration may bind, each at most once. *)

  val accept : Environment.t -> scope:Namespace.t -> parameters:term list -> terms:(string * term) list ->
    facts:thm list -> Derivation_registry.bindings
  (** Check a declaration's terms by role and its facts by shape, as they
      stand in the declaration's context, and return the vocabulary under
      its roles, in the handler's order. [parameters] are the variables of
      the enclosing locale, which the terms and facts may mention. A fact
      the handler cannot place, and a fact it needs that is missing, each
      fail, naming the shape expected as [scope] spells it. *)
end
