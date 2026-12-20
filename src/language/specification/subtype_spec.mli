(** A comprehension type presentation, before any logical declaration. *)
type t = {
  name : Ident.t;
  representation : Ident.t;
  parameters : string list;
  predicate : Kernel.term;
}
(** The closed predicate must have type [host -> prop]. Every free type variable
    must occur exactly once in [parameters]; additional phantom parameters are
    allowed. Their order determines the new type constructor's argument order.
    The host and phantom parameter types may be empty. *)

val of_predicate : name:Ident.t -> representation:Ident.t -> Kernel.term -> t
(** Take the predicate's type variables, sorted by name, as the parameters.
    Internal clients without a written parameter list can use this
    structured constructor. *)
