(** A theorem statement with explicit local parameters and implicit universal
    parameters. Creating a statement does not assert or prove it. *)
type t = private {
  fixed : Kernel.term list;
  parameters : Kernel.term list;
  body : Kernel.term;
}

val make : ?fixed:Kernel.term list -> Kernel.term -> t
(** Require a proposition and collect its free variables, excluding [fixed].
    Parameters are ordered by first occurrence in a depth-first,
    left-to-right reading of the proposition, an application's operator
    before its operand: so in [a ⟶ b] every variable of [a] comes before
    the variables first met in [b], and an infix operation's left operand
    is read before its right.  A variable is met only where it is free, not
    under an abstraction binding it.  Fixed parameters must be distinct
    variables and retain their kernel identity. *)

val conclusion : t -> Kernel.term
(** Universally quantify the implicit parameters. Explicit quantifiers in the
    body retain their scopes. Fixed parameters remain free. *)

type local = {
  parameters : Kernel.term list;
  implicit_parameters : Kernel.term list;
  premises : (string * Kernel.term) list;
  conclusions : (string * Kernel.term) list;
  open_types : Kernel.simple_type list;
      (** The type variables inference left open: nothing written fixes them,
          and they are named apart from the context's. *)
}
(** A local claim bundle. Parameters scope both premises and conclusions;
    each exported result quantifies the parameters and discharges premises. *)
