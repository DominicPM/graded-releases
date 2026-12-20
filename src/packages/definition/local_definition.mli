(** Local definitions. A local definition [let x = v in b] is an
    application [c v (λx. b)] of a combinator [c] that supplies a value to
    a function of it. A combinator is recognised by its checked definition,
    [⊢ c = λa f. f a], never by its name, so whichever theory declares the
    [let] notation, the recursion packages and the code generator read the
    same terms as local definitions. Recognition grants no evaluation order
    beyond that of the pure source term. *)

open Kernel

type t = private {
  combinator : term;  (** [c] at this instance. *)
  definition : thm;  (** [⊢ c = λa f. f a], at the constant's own type. *)
  value : term;  (** [v]. *)
  variable : term;  (** [x], bound in [body] only. *)
  body : term;  (** [b]. *)
}

val recognise : ?world:World.t -> signature -> term -> t option
(** [c v (λx. b)] when [c] is a constant whose checked definition is exactly
    [⊢ c = λa f. f a], closed, admitted by the signature and within the
    world, [I] by default. A combinator applied to fewer or more arguments,
    or to a second argument that is not an abstraction, is no match. *)

val term : t -> term
(** The source term [c v (λx. b)] again. *)

val unfold : signature -> Conversion.conversion
(** Rewrite every local definition [c v (λx. b)] of a recognised combinator
    to [b[v/x]], beta-normalising, until none remains: two terms that
    differ only in how much of their local definitions has been computed
    unfold to the same term. *)
