(** Untrusted descriptions of checked relation theorems. Registrations select
    rules; every use reconstructs its result by specialisation and modus ponens. *)
type t

val empty : t

val endpoints : Kernel.term -> (Kernel.term * Kernel.term) option
(** The last two arguments of a relation, which it relates: a class method
    such as [≤] takes its dictionary first, so [x ≤ y] relates [x] to [y].
    [...] in a calculation abbreviates the second. *)

val add_trans : t -> Kernel.thm list -> t
(** Register mixed or homogeneous transitivity rules. Additional antecedents
    are side conditions that must be available when the rule is used. *)

val add_sym : t -> Kernel.thm list -> t
(** Register rules that reverse the endpoints of a binary relation. *)

val merge : t list -> t
(** The rules of every set, joined in one pass. *)

val difference : t -> t -> t
(** The rules of the first set absent from the second. *)

val same : t -> t -> bool
(** Whether two sets hold the same rules in the same order, compared
    structurally. *)

val compose : control:Search_control.t -> bound:World.t -> facts:Kernel.thm list ->
  ?dictionaries:Dictionary_matching.dictionaries -> ?explicit:Kernel.thm list -> t -> Kernel.thm -> Kernel.thm -> Kernel.thm
(** Compose two actual proofs. Equality transitivity is available by default,
    as is substitution: an equation beside any relation replaces the endpoint
    it meets. A relation's endpoints are its last two arguments, so a class
    method's dictionary argument does not count as one;
    explicit rules replace the default selection. All side conditions require
    proofs, and inconsistent or ambiguous results are rejected; routes that
    reach one statement at different grades give it at the weakest, and
    are ambiguous only when no grade is weakest. With
    [dictionaries], both facts first take the canonical route to every class
    dictionary they use, so facts reaching one dictionary along different
    superclass coercions still compose. *)

val symmetric : control:Search_control.t -> t -> Kernel.thm -> Kernel.thm
(** Reverse an equation or a disequation [l ≠ r], or apply a registered
    checked symmetry theorem, beneath the fact's universal quantifiers (a
    class dictionary among them) and the conditions it rests on:
    [∀x y. P ⇒ l = r] becomes [∀x y. P ⇒ r = l]. *)

val reverse_equation : Kernel.thm -> Kernel.thm
(** [symmetric] restricted to equations, with no symmetry rules: the reverse
    of a rewrite. *)
