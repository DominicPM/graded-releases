(** The [sep] rules: entailments the separation entailment method cancels
    goal atoms with beyond syntactic equality.

    A rule is a theorem [∀xs. C₁ ⇒ … ⇒ Cₙ ⇒ A ⊢ B] about the assertions of
    a registered separation logic ({!Sep_vocabulary}), where [A] and [B]
    are each an atom or a separating conjunction of atoms: a split, such as
    a block's cells to one cell and the rest, or a join. The [Cᵢ] are pure
    side conditions, which the method discharges where it uses the rule.
    One side or the other must have an atom headed by a constant or by a
    variable the rule does not quantify, so that the rule is found by its
    heads rather than tried at every pair of atoms; a rule of any other
    shape is refused where it is declared.

    The database is an immutable value, joined across imports as the
    simplifier's and the reasoner's rules are, and a method call varies it
    for one invocation by its [sep:] sections. Rules are keyed by the heads
    of the first atoms of their two sides. *)

open Kernel

type rule = private {
  theorem : thm;
  hypothesis : string option;  (** The head of the first atom of [A]. *)
  goal : string option;  (** The head of the first atom of [B]. *)
}

type t

val empty : t

val add : Syntax_context.t -> t -> thm list -> t
(** Add rules, refusing with {!Refusal.Refused} a theorem that concludes no
    entailment of a visible registration, or one whose atoms are all
    variables it quantifies. A rule already present is not added
    again. *)

val delete : t -> thm list -> t
(** Remove the rules with the statements of the given theorems. *)

val clear : t -> t
(** The empty database, for [sep only:]. *)

val rules : t -> rule list
(** The rules, in the order they were added. *)

val size : t -> int

val candidates : t -> hypothesis:string option -> goal:string option -> rule list
(** The rules whose first atoms' heads are these, a rule with a variable
    head on a side matching any head there. *)

val merge : t list -> t
(** The union of several imports' rules. *)

val difference : t -> t -> t
(** The rules of the first not in the second. *)

val head : term -> string option
(** The constant an atom is an application of, if it is one. *)
