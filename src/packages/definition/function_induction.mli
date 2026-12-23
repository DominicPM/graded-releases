(** Functional induction and case rules for definitions compiled from
    pattern equations.

    The rules are stated from the completed equations. The induction rule is
    [∀P. (case₁ ∧ … ∧ caseₙ) ⇒ ∀x₁ … xₖ. P x₁ … xₖ] with one case per
    completed equation, in the order the equations are published: the
    equation's instance of [P] under an induction hypothesis for each of its
    recursive calls, which carries the binders and guards that reach the
    call: case guards, and the membership of a value a registered map or
    universal predicate applies its function to. A conditional is a case analysis on a truth value, so its
    condition is a guard [c = True] or [c = False]. The case rule is
    [∀x₁ … xₖ thesis. (∀vs. x = pattern ⇒ thesis) ⇒ … ⇒ thesis]. Both
    range over the explicit arguments; the fixed leading ones stay free. *)

open Kernel

val calls : Environment.t -> Pattern_match.t -> term -> Recursive_expression.site list
(** The recursive calls of a leaf's right side, as {!Recursive_expression.sites}
    reads them, with the compiled definition's fixed parameters. *)

val order : Pattern_match.t -> int list
(** The leaves in publication order: by source equation, then along the
    tree. *)

val names : Pattern_match.t -> int list -> string list
(** The cases' names: [eqN] for each completed instance of the equation
    numbered [N] from one. The instances of one equation are adjacent in
    publication order and share its name, as one group of cases. *)

val tree_variables : Pattern_match.t -> term list
(** Every variable of the compiled tree, which new names avoid. *)

(** One case of the induction rule: its leaf, the leaf's variables, its
    induction hypotheses with their calls and the index, among functions
    defined together, of the function each calls, and its statement over
    the tree's variables and as published. *)
type premise = {
  leaf : int;
  guards : term list;
  variables : term list;
  hypotheses : (Recursive_expression.site * term) list;
  callees : int list;
  statement : term;
  presented : term;
}

val rule_statement : Environment.t -> Pattern_match.t -> constant:term -> int list ->
  term * term list * premise list * term
(** The predicate, the explicit arguments, the premises and their
    conjunction, for the declared [constant]. *)

val close : premise -> thm -> (Recursive_expression.site -> term -> thm) -> thm
(** Close a premise instantiated at its leaf, proving each induction
    hypothesis with the function given. *)

val hypothesis : term -> (thm list -> term -> thm) -> thm
(** Prove [∀bs. gs ⇒ c] from a proof of [c] from the assumed guards. *)

val discharge_premises : term -> premise list -> thm -> thm
(** Discharge the premises, each assumed on its own, as their conjunction. *)

val generalise_conclusion : Pattern_match.t -> term list -> thm -> thm
(** Generalise over the explicit arguments under the names the equations
    give them. *)

val structural : Environment.t -> Pattern_match.t -> root:int -> constant:term -> int list -> thm
(** The induction rule of a structural definition whose tree splits the
    argument at [root] first, by induction on that argument's datatype. A
    call on a value stored in a nested argument, under its membership guard
    or on an access path of the argument, is justified by the datatype's
    hypothesis that every stored value has the property, through the
    container's membership. *)

(** {1 Functions defined together}

    The joint induction rule of functions defined together,
    [∀P₁ … Pₘ. (cases) ⇒ (∀x̄₁. P₁ x̄₁) ∧ … ∧ (∀x̄ₘ. Pₘ x̄ₘ)], has one case
    for each completed equation of each function, in the order of the
    functions and then of their equations, under an induction hypothesis
    at the predicate of the function called for each call, of any of the
    functions, in its right side. Every function is read as its constant. *)

val explicit : Pattern_match.t -> term list
(** The explicit arguments of a definition: its columns after the fixed
    parameters. *)

val group_statement : Environment.t -> Pattern_match.t array -> constants:term array -> int list array ->
  term array * premise list array * term
(** The predicates, the premises of each function and their conjunction,
    for the functions' trees, their constants and the order of each one's
    leaves. A premise's [callees] give the function each hypothesis's call
    calls. *)

val group_names : Pattern_match.t array -> int list array -> string list
(** The joint rule's case names: each function's own, [eqN], after its
    base name, as [even_eq2], shared by the completed instances of one
    equation. *)

val group_rule : Pattern_match.t array -> term array -> premise list array -> term -> thm array -> thm
(** [group_rule members predicates premises hypotheses proofs]: the joint
    rule from a proof of each function's predicate at its explicit
    arguments with the premises assumed, each on its own. *)

val close_group : premise -> thm -> (int -> Recursive_expression.site -> term -> thm) -> thm
(** {!close} for a premise of the joint rule, each hypothesis proved given
    the index of the function its call calls. *)

val group_structural : Environment.t -> Pattern_match.t array -> constants:term array -> orders:int list array ->
  roots:int array -> induct:thm -> sorts:int list -> argument_sort:(int -> Datatype_registry.arg -> int option) -> thm
(** The joint rule of functions defined by structural recursion over a
    group of datatypes declared together, by the group's joint induction
    [induct], at the functions' types: [sorts] gives, for each type of the
    group in order, the function recursing on it, whose tree splits the
    argument at its [root] first, and [argument_sort i a] the type of the
    group, if any, of the constructor argument [a] of function [i]'s
    type. *)

val restrict : Environment.t -> Pattern_match.t array -> constants:term array -> orders:int list array -> thm -> int -> thm
(** [restrict … rule i]: the [i]th function's own induction rule, as
    {!rule_statement} states it with every other function read as its
    constant, from the joint [rule] at the trivial predicate for the
    others. *)

val cases_rule : ?constant:term -> Pattern_match.t -> int list -> thm
(** The case rule, by the tree's splits. *)
