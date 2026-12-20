(** Proof-producing interpretation of relational recursive expressions.
    The compiler supplies syntax and call sites, never trusted theorems. *)

open Kernel

(** What the certificates of one definition share: the environment, its
    recursion theory's facts by name, the well-founded order, the input and
    the predecessor graph, the grade the proofs may reach, the search
    control, the variables in scope, and the proof that each call decreases. *)
type context = {
  environment : Environment.t;
  fact : string -> thm;
  order : term;
  input : term;
  previous : term;
  bound : World.t;
  control : Search_control.t;
  ambient : term list;
  decrease : Recursive_expression.call -> thm;
}

(** The proposition that the input's predecessors are those of the order. *)
val predecessor : context -> term

(** [cases context assumptions scrutinee operator branches target proof]
    proves [target] by the case analysis [operator] on [scrutinee], proving
    each branch with [proof] under its constructor equation. *)
val cases :
  context -> term list -> term -> string -> (term list * 'a) list -> term ->
  (term list -> term -> 'a -> thm) -> thm

(** [unfolding signature target theorem]: [⊢ target] from [theorem], the
    two the same once their local definitions are computed and
    beta-normal. *)
val unfolding : signature -> term -> thm -> thm

(** [at_bound local theorem]: a theorem about a local definition's body,
    its variable free, instantiated at the bound value. *)
val at_bound : Recursive_expression.local -> thm -> thm

(** The expression's relation has a unique value, given that the input's
    predecessors do. *)
val total : context -> Recursive_expression.t -> thm

(** [local context other expression]: the expression's relation agrees on
    the input for two predecessor graphs agreeing below it, with the
    agreement hypothesis. *)
val local : context -> term -> Recursive_expression.t -> thm * term

(** [graph context f expression]: interpreting the calls of the expression
    by the total function [f] gives the original term. *)
val graph : context -> term -> Recursive_expression.t -> thm
