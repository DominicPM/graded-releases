(** Public proof-recovery operations used by extraction clients.
    Definition/recursion implementation modules remain private. These ordinary
    operations construct terms or kernel proofs; they grant no extraction,
    termination, native execution or serialization authority. *)
open Kernel

val apart : term list -> string -> simple_type -> term
(** Choose a variable name distinct from every supplied variable name. *)

val constructor_name : term -> string
val is_constructor : Syntax_context.t -> string -> bool
(** Read actual declaration metadata for pattern recognition. Recognition is
    a syntax proposal, not a proof of coverage or execution. *)

val apply_constant : signature -> string -> term list -> simple_type -> term
(** Instantiate a declared constant at the actual argument/result types. *)

val tree_variables : Match_tree.t -> term list
(** Variables reserved by a compiled presentation, including its leaves. *)

val map_tree : (term -> term) -> Match_tree.tree -> Match_tree.tree
(** Map retained terms while preserving the supplied decision-tree shape. *)

val cases_with_equations : Match_tree.tree -> term ->
  (int -> thm list -> thm) -> thm
(** Reconstruct a proof by the tree's checked constructor coverage, passing
    actual path equations to each leaf. A client must still certify its exact
    final statement, signature, assumptions and world through Proof_state. *)

val complete_equations : ?control:Search_control.t -> ?limit:int -> Syntax_context.t -> thm list -> thm list
(** Selected equations taken in priority order, as their disjoint instances:
    every rewrite with one of them agrees with the earlier equation that
    applies. Equations without overlaps are returned unchanged. Spends [control]'s
    steps and refuses, with {!Refusal.Refused}, an expansion beyond [limit]
    instances; see {!Pattern_match.complete_equations}. *)
