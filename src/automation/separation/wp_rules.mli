(** Backward introduction rules for program assertions. The discrimination
    net indexes the conclusion's assertion, including the program syntax.
    The rule tactic checks each candidate against the complete goal. *)
type t

val empty : t
val size : t -> int

val add : ?kind:string -> Syntax_context.t -> t -> Kernel.thm list -> t
(** Require an entailment whose right side has a constant head. *)

val replay : t -> Kernel.thm list -> t
(** Reindex previously checked rules after locale transport. Specialisation
    may leave a rule without a constant-headed assertion to index. *)

val delete : t -> Kernel.thm list -> t
val difference : t -> t -> t

val same : t -> t -> bool
(** Whether two databases hold the same rules in the same order, compared
    structurally. *)

val merge : t list -> t
(** Preserve declaration order across imports and keep distinct assumptions and grades. *)

val matching_assertion : t -> Kernel.term -> Kernel.thm list
(** Candidates for an assertion whose enclosing entailment is already known. *)

val candidates : Syntax_context.t -> t -> Kernel.term -> Kernel.thm list
(** Return matching shapes in declaration order. *)

val registered_assertion : Syntax_context.t -> t -> Kernel.term -> Kernel.term option
(** The goal's assertion when its judgement has rules, including when
    none has the program constructor of the goal. *)
