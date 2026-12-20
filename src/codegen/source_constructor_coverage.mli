(** Checked constructor coverage for source types, including types whose
    constructors are not registered datatypes. This is only an exhaustion
    receipt: it does not establish constructor disjointness, injectivity,
    recursion, a target representation, or executable case analysis. *)
type t

val make : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  Graded.Theory.t -> source_type:Graded.Kernel.simple_type ->
  constructors:Graded.Kernel.term list -> exhaustion:Graded.Kernel.thm ->
  (t, Problem.t list) result
(** Check closed, signature-admitted evidence at the selected world and the
    exact constructor coverage statement [∀x. ∨c. ∃fields. x = c fields].
    Each distinct presented constructor must occur exactly once, fully applied
    to its own distinct quantified fields. Constructor fields may contain
    function types; this receipt makes no claim about their recursive status. *)

val validate : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  Graded.Theory.t -> t -> (unit, Problem.t list) result
(** Independently repeat admission and coverage checks in the supplied context. *)

val source_type : t -> Graded.Kernel.simple_type
val constructors : t -> Graded.Kernel.term list
val exhaustion : t -> Graded.Kernel.thm
