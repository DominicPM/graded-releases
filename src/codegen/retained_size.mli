(** Charging a request for the size of retained evidence.

    Exporters retain source terms, types and theorems from declarations they
    do not control. Rather than refusing them at a fixed depth or node count,
    they charge the request's {!Graded.Search_control} budget for every node
    before the first expensive pass over them, so that one configured budget
    bounds the work of the whole request. The walk keeps its own work list:
    it uses constant native stack whatever the depth. *)

val charge : Graded.Search_control.t -> ?types:Graded.Kernel.simple_type list ->
  Graded.Kernel.term list -> unit
(** [charge control ~types terms] consumes one step of [control] for every
    node of [types], of [terms] and of the types annotating their variables
    and constants. It raises {!Graded.Search_control.Resource_limit} when the
    budget runs out and {!Graded.Search_control.Cancelled} on cancellation. *)

val charge_theorems : Graded.Search_control.t -> Graded.Kernel.thm list -> unit
(** Charge, as {!charge}, the conclusion, hypotheses and variable context of
    every theorem. *)
