(** Syntax-directed backward steps for the separation entailment method.
    Cited normalization equations can expose a program constructor before dispatch.
    Leaves use the structural entailment tactic, or become residual premises.
    With [stop_after = Some n], follow the first applicable introduction
    and return its outstanding premises after at most [n] steps in total. *)
val tactic :
  control:Search_control.t -> depth:int -> stop_after:int option -> syntax:Syntax_context.t -> rules:Wp_rules.t ->
  show:(Tactics.goal -> Kernel.term -> string) ->
  introduce:(Kernel.thm -> Tactics.tactic) -> dischargers:Sep_engine.discharger list -> normalise:Tactics.tactic option ->
  entailment:(wp:(Tactics.goal -> Kernel.thm option) -> defer_wp:(Kernel.term -> bool) -> Tactics.tactic) -> Tactics.tactic
