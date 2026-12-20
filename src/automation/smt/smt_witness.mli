(** Existential goals for [smt]: witnesses read from a model, and the
    instance they give proved.

    A goal [∃x₁ … xₙ. φ] is reduced to [φ[v₁/x₁ … vₙ/xₙ]] by
    ∃-introduction ({!Tactics.exists_tac}), which keeps the goal's grade,
    for closed witnesses [v̄] that the extracted SMT engine proposes, and the
    instance is proved by the [smt] attempt that would otherwise have been
    given the goal itself. The engine's model carries no authority: a
    witness that does not satisfy [φ] fails the instance's proof, and the
    goal then goes to the attempt unchanged. *)

val witnesses : control:Search_control.t -> signature:Kernel.signature ->
  ?arithmetic:Algebra_laws.environment -> ?computation:Computation.environment ->
  ?interfaces:Reflection_registry.t -> search:Smt_route.search -> Kernel.thm list -> Tactics.goal ->
  (Kernel.term list, string) result
(** [witnesses ~control ~signature ?arithmetic ?computation ?interfaces
    ~search facts goal] are closed
    witnesses for the outermost existential variables of [goal], read from a
    model that the engine finds of the goal's premises, the [facts] and the
    body [φ] over fresh variables, with every variable of a natural carrier
    at least zero. Universal premises are left out. A variable's value
    becomes:
    - at an arithmetic carrier (read with [arithmetic]), the carrier's
      numeral, or fraction, of its number, negated when negative, where the
      carrier has a negation;
    - at [prop], [⊤] or [⊥];
    - at machine words that a bit-vector theory interface of [interfaces]
      matches, read at the goal's [computation] as {!Smt_route.prove} reads
      them ({!Smt_route.machine_words}), the literal of its value
      ({!Machine_words.denote});
    - at an uninterpreted sort, a closed quoted term with the same element.
    Any other value, or a body with no model, is an [Error] naming why. The
    model is sought through [search.explore], so the search draws on the
    allowance that every search of the request shares
    ({!Smt_route.engine}). *)

val existential : find:(Tactics.goal -> (Kernel.term list, string) result) ->
  Tactics.tactic -> Tactics.tactic
(** [existential ~find attempt] proves a goal [∃x₁ … xₙ. φ] by
    ∃-introduction at the witnesses [find] gives, then [attempt] on the
    instance; any other goal, a refusal by [find], or a failure of [attempt]
    on the instance sends the goal itself to [attempt]. *)
