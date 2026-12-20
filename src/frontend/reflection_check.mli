(** Source-controlled construction of explicitly registered checked procedures. *)
val declare : ?control:Search_control.t -> Theory.t -> Reflection_spec.t ->
  Reflection_registry.entry
(** Resolve exactly one closed theorem per evidence role, check every term's
    closure and receiving nominal identities, and validate the exact closed
    checker/soundness interface. The source scope is authoritative; no theorem
    catalogue or printed-name heuristic is consulted. Returns an immutable
    entry without changing the input theory. The checker, the
    interpretation and the soundness statement must not reach a constant
    declared with [[oracle]], directly or through the equations of what they
    reach; a search may. Term validation delegates to
    the registry and its existing syntax budgets. Raises [Diagnostic.Rejected]
    at the declaration or evidence field; cancellation and resource faults propagate. *)
