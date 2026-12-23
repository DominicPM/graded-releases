(** Translation between the generated checked integer search and the kernel's
    existing linear-certificate recipes.

    The generated result is untrusted native data.  A refutation is returned
    only as a {!Linear_certificate.refutation}; its hypotheses, combinations,
    tightenings, and case splits must still be replayed by the caller through
    the kernel. *)

exception Invalid_certificate of string
(** The generated search returned malformed or inapplicable proof data. It is
    a refusal of the untrusted proposal, not an ordinary search miss: a
    caller notes it and decides the constraints by its own exact search. *)

type result =
  | Refuted of Linear_certificate.refutation
  | Gave_up of string
      (** The reason: which bound of the search was reached, or that the
          checked driver found the constraints satisfiable. *)

val find_model : step:(unit -> unit) -> Linear_form.t array -> bool
(** Try to satisfy the non-negative forms by bounded integer repair.
    A positive answer only stops proof search. A negative answer gives
    no information about feasibility. The search counts its work in
    {!Solver_control} batches and calls [step] once per batch, including
    the final partial one, so a search that does any work calls it at least
    once; an exception from [step] propagates unchanged. *)

val refute : control:Search_control.t -> variables:int ->
  Linear_form.constraint_ array -> result
(** Run the generated all-variable integer driver on non-strict constraints.
    Variable identifiers are exactly [0], ..., [variables - 1].  [Gave_up]
    means a named generated bound, the attempt-local work allowance, the
    attempt's coefficient and scalar allowances, or a supported-theory
    frontier was exhausted, said in its reason; no satisfiable/model answer is
    accepted. The attempt charges the request one step, the variable count and
    {!Linear_form.size} of its inputs; the search itself draws only on that
    local allowance, through {!Search_control.bounded_proposal}.

    Every returned tree first passes the generated structural checker and is
    then translated into owner-checked {!Linear_certificate} nodes.  The
    caller remains responsible for theorem replay. *)
