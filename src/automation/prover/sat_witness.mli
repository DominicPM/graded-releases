(** Existential goals over finite unknowns proved from a native model.

    A goal [∃v1 … vk. P] whose unknowns are finite tables, each [vi] a
    proposition, a value of an enumeration such as [bool], a natural number
    bounded in the body, or a function of natural arguments into one of
    these, and whose body [P] mentions no other free variable, is a
    satisfiability problem. Its search is untrusted: the body
    is abstracted into a finite-domain propositional problem, which the
    native search of {!Propositional_sat.refute} is asked to satisfy, and
    its model is read into a witness for each unknown, a table built from
    the case combinator of the naturals. The body at the witnesses is then
    computed to [⊤] by {!Computation}, whose rewrites the kernel checks, and
    the goal follows by existential introduction at the goal's own grade. *)

val applies : Datatype_registry.state -> Tactics.goal -> bool
(** Whether the goal is an existential whose unknowns are finite tables, as
    above, and whose body mentions no other free variable. *)

val tactic : ?conflicts:int -> control:Search_control.t -> datatypes:Datatype_registry.state ->
  Computation.environment -> Tactics.tactic
(** Prove such a goal from a model of its body. An entry [vi n1 … nm], every
    [nj] a natural literal, has one proposition for each of its values ([⊤]
    and [⊥], the enumeration's constructors in declared order, or the
    naturals below the largest literal [r] of an atom [vi m̄ < r] of the
    body), exactly one of them true. The body's connectives are kept, and each other atom
    becomes the disjunction of the assignments to its entries at which it
    computes to [⊤], decided once for all atoms of one shape. An entry the
    body does not mention takes the first value. A table of an unknown with
    arguments is [nat.case e0 (nat.case e1 (… (λ_. d)))] in each argument,
    with the entries below the largest index met and the default [d] beyond
    it. Fails on a goal {!applies} rejects, on a natural unknown without
    such a bound, or with one above {!Finite_domain.limit}, on an unknown
    applied otherwise
    than to natural literals, on an atom whose instance computes to neither
    [⊤] nor [⊥], when the search exceeds [conflicts], when the body has no
    model, saying that no witness exists, and when the body at the
    witnesses does not compute to [⊤]. *)
