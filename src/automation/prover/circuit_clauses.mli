(** Local definitions and Boolean circuits read from propositional atoms.

    The propositional clausifier hands this reader the atoms it cannot take
    apart. Two shapes are read, both by the checked equations visible to the
    request and never by a library declaration name:

    - A {e binder head} is a constant [c] with a visible equation
      [c a f = f a], as [let x = v in b] is [c v (λx. b)]. When [v] is a
      {e signal}, a proposition or a value of a two-constructor enumeration,
      such a term is read as a local definition: a fresh variable [x'] that
      the caller defines as [v], and the body at [x'], so a signal bound once
      and used many times is never copied. Any other value, such as a record
      of signals, is substituted, so that its projections compute.
    - A {e reflection} is a constant [r : τ → prop] on a datatype [τ] with
      two constructors without arguments, whose equations compute [r] to [⊤]
      at one constructor and refute it at the other. A {e gate} is a
      constant [g : τⁿ → τ], with [n] at most {!max_arity}, possibly applied
      first to closed parameters of other types such as a class dictionary,
      whose equations compute [r (g c₁ … cₙ)] or its negation for every row
      of constructors.
      An atom [r (g s₁ … sₙ)] receives the truth-table clauses of [g] over the
      atoms [r sᵢ] and itself, so every gate is named once by its own atom
      and a circuit is encoded linearly in its size. An atom [r t] whose
      argument is no gate but computes to weak-head normal form [t'], such as
      a projection of a record of signals, is equated with [r t'].

    Every clause is a kernel theorem in the refutation form of {!Clause}: a
    gate clause rests on the cases theorem of [τ] and computation, and a
    definition clause additionally on the defining hypothesis [x' = v]. All
    of them hold at [I]. Readers are request-local; their memo tables
    retain no theorem beyond the request. Every recognition, row and clause
    charges the request control. *)

type t
(** A request-local reader. *)

val max_arity : int
(** The most arguments of a gate: four, so at most sixteen rows. *)

val unfold_limit : int
(** The most certified rewrites that expose the head of one atom's argument:
    one hundred thousand. An atom needing more stays opaque; the request's
    own allowance still bounds all of them together. *)

val create : Syntax_context.t -> Computation.environment -> Tactics.goal -> t
(** A reader over the equations and datatypes visible to the goal's
    theory, computing at [I]. *)

val binds : t -> Kernel.term -> bool
(** Whether a term is a binder head applied to a value and a body. Only the
    head's equations are inspected, once per head. *)

val definition : t -> bind:(like:Kernel.term -> Kernel.term -> Kernel.term) ->
  Kernel.term -> Kernel.thm option
(** [definition reader ~bind t], for [t = c v f] with [c] a binder head,
    is [{x = v} ⊢ t = f x], with [f x] β-reduced when [f] is an abstraction,
    where [x = bind ~like v] is a fresh variable the caller defines as [v]
    and [like] suggests its name. Structurally equal terms receive the same
    definition, and [bind] is called once for them. [None] for any other term. *)

val decision : t -> Kernel.term -> Kernel.thm option
(** [decision reader atom] is [⊢ atom ∨ ¬atom] at [I] for an atom [r t]
    with [r] a reflection, by the cases theorem at [t] alone, without
    inspecting [t]; [None] for any other atom. *)

val expand : t -> bind:(like:Kernel.term -> Kernel.term -> Kernel.term) ->
  Kernel.term -> Clause.t list
(** [expand reader ~bind atom] is the clauses that define [atom] in terms of
    the further atoms they mention. An atom [r t] with [r] a reflection is
    defined when [t] is a variable that {!definition} introduced (two
    clauses equating it with [r v]), a binder head application (two clauses
    equating it with the reflection of its body at its fresh variable or its
    substituted value), a gate application (its truth-table rows, without
    tautological rows), or a term that weak-head computation changes, within
    a bound of {!unfold_limit} rewrites (two clauses equating it with the
    reflection of the result).
    Each atom is expanded once per reader; any other atom, and an atom met
    again, gives no clauses. *)
