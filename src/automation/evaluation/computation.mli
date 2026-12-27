(** Proof-producing evaluation of closed computations over data.

    A closed term built from Booleans, binary numerals, lists, pairs,
    options and the records and datatypes of the library, by the functions
    defined on them, is evaluated to its value, and a proposition about
    such values to [⊤].  The functions are those that have equations: a
    function defined by [fun] by its equations, a [def] by its body, a
    structure's selectors, a datatype's case analysis, a class operation at
    an instance by the instance's own function, an observation of a
    [specification] constant by the equations of its specification, such as
    [code (char_of n) = …], and any equation the call supplies.  Their equations are found by name and used in the order
    given, with the arguments evaluated only as far as their patterns ask,
    including stopping at a defined operation named by an observer pattern,
    so that a branch not taken, such as the other side of an [if] or of [&&],
    is not computed, and a recursion on [Zero] and [Suc] reads a numeral by
    its predecessor without unfolding it.

    Each result is a kernel theorem.  Nothing is computed that the kernel
    does not check: a step is the instance of an equation, a beta reduction,
    the congruence rules, or an operation on numerals certified by
    {!Evaluation}.  An operation on numerals that {!Evaluation} cannot certify
    with the laws the imports make visible, such as an equality test whose
    order laws are not imported, is computed by the equations of its constant
    like any other call.  The evaluator guides the proof, never replaces it.  A
    term evaluated is remembered with its theorem while its input remains
    live outside the cache, so that a term the equations duplicate, a list
    passed to many calls, or a value met again
    is evaluated once however often it is used. Discarded inputs and their
    cached equations can be collected during the invocation; still-live
    shared inputs retain their conversions across collection. A term whose
    evaluation cost many rewrites of its own, as many as the node pairs a
    lookup may compare, not counting those of such terms within it, is kept
    with its theorem for the whole invocation, so that at most the rewrite
    limit over that many are kept. An equal term built apart, as a closed
    table rebuilt at each leaf of a certificate is, then costs fewer rewrites
    than that to evaluate again. Which terms are kept depends only on the
    rewrites counted, never on timing or collection.

    Evaluation retains the actual term nodes it receives. Interning an input
    into a separately built copy can make the kernel's next transitivity
    traverse two equal shared graphs as trees; retaining identity lets it
    recognise the adjacent middle terms directly.

    What is computed is bounded by the goal's grade: an equation whose proof
    rests on a grade above it is not used, and a computation that is stuck
    for want of one says so.  A constant's own equations, those of its
    definition, its specification and an instance's unfoldings, are used
    wherever the constant occurs, since the theory declaring the constant
    declares them and is in the ancestry of every theory whose terms mention
    it.  Every other rule, such as the simplifier's rules about a constant,
    is used only where the imports of the theory make it visible, as for
    every method.  A reflective checker is the exception: its evidence is
    explicit, so it computes only with the equations the imports make
    visible and those its registration exports ({!visible_only}). *)

type environment = {
  algebra : Algebra_laws.environment;
      (** The numerals, the simpset and the dictionaries of the theory. *)
  definitions : string -> Kernel.thm list;
      (** The theorems of a constant's own equations by their canonical
          name, declared in the theory's ancestry whether or not imported,
          or [[]]: the equations [f.simps] of a function, [f.def] of a
          definition, [f.spec] of a specification and [d.unfoldings] of an
          instance. *)
  visible_definitions : string -> Kernel.thm list;
      (** The same equations where the imports of the theory make them
          visible, and [[]] for those only declared further back in the
          ancestry. *)
  explicit : bool;
      (** Whether a constant unfolds only by its equations in
          [visible_definitions], as a reflective checker computes
          ({!visible_only}). Whether a constant is defined at all is still
          read from [definitions], so that the simplifier's lemmas about a
          function whose definition is hidden are not taken for equations
          matched against constructors. *)
  constructor : Kernel.constant Kernel.symbol -> bool;
      (** Whether the actual declaration is a datatype constructor or codata
          constructor view in the current source registry. This selects the
          matching strategy and weak-head value diagnostics; all rewrites
          still need checked equations.
          Unknown heads conservatively use observer matching. *)
  simplifier : Simp.simpset;
      (** The theory's simpset: the rules about a structure's selectors and a
          datatype's cases are used from it. *)
  equality_test : Kernel.simple_type -> Literal_equality.t option;
      (** The registered test of decidable equality at a type, by which an
          equation between closed values of the type is decided
          ({!Literal_equality.find}), or [None] where the type has none. *)
}

val equation_suffixes : string list
(** The suffixes of the canonical names under which a constant's own
    equations are read: its code equations ([.code], registered with
    [\[code\]], which replace the rest for computing it), a [fun]'s
    equations ([.simps]), a [def]'s body ([.def]), a specification's
    equations ([.spec]) and an instance's unfoldings ([.unfoldings]). *)

val visible_only : ?exported:(string -> Kernel.thm list) -> environment -> environment
(** The environment that unfolds a constant only by the equations the
    imports make visible, as a reflective checker computes, and, where the
    imports show none, by those [exported] gives under the same canonical
    name: a reflective registration exports the own equations of every
    constant its checker reaches.
    A computation left stuck on a constant whose own equations are hidden
    from it says so, naming the constant, rather than computing with the
    simplifier's lemmas about it. *)

val protect_callbacks : environment -> (environment -> 'a) -> 'a
(** Run an action with guarded dictionary, class, fact, display and source-
    equation callbacks. Caller exceptions retain their exact identity and
    backtrace across ordinary proof-failure handlers. The guarded control is
    an invocation-local worker view sharing the original step counter and
    trace policy; cancellation, trace faults and resource failures propagate.
    The guard installs no global state or persistent callback registration. *)

val default_limit : int
(** The most certified rewrites one conversion makes: five million. The same
    limit bounds distinct nonopaque residual nodes inspected for missing-
    equation diagnostics. A
    computation nested deeply enough may exhaust the stack or the work budget
    before it reaches the bound. *)

val compute_conversion :
  ?limit:int -> ?opaque:Kernel.term list -> environment -> Tactics.goal -> Kernel.thm list -> Conversion.conversion
(** [compute_conversion env goal facts t] is [⊢ t = t'] with every closed
    computation in [t] replaced by its value, then the logical constants
    simplified; [facts] are equations used before those found by name.  A
    fact outside the receiving signature, including declarations erased from
    its visible statement, is refused before any computation even when unused.
    Equations fetched from definition and simplifier callbacks are checked
    against that same nominal signature before being considered. A
    fact that is not an unconditional equation of the goal's grade whose left
    side is a constant applied to patterns and mentions every variable of
    the equation and of its context other than one the goal fixes, or that
    repeats a variable below a constructor, is refused; so is a function
    met whose equations repeat a variable below a constructor.  So is a permutative equation, whose sides
    are instances of each other, as [x + y = y + x] is: it only reorders
    what it meets, and a simplifier's lemma of that kind is not used to
    compute either.  A constant's own equations may be
    conditional on premises about the variables of their left sides, and
    apply where those premises compute to [⊤]; a call whose dictionaries are
    superclass coercions of an instance is computed at that instance. Every supplied equation is validated even
    when unused; actual universal specialisation is derived at first use and
    its statement checked against the hygienic admission preview. Only
    successfully derived equations are retained by this invocation.
    The evaluation reaches into the arguments
    of constructors and of constants that have no equation, and into the
    body of a quantified proposition with its binder free, but under no
    other binder.  Fails when nothing changes, naming the constants without an
    equation that the evaluation met and could not compute with, and when
    the result is [⊥].  A proposition that computes to [t = t] is closed by
    reflexivity.  The work done, in certified rewrites, beta reductions and
    operations on numerals, is reported to the control's trace when it has
    one. Exceeding [limit] rewrites raises {!Search_control.Resource_limit}.
    A {!Search_control.Resource_limit} other than the memory budget's, raised
    during the computation, has its message extended with what lengthened
    it, as far as the computation recorded: the constants met whose
    equations rest on a grade above the goal's, numerals unfolded into
    successors because the numeral evaluator could not view their
    predecessors, and the operations on closed operands, each at its
    carrier, that the numeral evaluator could not certify with the laws in
    reach, so that their own equations computed them.

    Optional [opaque] terms are cutpoints, compared by actual structural
    declaration identity. They may be substituted for whole pattern variables
    but are neither unfolded nor inspected by constructor patterns or
    descended into, even when produced by a preceding reduction. A cutpoint
    operation, alone or applied to leading arguments such as its dictionary,
    is computed where it is applied to further arguments only by the facts
    supplied here, never by its own equations. Operand
    inspection also skips their specification and dictionary-equation lookups.
    This is useful when reducing quotation around source payloads without computing
    those payloads. With nonempty cutpoints the final unrestricted logical
    simplifier is omitted, so logical redexes may remain. No cutpoint asserts
    an equation or supplies proof evidence; an unchanged term still refuses.
    Cutpoints and memo tables belong only to the returned conversion. The
    default, with no cutpoints, retains ordinary full computation. *)

type evaluator
(** Invocation-owned checked evaluation state. Its environment, control and
    normal-form proofs must not be stored in a persistent procedure/cache.
    It shares one cumulative rewrite allowance across every evaluation.
    Optional [simplifier_work] bounds the final proof normalisation, which
    walks the normal form, by default as much as the rewrite limit allows.
    It does not replace the shared request control or computation rewrite
    limit. *)

val evaluator : ?limit:int -> ?simplifier_work:int -> ?opaque:Kernel.term list -> environment ->
  Tactics.goal -> Kernel.thm list -> evaluator
val numerals : evaluator -> Evaluation.numerals option
(** The numeric evaluator already owned by this invocation, if arithmetic
    evidence was available when it was created. Its signature, context,
    foundational bound and control remain those of {!evaluator}; this
    accessor cannot accept or install a state from another goal. It polls the
    original control even on a cache hit. Consumers may share its checked
    arithmetic caches during this invocation, but must not retain the state
    in a persistent procedure or global cache. *)

val exhausted : evaluator -> bool
(** Whether the evaluator has spent its own allowance of certified rewrites,
    its [limit]: so a caller that grants an evaluation a bound of its own
    tells the {!Search_control.Resource_limit} that exceeding it raised from
    one of the request's budgets, which it must let propagate. *)

val evaluate : ?allow_unchanged:bool -> evaluator -> Conversion.conversion
(** As {!compute_conversion}, preserving the same checked normal forms and
    rule instances across calls. [allow_unchanged] defaults to [false]; when
    [true], an input with no applicable reduction returns its reflexivity
    theorem instead of the ordinary nothing-computes refusal. Other faults,
    resource limits and unfinished-computation diagnostics still propagate.
    An unchanged reflexivity result cannot be promoted by {!remember}.
    Up to 128 distinct successful inputs remain
    eligible for {!remember} in insertion order. Re-evaluation replaces the
    proof without refreshing that order; inserting a new distinct input evicts
    the oldest eligibility without discarding ordinary evaluation memo entries. *)

val decide_equation : evaluator -> Literal_equality.t -> Kernel.term -> Kernel.term -> Kernel.thm option
(** [⊢ (l = r) = ⊤] or [⊢ (l = r) = ⊥] for closed [l] and [r] at the type of
    the test, as compute decides an equation between closed values: the
    test [l == r] is computed to its truth or its falsity, sharing this
    evaluator's normal forms, and the test's law turns its value into the
    equation's. [None] where either side has a free variable, the law is
    above the evaluator's grade, or the test comes to neither value.
    Resource limits and cancellation propagate. *)

val evaluate_head : ?allow_unchanged:bool -> evaluator -> Conversion.conversion
(** Derive weak-head reduction in the same invocation: enough to expose an
    outer constructor, function value or other head that cannot reduce with
    the admitted equations. Constructor fields and abstraction bodies are not
    normalised, and the final unrestricted logical simplifier is omitted.
    A consumer can then evaluate checked projections of the exact returned
    value, using the same evaluator and its cumulative rewrite/work allowance.
    Each call charges and polls the original control, including cache hits.

    The result is checked against this evaluator's signature, context,
    hypotheses and grade. Blocked demanded operations retain their missing-
    equation diagnostics; fields below an exposed constructor are deliberately
    unfinished. [allow_unchanged] defaults to [false]; when [true], an unchanged
    input returns a checked reflexivity theorem. Falsity still refuses.

    Head results use the existing weak-head cache; demanded operands may use
    the same checked internal evaluation caches. This does not register or
    refresh completed-normal-form or promotion eligibility, and
    does not itself make an input eligible for {!remember}. No callback or
    evidence is installed outside the invocation. *)

val remember : evaluator -> Kernel.term -> unit
(** Promote only this evaluator's own recent successful, closed,
    hypothesis-free conversion of the exact input to a priority checked rule.
    This also reuses it when a later call expresses its arguments indirectly,
    such as through record selectors. No external theorem or native value is
    accepted. Require the current signature/world and no opaque cutpoints.
    Normal forms remain valid: promotion introduces only a fully evaluated
    conversion already derived in this same fixed environment and frame.

    At most 128 distinct promotions share 100000 expanded syntax nodes,
    depth 128 and 16 MiB of labels; repeat promotion is idempotent, and failed
    installation reserves its quota for a safe retry. These and the original
    rewrite/control/caller allowances cannot reset between calls. Syntax/quota
    and caller resource failures propagate. No global state is installed. *)

val compute_tactic : ?limit:int -> ?opaque:Kernel.term list -> environment -> Kernel.thm list -> Tactics.tactic
(** Rewrite the goal by {!compute_conversion}, with the cutpoints [opaque],
    solving it if it becomes [⊤]. *)
