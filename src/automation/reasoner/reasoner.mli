(** The classical reasoner: safe steps, search, and the tactics that combine
    them with simplification.

    The tactics form a ladder.  At the bottom are the {e safe} steps, those
    that cannot lose a proof: taking a goal's quantifiers and connectives
    apart, proving function equality pointwise, taking an assumption apart, detaching what an assumed implication
    gives, quantifying an assumed implication over what its antecedent
    claims to exist, substituting an assumed equation, and applying a rule of
    the supplied ruleset declared safe.  {!safe} applies these to every goal
    until none applies; {!clarify} does the same but leaves out the steps
    that split a goal in two; {!clarsimp} interleaves {!clarify} with
    simplification.

    Above them is search.  {!fast} looks depth-first and {!best} best-first,
    each on one goal, and each either closes it or fails.  {!force} clears
    the goal up and then tries everything, including {!Iprover.iprover} and
    {!Blast.blast}, whose metavariables reach instances the steps here do
    not.  The search does use an assumed universal backwards, choosing what
    its conclusion leaves open by unifying its antecedents with the
    assumptions; where it simplifies inside the search, it also uses one
    forwards, adding an instance whose antecedents are assumed once the
    simplifier has rewritten it, as Isabelle's clasimp does.  {!auto} is the one that need not finish: it takes the safe steps
    and simplifies everywhere, tries a shallow rule and intuitionistic search on each goal that
    remains, and leaves whatever it could not close.  The intuitionistic
    search is one attempt among several here, so each attempt has an
    allowance of search steps of its own, which it spends from the
    request's: a search that finds nothing within it is refused, and the
    other searches go on, where {!Iprover.iprover} alone may use the whole
    budget.

    {2 The grade}

    There is one family of these tactics, not a classical one and a
    constructive one, because the grade is not decided in advance.  Every
    step built into the reasoner is intuitionistic; what is classical arrives
    only as a declared rule, and a rule is dropped before it is tried when
    its grade is beyond the goal's bound.  So under [~bound:World.intuitionistic] the
    ladder quietly becomes its intuitionistic part and still proves whatever
    has an intuitionistic proof within its depth, rather than failing because
    a classical rule was available.  {!force} likewise does not start the
    classical tableau below [C].

    Nothing here is trusted: the search decides which steps to take, and the
    theorem is built afterwards through the kernel. *)

open Kernel

type bound = Steps | Nodes

type limits = { safe_steps : int; search_nodes : int; stated : bound list }
(** Maximum consecutive safe steps on one branch, for the safe tactics and
    depth-first search, and expanded best-first nodes. [stated] lists the
    bounds the source gave: {!auto} and {!force} then try only the searches
    that count one of them, the simplifying and depth-first searches
    counting [steps] and the best-first search [nodes], and not the
    intuitionistic and tableau searches, which count neither.  These are the
    engine's own limits: reaching one, the tactic gives up with a
    {!Refusal.Refused} naming the limit, so that an alternative, or the next engine
    {!force} and {!auto} try, still runs.  The request's shared budget and
    its cancellation are another matter: their
    {!Search_control.Resource_limit} and {!Search_control.Cancelled}
    propagate through every tactic here, as does a simplification that
    exhausts {!Simp}'s own visit limit, which signals a simpset that loops. *)

val default_limits : limits
(** 200 consecutive safe steps and 2000 best-first nodes, neither stated. *)

(** {1 The ladder}

    Each takes theorems to use, which go into the ruleset as introduction and
    elimination rules, and for the three that simplify into the simpset as
    well. [rs] and [ss] supply the theory's ruleset and simpset. An explicit
    [control] shares one work budget, cancellation predicate and trace callback
    across the entire tactic, its subgoals, simplification and fallback engines.
    Kernel work in each tactic polls that control for cancellation. Omission allocates a fresh control for each invocation. Search depth defaults
    to 8, except for {!auto}, which defaults to 3. *)

(** Every safe step, on every goal, until none applies.  It fails if nothing
    applies at all. *)
val safe : ?rs:Rules.ruleset -> ?limits:limits -> ?control:Search_control.t -> thm list -> Tactics.tactic

(** {!safe} without the steps that split a goal in two: what can be done
    while there is still only one thing to prove. *)
val clarify : ?rs:Rules.ruleset -> ?limits:limits -> ?control:Search_control.t -> thm list -> Tactics.tactic

(** {!clarify} and simplification, each until the other has nothing left to
    do. *)
val clarsimp : ?rs:Rules.ruleset -> ?ss:Simp.simpset -> ?limits:limits -> ?control:Search_control.t -> thm list -> Tactics.tactic

(** Depth-first search on the goal, taking safe steps for nothing and paying
    one of [depth] for each step that may lose a proof.  It closes the goal
    or fails. *)
val fast : ?rs:Rules.ruleset -> ?depth:int -> ?limits:limits -> ?control:Search_control.t -> thm list -> Tactics.tactic

(** Best-first search, preferring a state with fewer and smaller goals
    reached by fewer guesses.  It closes the goal or fails, and gives up
    after [limits.search_nodes] expanded states. *)
val best : ?rs:Rules.ruleset -> ?depth:int -> ?limits:limits -> ?control:Search_control.t -> thm list -> Tactics.tactic

(** {!clarsimp}, then every search there is, on one goal.  It closes the goal
    or fails.  With [arith], a decision procedure for linear arithmetic
    taking the facts to use, a goal is also closed by it, as below. *)
val force : ?rs:Rules.ruleset -> ?ss:Simp.simpset -> ?arith:(thm list -> Tactics.tactic) -> ?depth:int -> ?limits:limits -> ?control:Search_control.t -> thm list -> Tactics.tactic

(** The safe steps and simplification on every goal, then a shallow search on
    each.  Unlike the rest of the ladder it leaves the goals it could not
    close, including an unchanged input goal. The source method applies this
    tactic separately to every pending obligation.

    With [arith], a decision procedure for linear arithmetic taking the
    facts to use, a goal the simplifying search does not close is offered
    to it, as Isabelle's simplifier closes one by its arithmetic procedure:
    the goal must bind nothing, only the assumptions that bind nothing are
    passed, and a proof beyond intuitionistic logic is refused, so that the
    step never raises the grade. *)
val auto : ?rs:Rules.ruleset -> ?ss:Simp.simpset -> ?arith:(thm list -> Tactics.tactic) -> ?depth:int -> ?limits:limits -> ?control:Search_control.t -> thm list -> Tactics.tactic
