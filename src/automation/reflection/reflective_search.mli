(** Certified search through explicitly registered checkers.

    A registration whose handler is {!handler} names, besides its checker,
    interpretation and soundness theorem ({!Reflective}):

    - a term role [search] or [kernel_search], not both: a closed function
      from problems to certificates ({!search}). It is untrusted: whatever
      it computes is only a candidate certificate, which the checker must
      accept. A [search] is expected to have a native provider, so the
      kernel computing it is a fallback, refused unless asked for; a
      [kernel_search] is computed in the kernel by design, without a
      warning;
    - term roles [option_]…, optionally, closed natural numbers: the
      defaults of the search's options, such as [option_depth] for
      [(depth n)]. The search then takes the value of each option, in the
      order the registration declares them, before the problem, and a call
      may give an option another value. Options tune only the untrusted
      search, never the checker;
    - fact roles [claim] or [claim_]…, closed introduction rules
      [∀x̄. interpretation p ⇒ G] that say which goals a problem answers.
      A goal is matched against [G]; every bound variable must be fixed by
      that match;
    - term roles [reify] or [reify_]… with fact roles [meaning] or
      [meaning_]… and, optionally, term roles [environment_empty] and
      [environment_extend], which declare how goal terms are read as
      expressions ({!Reification}). Each denotation of a bound expression
      variable in [G] then matches any term of the goal, which is
      reified; the rule's instance is carried to the goal by the proved
      equations of the denotations with those terms. Where [G] is
      [H ⇒ C] and [H] is such a denotation, the goal is read with its
      premises: the facts chained into it, then the premises of the goal
      [P₁ ⇒ … ⇒ Pₙ ⇒ C'], as the one implication
      [F₁ ∧ (… ∧ (Pₙ ∧ ⊤)) ⇒ C']. One rule whose [H] is the denotation of
      a list of hypotheses, [⊤] at the empty list and a conjunction at a
      longer one, so serves every number of them. Only the premises that
      denotation reads as a list of one are read, each once, so that a fact
      about something else chained with them is no hypothesis of the claim
      and the theorem does not rest on it; the trace names those read.

    A goal that is itself [interpretation p] needs no claim rule. The
    problem [p] is first computed to its value with every equation of the
    goal's ancestry, as [compute] computes, so that a problem written by
    other functions, as a programme read from a file is, reaches the search
    and the checker as data, and the checker need not know how it was
    built. The certificates the native providers of the search propose
    ({!Native_search}) are checked first, whether or not the equations
    each was generated for are still the search's; when the checker
    accepts none, the search may be evaluated by checked computation in the
    goal's environment. The registration of a [kernel_search] takes that
    route without a word. For a [search], a search no provider serves, or
    whose providers could not run, is refused by default, with the reason
    and what to do: export the search, correct the provider, declare a
    [kernel_search], or set the environment variable [GRADED_NATIVE] to
    [fallback], so that a check cannot quietly take the kernel's far longer
    path. With [GRADED_NATIVE=fallback] the kernel computes such a search,
    after a [proof.fallback] warning ({!Proof_trace.warn}) that says why no
    native certificate was used and how to restore one. [GRADED_NATIVE]
    unset, empty or [strict] is the default; another value is refused. A
    computation that exceeds [limit] says why the kernel computed the
    search. A provider that runs and spends its allowance fails the
    claim with its reason, since the kernel's evaluation of the same search
    would take longer still; so does a provider generated for the search's
    current equations whose certificate the checker refuses, with what it
    computed, since the kernel would compute the same certificate. Either certificate is checked by
    {!Reflective.reconstruct}, which computes only with the visible
    equations and those the registration exports, and the method trace
    records which search ran.
    Nothing here names a library declaration or a problem family; families
    are added by registrations alone. *)

val handler : string
(** The handler name a registration gives to be used by {!tactic}. *)

val option_defaults : Reflection_registry.entry -> (string * Kernel.term) list
(** The options a registration declares, by the word after [option_] in
    the role's name, with their defaults, in the order it declares them. *)

type route =
  | Native  (** The role [search]: a native provider is expected. *)
  | In_kernel  (** The role [kernel_search]: the kernel computes it by design. *)
(** How a registration expects its search to run. *)

val search : Reflection_registry.entry -> Kernel.term * route
(** The registration's search and its route. Refuses a registration that
    declares neither a [search] nor a [kernel_search], or both. *)

val tactic :
  ?limit:int -> ?work:int -> ?options:(string * Kernel.term) list -> Computation.environment ->
  Reflection_registry.entry list -> Tactics.tactic
(** Close the goal by the first registration and claim rule, in order, that
    matches it and whose search finds a certificate the checker accepts.
    [limit] bounds the certified rewrites of each kernel computation,
    {!Computation.default_limit} by default. [work] is a native provider's
    allowance of steps, {!Native_search.default_allowance} by default.
    [options] give some of the registrations' options natural values in
    place of their defaults. Refuses a registration with another handler,
    one that does not declare every option given, a missing search or one
    whose type is not that of a function from the options' values and
    then problems to certificates, an option value of another type than
    its default, or a claim rule of another shape. Fails, with the reason of the
    first matching claim, when no certificate is accepted, adding why no
    registered native provider's certificate was used; the result is
    certified against the goal, its hypotheses, context and grade.
    Cancellation and resource limits propagate unchanged. *)
