(** Elaborate and execute tactic scripts against an explicit theory context. *)
exception Extension_error of string
(** An isolated extension crashed or returned an invalid result. Unlike normal
    tactic failure, this aborts alternatives and is reported at the method call. *)

type argument = Term of Kernel.term | Facts of Kernel.thm list
(** Parenthesised terms are elaborated with the current goal's fixed variables;
    names denote checked local or theory fact bundles. Source text never enters
    an extension's internal argument API. *)

type extension = Ident.t * (argument list -> Tactics.tactic)

val documentation : (string * string) list
(** Built-in method help shared by editor completion and hover. *)

val sections : string list
(** The words a rule section may begin with, for editor completion and
    highlighting. A method call takes positional facts or sections, never
    both, so these are only meaningful before a [:]. *)

type refinement =
  | Unnamed  (** The obligations stay as the method leaves them, unnamed. *)
  | Case_analysis
  (** [cases]: a structured proof splits the goal by the chained
      elimination fact, or by the call's term, without introducing the
      branches' parameters and premises, which [case] introduces; each
      branch is named by the split. *)
  | Induction
  (** [induct]: the method reports the principle it resolved, whose branches
      a structured proof splits the method's obligation into and names. *)
  | Coinduction of string list
  (** [coinduct]: the method's obligations, in order, take these names. *)
(** How a built-in method refines a structured proof's goal into named
    branches, which [case] then enters. *)

val refinement : Proof_script.t -> refinement
(** The refinement of a script consisting of one call of a built-in method,
    as the method table records it; [Unnamed] for any other script, a
    combination, a macro or an extension, whose obligations are not named. *)

val acts_on_every_goal : Proof_script.t -> bool
(** Whether a script consisting of one call of a built-in method acts on
    every pending goal, in its own context, rather than on the focused one,
    as [auto] does. *)

type observation = { range : Source.range; before : Tactics.goal; after : Tactics.goal list option }
(** One invocation on a focused goal. [None] means the invocation failed.
    Repeated invocations have the same range but distinct list positions.
    Backtracked alternatives and terminating attempts of [repeat] are omitted. *)

val execute : ?abbreviations:(string * Kernel.term) list -> ?finish:bool -> ?max_steps:int -> ?extensions:extension list ->
  ?chained:Fact_value.t list -> ?values:Fact_value.t list -> ?on_induction:(predicates:int -> Fact_value.t -> unit) ->
  ?premises:Kernel.term list -> ?control:Search_control.t ->
  ?observe:(observation -> unit) -> ?on_occurrences:(Parser.occurrence list -> unit) ->
  ?on_alternatives:(Proof_script.t * bool -> unit) -> Theory.t ->
  Proof_state.t -> Proof_script.t -> (Proof_state.t, Diagnostic.t) result
(** Method names are resolved before execution. Fact arguments are resolved
    when the method runs on each subgoal, including facts introduced by earlier
    steps. Names first resolve labelled facts in that goal, including qualified
    case facts such as [Suc.IH], then fall back to theory facts.

    The goals' facts are the proof context, which a method does not read,
    except the [chained] facts and the facts stating one of the [premises]:
    those are the goal's own, as the premise of an obtained thesis is.

    One call of a built-in or extension method may spend at most
    [Search_control.default.max_steps] of [control]'s steps, plus the work
    its options request ({!requested_work}); past them it ends with a
    [proof.resource] failure, which no alternative recovers from, as the
    request's own exhaustion would, leaving the rest of the request's steps
    to what follows. A macro's call is bounded by the calls of its script.

    [values] are the annotated facts of a calling structured proof. They
    are read for nothing but the case names of a rule [induct] is given by
    the label of one of them; facts of a theory carry their own.
    [on_induction] is told, each time [induct] has resolved its principle
    and before it applies it, the number of predicates its request names
    and the principle with its case metadata, so that a structured proof
    names the branches by the very rule the method applied.

    [chained] are the facts chained into the focused goal by [then],
    [from], [with] or [using], in order. As in Isabelle, [rule r] matches
    them against the first premises of [r] in turn, instantiating it, and
    applies what is left to the goal; [erule r] and [drule r] eliminate the
    first of them rather than an assumption, and match the rest against the
    premises that follow. A fact specialised for the goal, as a class law
    resolved at its dictionaries is, that does not match is tried as stated
    ({!Fact_value.general}); one that does not match either way fails the
    method. They
    reach the calls that meet the focused goal itself: both sides of [a | b],
    the body of [try], and only the first of [a; b] and the first iteration
    of [repeat]. [rule] without a rule takes the first registered
    introduction rule that applies.

    A standalone [auto] processes all pending obligations in their own
    contexts, preserving residual goals in order. Other individual calls
    refine the focused goal; [a; b] applies [b] to every result of [a].

    The combinators [a | b], [try a] and [repeat a] treat failure alike: each
    recovers exactly when a method call fails to apply to its goal, and
    nothing else. Elaboration errors such as an unknown fact, extension
    errors, exhaustion of the request's budget or of the simplifier's guard
    against a looping simpset, and cancellation propagate through all three
    and never select another branch.  So does a fault of the checker that a
    call meets, {!Internal_error.Violated}, as when the kernel refuses the
    proof a search found: it is raised as {!Diagnostic.Rejected} with code
    {!Diagnostic.Internal_exception} at that call, or at a macro's call when
    met in its script, with the goal it was run on.  A search that gives
    up at a limit of its own, such as [best (nodes n)], fails like any other
    method. [repeat] additionally stops at the first
    iteration that leaves the goal unchanged. Once the script succeeds,
    [on_alternatives] is told each of its alternatives [a | b], outermost
    first, with whether a call of [b] ran at all, in any attempt, kept or
    not: one that never ran is dead text for this goal. [control] covers the script and
    all native automation; cancellation propagates as
    {!Search_control.Cancelled}.

    A call of a method macro ({!Theory.define_macro}) runs the macro's script
    on the focused goal, as if it were written at the call, with the chained
    facts and the goal's premises it would have there; the rules and laws are
    the calling theory's, and the names in the script, of facts and of other
    methods, are read in the theory that declared the macro, with no label of
    the calling proof. A macro and every call in its body share [max_steps],
    including calls attempted in failed alternatives. A macro takes no
    arguments. Where an alternative [a | b] fails after [a] did, the failure
    of [b] is reported with the reasons of the alternatives before it as its
    causes; where a macro's
    script fails so, the macro's failure is at the call and has the reason of
    each alternative as its causes.

    Every call is noted in the {!Mechanism_usage} recording open on this
    domain, whether it succeeds or not, a call in a macro's body or a failed
    alternative included: a built-in method by its name, such as ["simp"],
    and a method macro or extension by its canonical qualified name. The
    engines the call enters note themselves.

    Each call runs in a {!Proof_trace} span when a recorder is installed. A
    call followed by the modifier [(trace)], as in [simp (trace)], records
    itself if nothing else is recording, for {!Proof_trace.take_local}; the
    modifier is no argument of the method. *)

type timed_call = {
  range : Source.range;  (** The call's script. *)
  name : string;  (** The method's name as written. *)
  seconds : float;  (** Wall-clock seconds the call ran, a failed or stopped call included. *)
  steps : int;  (** Search steps it charged to its control. *)
  budget : int;  (** The step allowance of that control, {!Search_control.maximum_steps}. *)
}
(** One call of a method in a script, as {!recording_calls} measures it. *)

type timed_calls = {
  slowest : timed_call list;  (** At most three calls, longest first. *)
  seconds : float;  (** The seconds of all calls recorded. *)
  count : int;  (** How many were recorded. *)
}
(** The calls made while recording. A call inside a macro's body belongs to
    the macro's own call, which is the one recorded. *)

val recording_calls : (unit -> 'a) -> 'a * timed_calls
(** Run the action, timing each outermost method call that {!execute}
    makes on this domain meanwhile: two clock reads and a step count per call,
    nothing when no recording is open. Recordings nest, each receiving only
    the calls made within it; a call made on another domain is not recorded.
    The recording is closed on every exit; an exception the action raises
    propagates, and its calls are not returned. *)

val requested_work : Source.range -> Ident.t -> Proof_script.argument list -> int option
(** The work a call of a built-in method explicitly requests by its options,
    read by the reader the method itself uses: [(work n)] of [smt], [sat] and
    [simp], [(limit n)] of [compute] and [certify], and [(steps n)] and
    [(nodes n)] of the searches that accept them, summed and saturating.
    [None] for a call requesting none, a call whose options the method
    refuses, and a name that is not a built-in method. A source theory's step
    allowance grows by every such request ({!Theory_resources.source_steps}),
    so a bound written for a method is never capped below itself by the
    theory's default allowance. *)

val check_macro : ?extensions:extension list -> ?on_occurrences:(Parser.occurrence list -> unit) -> Theory.t -> Ident.t ->
  Proof_script.t -> (unit, Diagnostic.t) result
(** Read the script of a method macro named [name] in the theory that declares
    it, before the macro is declared: every method it calls must be one of the
    built-in methods, an extension, or a macro of the theory, and every fact a
    call names in a section, or as the rule of [rule], [erule], [drule] or
    [exact], must be a fact of the theory.  The diagnostic is at the call, and
    a call of the macro's own name says that the macro is not declared until
    its script ends: a macro cannot be recursive.  Arguments and terms of other
    calls are read when the macro runs. Facts nested in [OF] or [simplified]
    transformations are checked recursively; literal references to the calling
    proof's facts are rejected at every depth. Each fact found is reported to
    [on_occurrences] where the script names it. *)

val prove : ?max_steps:int -> ?extensions:extension list -> ?control:Search_control.t -> Theory.t ->
  Tactics.goal -> Proof_script.t -> (Kernel.thm, Diagnostic.t) result
(** Finish through {!Proof_state.finish}; an empty goal list alone is not a
    proof. A justification that refuses is reported at the call that made its
    refinement. *)
