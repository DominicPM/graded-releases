(** Structured proof execution. Every completed block reconstructs a kernel
    theorem and checks it against the block's original goal. *)
type phase = Before | After | Failed | Finalised of World.t
(** Only [Finalised] records successful kernel reconstruction. Empty goals in
    an [After] observation do not certify a theorem. *)

type context_snapshot = {
  language : Theory.t;
  goal_free : bool;
  (** True for notepad forward contexts, which have no enclosing claim. *)
  variables : Kernel.term list;
  local_parameters : Kernel.term list;
  facts : (string * Kernel.thm list) list;
  current : Kernel.thm list;
  chained : Kernel.thm list;
  calculation : Proof_calculation.t;
  cases : string option list;
  deferred_goals : int list;
  (** Zero-based positions of obligations introduced by [presume]. *)
  abbreviations : (string * Kernel.term) list;
  (** Lexical term bindings; excludes the dynamic [thesis], [case] and
      calculation ellipsis abbreviations. *)
  term_bindings : (string * Kernel.term) list;
  (** Actual term environment entering this observation, including dynamic
      abbreviations. Editor experiments must use it with [language]. *)
  enclosing_claim : Kernel.term option;
}
(** The persistent structured context, including inputs waiting for the next
    claim. It is an observation, not a proof certificate. *)

type continuation
(** An immutable, executable block continuation. Retains reconstruction, lexical
    scopes, chained facts, calculations, case metadata and deferred obligations.
    Branches may share it; execution never changes the input continuation. *)

type snapshot = {
  range : Source.range;
  proof : Source.range;
  phase : phase;
  focused : bool;
  omitted : int;
  goals : Tactics.goal list;
  context : context_snapshot option;
  continuation : continuation option;
  (** Present at structured command boundaries. Focused tactic observations
      are views only and cannot be resumed as a whole structured proof. *)
}
(** Observations are ordered by execution, each scoped to the [proof] that
    encloses it. A proof's input is observed where it starts, except that a
    claim's is observed over its statement, from the claim to its proof, as
    the state the claim opens. Each state is observed once: a proof ending
    with the one enclosing it, as after [using], leaves its final state to
    that one. [focused] observations describe a single tactic invocation,
    including its produced subgoals; other observations describe the whole
    block state. *)

type result = {
  theorem : Kernel.thm;
  snapshots : snapshot list;
  source_checked : bool;
  (** Whether the authored proof was executed: true for every proof this
      module checks, false for a theorem a caller certified in its place,
      such as a theory image's. This scalar grants no theorem or publication
      authority and is separate from nominal identity. *)
}

val start : ?control:Search_control.t -> ?prelude:Tactics.tactic -> ?own:string list -> Theory.t -> Tactics.goal -> continuation
(** Begin a private proof, from its [prelude] and the labels [own] it binds
    as {!prove} does. No theorem is published into the theory. *)

val advance : ?max_steps:int -> ?extensions:Proof_method.extension list ->
  ?control:Search_control.t -> ?on_occurrences:(Parser.occurrence list -> unit) -> continuation -> Proof_text.t ->
  (continuation * snapshot list, Diagnostic.t) Stdlib.result
(** Execute a complete command block without requiring it to finish the goal.
    Commands use the same executor as source proofs. Nested claims must have
    complete proofs; a failed command leaves the supplied continuation intact.
    What the commands read is reported to [on_occurrences] as it is read. *)

val pending : continuation -> Tactics.goal list
val language : continuation -> Theory.t
val finish : ?control:Search_control.t -> continuation -> Kernel.thm
(** Reconstruct and validate the original block obligation. Reject pending
    goals, escaping assumptions, variables and excessive grades. *)

val prove : ?observe:bool -> ?max_steps:int -> ?extensions:Proof_method.extension list ->
  ?control:Search_control.t -> ?prelude:Tactics.tactic -> ?own:string list ->
  ?on_failure:(snapshot list -> unit) -> ?on_occurrences:(Parser.occurrence list -> unit) ->
  ?on_alternatives:(Proof_script.t * bool -> unit) -> Theory.t ->
  Tactics.goal -> Proof_text.t -> (result, Diagnostic.t) Stdlib.result
(** Local facts are actual theorems in the current goal. They cannot escape a
    nested proof, bypass hypothesis discharge, or enlarge its grade allowance.
    Snapshots contain immutable goals for editor inspection, not certificates.
    [observe] defaults to [true]. With [false], no snapshots, context views or
    method-event traces are built; the result and [on_failure] contain empty
    snapshot lists. Proof reconstruction, diagnostics, occurrence reporting
    and premise-use tracking are unchanged. Each method script that
    succeeds tells [on_alternatives] its alternatives, as
    {!Proof_method.execute} does; a script run more than once tells each
    run.

    A local claim ([have], [show], [obtain], [assume], [presume] and the
    like) that generalises a name for which {!Theory.hidden_constant_hint},
    consulting the theory's ancestry and unopened imports but no other
    theory of the workspace, finds a constant at a compatible type is
    refused with [term.hidden_constant] at the name, before the claim's
    proof runs. A variable meant to share the name is declared in the
    claim's [for] clause.

    Occurrence reporter failures retain their exception identity through
    statement elaboration and structured diagnostic handlers. They are caller
    faults, never authored-proof diagnostics. The same boundary applies to
    {!advance} and {!notepad}.

    A [prelude] runs against the outermost goal before the script does, and
    nowhere else. It is how a lemma's [fixes] and [assumes] reach its proof:
    the obligation stays the closed proposition, which is what the finished
    theorem is checked against, while the state the script starts from — and
    the state the editor shows — is the goal as the author presented it.

    The labels the [prelude] binds for the declaration itself, its
    premises, are [own]: they are local, so the proof may not bind them
    again at its outermost level. A label the open locale lends a proof
    ({!Theory.locale_labels}) is not, unless [own] lists it, when the
    prelude has already set the locale's fact aside for the declaration's
    own: a fact the proof binds by it shadows the locale's, as it would a
    theory's fact, in every citation, whether in [OF], [using], [from] or a
    method's arguments.

    Context extensions are exported through derived inferences. Arbitrary
    assumptions cannot escape a block, and an obtained witness is eliminated
    before its result is used in an enclosing claim. *)

val proof_seconds : unit -> float
(** The wall-clock seconds the calling domain has spent in {!prove} since
    the domain began, counting a proof run inside another once: what
    measurements weigh against the rest of checking. *)

val notepad : ?max_steps:int -> ?extensions:Proof_method.extension list ->
  ?control:Search_control.t -> ?on_failure:(snapshot list -> unit) ->
  ?on_occurrences:(Parser.occurrence list -> unit) -> Theory.t ->
  variables:Kernel.term list -> facts:(string * Kernel.thm) list ->
  Proof_text.t -> (snapshot list, Diagnostic.t) Stdlib.result
(** Check a forward block without a goal or an exported theorem. Every local
    claim is checked normally; local facts, assumptions, notation and automation
    are discarded on exit. Goal refinement commands are rejected. *)

val observe : continuation -> context_snapshot * Tactics.goal list
(** The lexical context and displayed goals of a continuation. Displaying the
    proof state does not reconstruct or certify a theorem. *)

type claim
(** A local claim, its exact enclosing continuation, and a checked source hole.
    The child inherits lexical parameters and assumptions without publishing a
    fact in its parent. The original enclosing goal remains unchanged. *)

val fork : ?control:Search_control.t -> ?on_occurrences:(Parser.occurrence list -> unit) -> continuation -> Proof_text.t ->
  (claim, Diagnostic.t) Stdlib.result
(** Suspend a structured command at its first nested proof obligation,
    reporting what the text read to [on_occurrences] as it is read. *)

val claim_continuation : claim -> continuation

val join : ?control:Search_control.t -> ?parent:continuation -> claim -> Kernel.thm ->
  (continuation, Diagnostic.t) Stdlib.result
(** Reconstruct the saved enclosing command using the supplied certificate.
    The actual local obligation, hypotheses, variables, grade and signature
    are checked again. An explicit newer parent must still admit the result.
    The helper's proof search is not rerun. *)
