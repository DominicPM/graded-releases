(** Kernel replay of native clausal refutations, with optional checked theory
    evidence. Search results and callbacks carry no proof authority. *)

type prepared
(** Invocation-local checked clauses and their actual kernel atom numbering. *)

val prepare : ?atoms:Kernel.term list -> operation:string -> control:Search_control.t -> Clause.t list -> prepared
(** Number actual atoms and capture checked input clauses. The operation name
    labels refusals; every literal is charged to the request. Additional
    [atoms] reserve bounded request-local search variables for shared theory
    equalities; they add no clauses, assumptions or proof authority. *)

val problem : prepared -> Graded_solvers.Smt_engine.Logic.Propositional.SAT.Problem.problem_problem
(** Untrusted numbered input for native search. *)

val input_atom_count : prepared -> int
(** The initial numbered prefix occurring in input clauses, before additional
    theory-local atoms. Search may restrict its Boolean dimension to this
    prefix when its advertised clauses never mention the additional atoms. *)

val atom_count : prepared -> int
(** Number of distinct actual kernel atoms. *)

val atom : prepared -> int -> Kernel.term option
(** Recover an actual atom, refusing out-of-range positions with [None]. *)

type checked_clause = {
  literals : Clause.literal list;
  theorem : Kernel.thm;
}
(** A proposed initial clause and its actual kernel theorem. The theorem must
    prove falsity from no hypotheses except the opposites of these literals.
    Missing literal hypotheses may be introduced by kernel weakening; any
    other hypothesis is refused. *)

val append_checked : signature:Kernel.signature -> context:Kernel.term list ->
  bound:World.t -> control:Search_control.t -> prepared -> checked_clause list -> prepared
(** Validate and append checked clauses to the problem's initial LRAT prefix.
    Every atom must already occur in the prepared numbering, including atoms
    explicitly reserved by {!prepare}; no atom is allocated here. Before the
    returned problem can reach native search, each theorem is eagerly checked
    for its receiving signature, context, grade, literal hypotheses and
    falsity conclusion. A refusal leaves the input [prepared] unchanged.

    Existing atom numbers and initial clause identifiers are preserved. New
    initial identifiers follow the existing clauses in argument order, and
    {!input_atom_count} expands only far enough to cover the appended clauses'
    already-numbered atoms. *)

type 'certificate theory = {
  signature : Kernel.signature;
  context : Kernel.term list;
  bound : World.t;
  prove : Clause.literal list -> 'certificate -> Kernel.thm;
}
(** An invocation-local theory adapter. [prove literals certificate] proposes
    falsity under the opposite hypotheses of exactly those actual literals.
    Literal order and multiplicity are preserved for the callback, since its
    certificate may index hypotheses; only stored clauses are canonicalised.
    Replay checks its theorem against [signature], [context], [bound] and
    those hypotheses before storing it. Extra hypotheses, escaping variables,
    foreign declarations, excessive grades and wrong conclusions are refused.
    The callback is not installed globally and need not retain its certificate. *)

val reconstruct_next : ?theory:'certificate theory -> ?fresh:(Kernel.term * Kernel.thm) list ->
  ?premises:Kernel.term list -> control:Search_control.t -> prepared ->
  (unit -> 'certificate Graded_solvers.Smt_engine.Logic.Propositional.CNF.Proof.LRAT.step option) ->
  Kernel.thm
(** Consume an untrusted trace one step at a time, checking consecutive IDs,
    live hints, literal bounds and RUP cuts. Deleted entries are released.
    Theory steps are rejected unless [theory] is supplied. The reader may
    translate a backend's trace lazily without allocating a second trace.
    A refused trace or theory lemma, including a refusal by the theory's
    callback, raises {!Refusal.Refused} with the reason. A kernel rule refusing a
    step that replay builds from what it has checked is a defect of replay,
    raised as {!Internal_error.Violated} ({!Search.reconstruct}).

    Each [fresh] entry [(v, e)] declares a variable [v], with evidence
    [e : ⊢ ∃x. P x] in which [v] does not occur, for a witness that a theory
    lemma names and the atoms may mention, such as an index at which two
    arrays differ. A theory lemma may then rest on [P v] besides its
    literals' hypotheses, with [v] in its context. Once falsity is derived,
    each [P v] is discharged by ∃-elimination at [e], the last declared
    first ({!Logic.choose}), so the theorem carries [e]'s hypotheses and
    grade instead; a [v] left in another hypothesis, such as one of an input
    clause, is refused. A [v] that is not a variable, is declared twice, is
    a variable of the theory's context, or is declared without [theory] is
    refused.

    A theory lemma may also rest on each of [premises], besides its literals'
    hypotheses and the declared assumptions, such as a hypothesis of an
    input clause's theorem that the caller's theory evidence reads. A premise
    is never discharged as such: one that an accepted lemma uses remains a
    hypothesis of the returned theorem, as the input clauses' hypotheses do,
    unless it is also the hypothesis of a literal that a cut resolves. So the
    theorem shows every premise it rests on, and no premise is hidden. *)

module For_test : sig
  val reconstruct_next : ?theory:'certificate theory -> learned:(int -> Kernel.thm -> unit) ->
    control:Search_control.t -> prepared ->
    (unit -> 'certificate Graded_solvers.Smt_engine.Logic.Propositional.CNF.Proof.LRAT.step option) ->
    Kernel.thm
  (** Observe actual learned entries installed by the same streaming replayer.
      The invocation-local callback may observe or raise, but must not reenter
      replay. It is never registered or retained globally. Its faults preserve
      their exact identity across ordinary inference-refusal handlers. *)
end

type 'certificate certificate =
  | Trimmed of 'certificate Graded_solvers.Smt_engine.Logic.Propositional.CNF.Proof.LRAT.step list
  (** A trace that its producer declares trimmed. Every addition before the first empty
      clause is a dependency of that clause, the additions are numbered consecutively
      above the input clauses, and each entry is deleted after its last use. The
      generated CDCL solver's refutations have this form, since its [trim] option is set
      by default. *)
  | Untrimmed of 'certificate Graded_solvers.Smt_engine.Logic.Propositional.CNF.Proof.LRAT.step list
  (** Any other trace, such as a whole search log or a trace whose hints were pruned
      after trimming. *)
(** An untrusted trace and its producer's declaration of its form. The declaration
    carries no proof authority, because replay checks every step it reads either way.
    A trace wrongly declared trimmed only costs the replay of its unused additions, and
    each of those additions must then be a valid inference. *)

val reconstruct : ?theory:'certificate theory -> ?fresh:(Kernel.term * Kernel.thm) list ->
  ?premises:Kernel.term list -> control:Search_control.t -> prepared -> 'certificate certificate ->
  Kernel.thm
(** Replay a whole trace by {!reconstruct_next}. A [Trimmed] trace is read as it stands.
    An [Untrimmed] trace is first sliced backwards, charged to [control]. The slice
    applies structural ID, range and liveness guards to the prefix through the first
    empty clause, and retains all of that clause's ordered hint dependencies. Learned
    IDs are compacted above the unchanged input prefix, including deletions, and
    additional learned-entry deletions follow their last ordered hint use. Only
    retained inferences are reconstructed, and unused theory callbacks are not called.
    The streaming API itself remains unsliced.
    The list reader retains only the unconsumed cursor.
    The input clauses that the first empty clause's derivation
    reads are replayed from their conjunction, assumed once and proved from their
    theorems at the end, so that the work of an inference does not grow with the
    number of input clauses it rests on.
    Returns only a kernel theorem of falsity. Original input dependencies and
    every accepted theory proof's actual dependencies and grade are preserved,
    and [fresh] is as for {!reconstruct_next}. Each of [premises] that the
    returned theorem rests on is one of its hypotheses, as for
    {!reconstruct_next}. *)
