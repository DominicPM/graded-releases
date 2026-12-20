(** Native propositional search with kernel-derived certificate replay. *)

val default_conflicts : int
(** Ten thousand conflicts of the CDCL engine's search. Every step of its search
    also charges the request's search steps, and the enclosing request's work,
    memory and cancellation controls apply. *)

type prepared
(** An invocation's checked input clauses and private atom numbering. *)

val prepare : control:Search_control.t -> Clause.t list -> prepared
(** Build an untrusted propositional search input from the actual checked
    clauses. Every literal is charged to the request. *)

val problem : prepared -> Graded_solvers.Smt_engine.Logic.Propositional.SAT.Problem.problem_problem
(** The numbered problem, carrying no proof authority. *)

val reconstruct : control:Search_control.t -> prepared ->
  'a Clausal_refutation.certificate -> Kernel.thm
(** Replay an untrusted certificate against exactly the prepared clauses.
    Certificate payloads are irrelevant because every theory step is refused.
    Refuse malformed identifiers, hints, literals and theory steps. Only
    derived kernel inferences can return the refutation. Replay uses the
    prepared native literal numbers directly, validates hints before forcing
    source proofs, and removes deleted entries from its live clause table.
    Historical identifiers are checked separately from storage. Consumed
    certificate prefixes are released when the caller does not retain them;
    native search still produces its certificate before replay begins.
    A trace declared trimmed is replayed as it stands. Otherwise a bounded
    structural scan and backward slice first remove additions outside the
    empty clause's ordered-hint dependency graph. Learned IDs and deletions
    are then compacted, and original clause IDs are unchanged. Unused
    inferences are not semantically checked, but malformed IDs, literal
    ranges, live-hint violations and any theory step are still refused
    ({!Clausal_refutation.reconstruct}). *)

exception Candidate of (Kernel.term * bool) list
(** A candidate model of the clauses, raised by {!refute} with [models]: the
    truth value the native search gave each actual atom, the clausifier's
    fresh definitional names among them. It is untrusted: a caller that
    builds a witness from it checks the witness in the kernel. *)

val refute : ?conflicts:int -> ?shown:(Kernel.term -> bool) -> ?models:bool -> control:Search_control.t ->
  Clause.t list -> Kernel.thm
(** Number the actual atoms of checked clauses, run the monitored generated
    CDCL engine ([Graded_solvers.Smt_engine], whose answers its generated checker
    has certified), and replay its refutation by intuitionistic
    unit-resolution cuts. The search stops at [conflicts] conflicts,
    {!default_conflicts} by default; an engine that loading or the lucky phases
    already answer needs none.
    Return a kernel theorem of falsity carrying the original clauses' actual
    dependencies and grades. Native models and unknown answers are refusals,
    except that with [models] a native model raises {!Candidate};
    malformed certificates cannot become theorems. A model's refusal lists the
    literals it makes true over the atoms [shown] admits (all by default),
    at most sixteen; an unknown answer's refusal names the conflict limit. No library
    declaration names, semantic encodings or trusted solver results are used. *)

val tactic : ?conflicts:int -> control:Search_control.t -> signature:Kernel.signature ->
  ?dictionaries:Dictionary_matching.dictionaries ->
  ?inhabitant:(Kernel.simple_type -> Kernel.term option) ->
  ?decision:(Kernel.term -> Kernel.thm option) ->
  ?circuits:(Tactics.goal -> Circuit_clauses.t) ->
  Kernel.thm list -> Tactics.tactic
(** Prove an ordinary goal from its premises and supplied facts. The existing
    proof-producing propositional clausifier and final discharge first surround
    the generated search in {!refute}. With [circuits], local definitions and
    reflected gates are clausified once each ({!Resolution.propositional}). If constructive clausification refuses
    an undecidable opaque atom, deterministic depth-zero proof search retains
    direct intuitionistic introductions and assumption closure as a fallback.
    A supplied [decision p] derives [p ∨ ¬p] when available;
    otherwise a classical step requires a bound admitting [C]. The actual
    decision proofs' grades and hypotheses remain in the reconstructed proof.
    Quantified propositions and arbitrary higher-order atoms remain opaque. The final
    theorem is certified against the actual signature and goal. A candidate
    model's refusal prints it over the atoms whose free variables belong to the
    goal, its premises and the facts, omitting the clausifier's fresh names. *)
