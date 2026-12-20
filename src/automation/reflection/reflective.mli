(** Certificate reconstruction for reflective procedures.

    Native search and reification are untrusted. A procedure supplies a
    checked soundness theorem for its checker predicate and interpretation.
    Reconstruction computes that predicate through {!Computation}, checks
    the reification equation, and applies the theorem through the kernel.
    No library declarations or native solver answers are built in here. *)

type t
(** A checker predicate [P -> C -> prop], an interpretation [P -> prop]
    and a closed theorem [forall p c. checker p c ==> interpretation p].
    The predicate can wrap an executable Boolean checker with its reflection
    or an equation to its accepted value. *)

val instantiate_soundness : checker:Kernel.term -> interpretation:Kernel.term -> Kernel.thm -> Kernel.thm
(** Instantiate only the original theorem's type variables to its exact closed
    interface statement. Input syntax is bounded as for {!create}; no term
    instantiation or nominal declaration substitution is permitted. The result
    preserves the source theorem's actual grade and foundational provenance.
    Final closedness and receiving-signature admission remain {!create}'s job. *)

val checker_definitions : definitions:(string -> Kernel.thm list) -> Kernel.term -> (string * Kernel.thm list) list
(** The own equations of every constant the checker reaches, found through
    [definitions] under their canonical names ([f.simps], [f.def], [f.spec],
    [d.unfoldings]) and followed through their right sides and premises in
    turn, so that the result is closed under the constants it mentions.
    The interpretation is not followed: it is never computed. Shared syntax
    is visited once; every step is charged to the current work budget. *)

val find_constant : (Kernel.constant Kernel.symbol -> bool) -> Kernel.term list -> Kernel.constant Kernel.symbol option
(** A constant of the terms that satisfies the test, if there is one.
    Shared syntax is visited once; every step is charged to the current
    work budget. *)

val create : ?equations:Kernel.thm list -> ?definitions:(string * Kernel.thm list) list ->
  signature:Kernel.signature -> checker:Kernel.term ->
  interpretation:Kernel.term -> soundness:Kernel.thm -> unit -> t
(** Validate the types, exact quantified soundness statement, closedness,
    and declaration identities of a procedure. Raises {!Refusal.Refused} on refusal.
    The soundness theorem's grade is preserved, not assumed intuitionistic.
    Optional computation evidence consists of at most 128 closed theorems of unconditional
    equations (also universally quantified or conjoined), with at most 100000
    expanded syntax nodes, depth 128 and 16 MiB of labels. These finite limits
    apply even outside a request work budget; exhaustion propagates.
    [definitions] are the constants' own equations the procedure exports, by
    canonical name, as {!checker_definitions} finds them: the checker reads a
    constant by them where the receiving theory's imports show no equations
    of their own. They are a constant's meaning, not added evidence, and are
    bounded only by the work of finding them. *)

val add_equations : signature:Kernel.signature -> t -> Kernel.thm list -> t
(** Prepend invocation-specific closed computation equations to an immutable
    checked procedure. Validate only the new syntax against the remaining
    cumulative 128-theorem, 100000-expanded-node, depth-128 and 16-MiB bounds;
    the existing syntax accounting cannot be reset by repeated extensions.
    All original and new evidence is nominally admitted by the receiving
    signature. Actual grades and provenance remain unchanged and are checked
    when reconstructing the goal. No signature, source snapshot or callback
    is retained. An empty extension preserves the procedure's identity. *)

val of_soundness : ?equations:Kernel.thm list -> signature:Kernel.signature -> Kernel.thm -> t
(** Infer the closed checker and interpretation from the exact statement
    [forall p c. checker p c ==> interpretation p], then validate as in
    {!create}. Either function may already have fixed closed arguments.
    No declaration names or concrete representations are assumed. *)

val types : t -> Kernel.simple_type * Kernel.simple_type
(** The problem and certificate types, for elaborating adapter arguments. *)

val interpretation : t -> Kernel.term
(** The checked procedure's closed interpretation, for constructing the exact
    reification equation. *)

val equations : t -> Kernel.thm list
(** Explicit closed proof equations carried by the interface, in source
    order; at most 128 theorems, each possibly a quantified conjunction. They are supplied to checked computation without
    consulting hidden or ambient facts. Their actual nominal identities,
    hypotheses and foundational dependencies remain authoritative; each
    used equation must fit the current goal's permitted grade. *)

val definitions : t -> (string * Kernel.thm list) list
(** The exported own equations, by canonical name. *)

val admit : Kernel.signature -> t -> Tactics.goal -> unit
(** Check procedure identities and its soundness theorem's support against
    the current signature and goal before an adapter begins native work. *)

type candidate = {
  problem : Kernel.term;
  certificate : Kernel.term;
  reification : Kernel.thm;
      (** A checked equation [goal = interpretation problem]. Its hypotheses,
          variable context, grade and declaration identities are validated
          against the actual goal and computation environment. *)
}
(** Data proposed by a search/reification adapter. Having this record is no
    evidence that the certificate checks or that it proves the goal. *)

val reconstruct : ?limit:int -> Computation.environment -> t -> candidate ->
  Tactics.goal -> Kernel.thm
(** Compute the checker predicate to [true], apply soundness and transport
    its conclusion along the reification equation. The checker unfolds a
    constant only by the equations the imports make visible and those the
    procedure exports ({!Computation.visible_only}), never by the own
    equations of a hidden helper it does not reach. Validate the resulting
    theorem against the goal, including its hypotheses and context. Every
    inference uses the kernel; no native Boolean result is accepted.
    [limit] bounds certified computation as in {!Computation}.
    Cancellation and exhausted work/memory budgets propagate unchanged.
    All transient proof state belongs to this invocation. *)

val reconstruct_checked : control:Search_control.t -> signature:Kernel.signature ->
  t -> candidate -> checked:Kernel.thm -> Tactics.goal -> Kernel.thm
(** Apply soundness using an already kernel-proved, closed, hypothesis-free
    theorem of exactly [checker problem certificate]. This permits one
    invocation-owned evaluator to share checked normal forms across
    compilation and certificate checking. A native Boolean result supplies
    no such evidence. Validate the checker theorem's nominal declarations and
    actual grade against the receiving signature and goal, and keep all
    candidate/interface/reification and final goal checks of {!reconstruct}.
    No callback, converter or request state is retained. *)

val tactic : ?limit:int -> Computation.environment -> t -> candidate -> Tactics.tactic
(** Close a goal only after {!reconstruct} succeeds. *)
