(** Ordinary fixed-width source equations quoted through an explicitly checked
    word embedding. Quotation and native certificates have no proof authority. *)

type t
(** A source-free vocabulary and checked law templates. No theory, source
    snapshot, callback or request control is captured. The immutable signature
    admission and compiled rewrite rules belong to this descriptor. *)

exception Refused of string
(** Expected local vocabulary, schema or instantiation refusal during
    descriptor admission. Callers may decline this profile and preserve
    other proof paths. Other validation errors and caller/control exceptions
    propagate; do not blanket-catch [Failure]. The high-level {!quote} and
    {!prove} entry points return local fragment refusals as [Error]. *)

val create : ?instantiation:(Kernel.simple_type * Kernel.type_variable) list ->
  control:Search_control.t -> signature:Kernel.signature -> Reflection_registry.entry -> t
(** Validate handler [bitvector], the shared source CNF contract, typed compiler/query
    vocabulary and the source embedding. Source-carrier substitutions apply
    only to [embed], [restore], [source_width] and [source_literal]; independent
    law schemes and concrete backend roles retain their own scope.

    Each supported constructor must have an unconditional supplied semantic
    equation whose operation and ordered operand evaluations match its
    embedding law. This bounded nominal/eta shape check declines unsupported
    interfaces before search; final checked semantic transport still applies.

    The profile explicitly supplies single-equation and equation-system
    query/compiler roles, pair/list constructors and SAT constructor roles,
    the embedding/inverse, source literal and width observations, and the
    [embed_operations], [embed_size], [embed_literal], [embed_inverse],
    [equivalent_values], [refutation_sound], [system_soundness],
    [system_source_equation], [system_equations_nil],
    [system_equations_cons] and [system_equivalent_values] facts. The
    [clausal_semantics] fact and four CNF semantic roles satisfy
    {!Reflective_cnf.create}; no certificate-encoding roles are required.
    [embed_operations] bundles seventeen independently quantified laws, in order:
    conjunction, disjunction, exclusive disjunction, complement, addition,
    multiplication, unsigned division, unsigned remainder, signed division,
    signed remainder, logical left shift, logical right shift, variable logical
    left shift, variable logical right shift, masked variable logical left shift,
    masked variable logical right shift and subtraction. Fixed shift amounts and
    mask widths are closed natural terms. Every word operand supplies its own
    checked source dictionary and width; symbolic shift amounts may therefore
    use a different word width from their data operand.
    The internal [binding] constructor, [words_append] and [value_bind] roles
    must agree with a supplied closed lexical-evaluation equation. Shared
    computed terms within each operand are bound after every opaque input
    has received its index.
    Their meanings are still reconstructed against the original source words.
    An [embed_] law observing one embedded word, as [embed_value] reads the
    unsigned value of a symbolic shift amount, is how transport reads that
    observation back: the semantic guards evaluate around each leaf's
    observations, as around its embedding, rather than unfold them.
    [source_reductions] contains the checked equation reducing source negation.
    Its right side contains no negation; all quantified parameters occur on the left.
    Each source operand occurs once on the right, so lowering does not
    duplicate its quoted syntax.
    Quotation uses this checked reduction to existing compiler operations,
    and source transport applies the same evidence to the original goal.
    Optional [literal_] facts identify ordinary literal syntax by checked equations.
    [natural_zero], [natural_one], [natural_add] and [natural_multiply]
    bind closed prelude operations; optional [natural_quotient],
    [natural_remainder], [natural_le] and [natural_less] bind further closed
    capabilities. Facts whose roles start with [natural_] are kernel-projected into individual
    arithmetic laws. No caller arithmetic registrations are consulted for
    those internal scalar laws. *)

type limits = {
  syntax : Quotation_bounds.limits;
  inputs : int;
  width : int;
  nodes : int;
  wires : int;
  fuel : int;
  work : int;
  (** Aggregate {!Work_budget} charges, including explicit native steps.
      Cancellation polls do not consume this allowance. The caller's search
      counter and parent work limits remain independently enforced. Exhaustion
      raises {!Search_control.Resource_limit}; it is never an unsupported
      fragment result which a driver could follow with source unfolding. *)
}
val default_limits : limits
(** Default bounded quotation, compilation and native-search limits. The wire
    field is only an admission ceiling: quotation supplies the exact measured
    bound to the checked compiler, so no ceiling-sized allocation occurs. The
    separate work field continues to bound native and kernel processing. *)

val with_computation_environment : Computation.environment -> t -> Tactics.goal ->
  (Computation.environment -> 'a) -> 'a
(** Invoke a callback with the descriptor's explicit scalar capabilities and
    arithmetic evidence. Recheck receiving declarations, support and goal
    scope; protect caller callbacks without creating or resetting a work
    allowance. The callback must not retain the environment or evaluators
    created from it. No ambient theory registrations are installed. *)

val clausal_interface : t -> Reflective_cnf.t
(** Reuse the descriptor's already admitted source-clause interpretation. *)

type native_query = private
  | Equality_query of {
      compilation : Kernel.term;
      expression : Graded_solvers.Bitvector_compiler.Logic.SMT.BitVector.Syntax.term;
    }
  | System_query of {
      premises :
        (Graded_solvers.Bitvector_compiler.Logic.SMT.BitVector.Syntax.term *
         Graded_solvers.Bitvector_compiler.Logic.SMT.BitVector.Syntax.term) list;
      left : Graded_solvers.Bitvector_compiler.Logic.SMT.BitVector.Syntax.term;
      right : Graded_solvers.Bitvector_compiler.Logic.SMT.BitVector.Syntax.term;
    }
  | Zero_query of {
      left : Graded_solvers.Bitvector_compiler.Logic.SMT.BitVector.Syntax.term;
      right : Graded_solvers.Bitvector_compiler.Logic.SMT.BitVector.Syntax.term;
    }

type quoted_premise = private {
  proof : Kernel.thm;
  source_left : Kernel.term;
  source_right : Kernel.term;
  ast_left : Kernel.term;
  ast_right : Kernel.term;
}

type quotation = private {
  problem : Kernel.term;
  native_query : native_query;
  bounds : Kernel.term;
  wire_bound : int;
  (** Proposed frontier including the output XOR block or two observation wires. *)
  node_bound : int;
  (** Input admissions and operand visits, plus an output-XOR visit for equations. *)
  width : int;
  widths : Kernel.term;
  left : Kernel.term;
  right : Kernel.term;
  environment : Kernel.term;
  leaves : Kernel.term list;
  dictionary : Kernel.term;
  width_proof : Kernel.thm;
  premises : quoted_premise list;
  leaf_widths : int list;
  leaf_dictionaries : Kernel.term list;
  leaf_width_proofs : Kernel.thm list;
  leaf_embeddings : Kernel.term list;
}
(** Invocation-owned proposed query and actual embedded input environment.
    This record is data, not evidence for its interpretation. *)

type source_guards = private {
  widths : Kernel.thm;
  left_value : Kernel.thm;
  right_value : Kernel.thm;
}

val source_guards : ?limits:limits -> ?limit:int -> Computation.environment -> t -> quotation ->
  left:Kernel.term -> right:Kernel.term -> Tactics.goal -> source_guards
(** Reconstruct the actual input-width and two source-value equations for the
    supplied operands in the receiving scope. This proves neither an equality
    between the operands nor the requested goal. The exact source evaluation
    and embedding guards are kernel-checked, retaining grade and hypotheses.
    [limit] bounds certified rewrites; by default the invocation's
    [limits.work] allowance does. *)

val quote : ?limits:limits -> Computation.environment -> t -> Tactics.goal ->
  (quotation, string) result
(** Discover the actual typed equation and every focused equality at the same
    registered word carrier. Repeated opaque source leaves
    share an input block; supported Boolean operations, addition, multiplication,
    unsigned and signed division and remainder, subtraction and fixed, variable
    or masked shifts are
    recognized by the supplied closed embedding laws, not printed names.
    Each opaque input width is obtained using an explicit checked equation at
    that input's actual dimension dictionary. Proposed wire/node bounds count the resulting
    lexical syntax, including every binding header and variable reference,
    and stay within [limits]. Oversized or unsupported syntax refuses; caller faults and
    budgets propagate. No source snapshot or control escapes in the result. *)

type prepared
(** One invocation's generated compilation, exact checked source CNF projection
    and private native numbering. The generated problem is accepted only after
    structural comparison with the independently reconstructed source problem.
    Only immutable logical terms/evidence remain;
    no computation environment, source snapshot, callback or control escapes. *)

val prepare : ?limits:limits -> ?limit:int -> Computation.environment ->
  t -> quotation -> Tactics.goal -> prepared
(** Run the generated compiler, check the closed compilation and clauses
    equation independently, derive kernel clauses under an arbitrary source
    model, and reject any disagreement. A proposer must search exactly
    {!problem}; guessing the compiler's numerical wire IDs is insufficient. *)

val problem : prepared -> Graded_solvers.Smt_engine.Logic.Propositional.SAT.Problem.problem_problem

val reconstruct : ?limits:limits -> ?limit:int -> Computation.environment -> prepared ->
  certificate:'a Clausal_refutation.certificate -> Tactics.goal -> Kernel.thm
(** Kernel-replay the exact prepared proposal, establish source CNF
    unsatisfiability, and apply the supplied checked compilation-refutation
    theorem. Specialise its universal validity at the actual input environment,
    check both source evaluations and recover the original equality through
    the admitted embedding inverse. [limit] bounds the certified rewrites of
    reconstruction; by default the invocation's [limits.work] allowance does.
    A prepared circuit paired with another
    source goal must still pass those guards. Budgets and faults propagate. *)

val prove : ?limits:limits -> ?limit:int -> Computation.environment -> t ->
  Tactics.goal -> (Kernel.thm, string) result
(** Quote ordinary symbolic word goals, run monitored untrusted SAT and replay
    its exact proposal through [reconstruct]. Unsupported fragments and native
    candidate models return [Error]; private and caller work exhaustion are
    resource failures. Caller cancellation/resource exhaustion,
    out-of-memory and callback faults propagate. Quotation, native search and
    replay share one cumulative [work] allowance; enclosing caller budgets
    also apply to descriptor construction. No request, source or search result
    enters a global cache. Focused word equalities are compiled jointly with
    the conclusion over one quoted input environment. Other hypotheses remain
    outside this fragment. *)

(** Why {!prove_zero} gives no theorem: the native search found a model of
    the observations' difference, which no other profile can refute, or the
    goal or search gave no proof here for the reason given. *)
type zero_refusal = Candidate_model of string | Unproved of string

val prove_zero : ?limits:limits -> ?limit:int -> Computation.environment -> t ->
  Tactics.goal -> (Kernel.thm, zero_refusal) result
(** Match an equality of the profile's two checked zero observations, compile
    both observed source words over shared inputs, run monitored SAT, replay its
    exact certificate and transport [zero_equivalent] through [zero_values] to
    the original Boolean equality. A native candidate model returns
    [Candidate_model], and an unsupported observation shape or a search with
    no certificate [Unproved]; work exhaustion and caller faults escape. *)
