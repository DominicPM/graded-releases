(** Shared interpretation of induction arguments for method execution and
    structured case metadata. No theorem is produced by parsing a request. *)
type request = Rule of { principle : Proof_script.argument; predicates : Source.range list } | Parameter of {
  parameters : string list;
  arbitrary : string list;
  principle : Proof_script.argument option;
}

val request : Proof_script.argument list -> request
(** Read [parameters [arbitrary: names...] [rule: fact]], where [using fact]
    is the same as [rule: fact]. The colon is optional. Several parameters
    need a rule whose predicate takes them all, such as a function's
    [induct]. [rule: fact] with no parameter before it selects rule induction
    directly. Names are distinct, unqualified parameters; an induction
    parameter cannot also be arbitrary. *)

val principle_value : ?facts:Kernel.thm list -> resolve:(Proof_script.argument -> Fact_value.t list) ->
  Theory.t -> request -> Tactics.goal -> Fact_value.t
(** Resolve exactly one explicit checked theorem, or the induction theorem for
    the parameter's declared type, together with its case metadata. A chained
    relation fact, or the relation premise of a goal
    [∀xs. relation xs ⇒ property xs], fixes a rule's types, dictionaries and
    declared parameters. Missing parameters and rules fail clearly. A
    rule quantifying class dictionaries before its predicates, as one for a
    relation or function with a class context does, comes back at the
    dictionaries of the goal, so that its predicates lead and its cases are
    named on them. An explicit rule for parameter induction stated as
    Isabelle states one, [∀P x₁ … xₙ. A₁ ⇒ … ⇒ Aₖ ⇒ P x₁ … xₙ] with
    distinct parameters that no premise mentions, or with its conclusion
    quantified, comes back in the form a datatype's [induct] has,
    [∀P. A₁ ∧ … ∧ Aₖ ⇒ ∀x₁ … xₙ. P x₁ … xₙ], derived from it, each premise
    a case. *)

val case_split : control:Search_control.t -> term:(Tactics.goal -> Source.range -> Kernel.term) ->
  Theory.t -> Proof_script.argument list -> Tactics.goal -> string list * Tactics.goalstate
(** Split a goal by cases on one term, as [cases (term)] does in both a method
    script and a structured proof, and name the branches. A proposition splits
    into [True] and [False], by its decidability where that can be shown,
    and otherwise by excluded middle, which a goal stable under double
    negation, such as a negation, does without; a value of any other type
    splits by the checked theorem its type publishes as [type_name.cases],
    named by its constructors. An unqualified name that the goal still
    quantifies is introduced first, together with the binders before it,
    keeping its own name. A compound expression is read with available leading
    parameters in scope; only the prefix through its last free parameter is
    introduced. Existing fixed names keep their identities, unrelated goal
    binders stay quantified, and implication premises are not introduced before
    the split. Every branch remains an obligation whose proof is reconstructed. *)

val predicate_count : request -> int
(** Number of leading predicate parameters consumed by the request. *)

val tactic : ?facts:Kernel.thm list -> syntax:Syntax_context.t ->
  term:(?expected:Kernel.simple_type -> Tactics.goal -> Source.range -> Kernel.term) -> request -> Kernel.thm -> Tactics.tactic
(** Parameter induction generalises dependent premises, and instantiates the
    principle's predicate at the named parameters, in order, and its class
    dictionaries at the goal's. Rule induction infers
    the predicate from a goal [forall xs. relation xs => property xs], or from
    a chained relation fact and the goal. The latter abstracts the fact's
    variable arguments, retaining arguments fixed by other context facts as
    equality premises, and reconstructs the result using the supplied fact.
    The other chained facts fix no argument: each that mentions an
    abstracted argument becomes a premise of the inferred property, so that
    every case receives it at that case's arguments.
    In the goal form the rule's types, class dictionaries and declared
    parameters are those of the goal's relation premise, matched before the
    predicate is instantiated, so that a relation used at an instance of its
    types, or at parameters fixed by the proof, needs no explicit
    instantiation. A declared parameter that the premise states in terms of
    the goal's own binders is not determined by it, and must be instantiated
    by a fact transformation before use. A rule that is not a principle for
    one relation, such as a mutual one, takes the goal's class dictionaries,
    as in parameter induction. [taking (P) (Q) ...] instead supplies
    explicit predicates, including mutual induction principles; each is
    elaborated at the type the goal gives it, by matching the principle's
    conclusion against the goal, their types are matched simultaneously and
    the complete conclusion must match. *)

val coinduction_type : syntax:Syntax_context.t -> Kernel.thm -> Tactics.goal -> Kernel.simple_type option
(** Infer the invariant's type from the principle's conclusion and the goal,
    before elaborating the invariant. Returns [None] when the goal does not
    determine all its type variables; the invariant must then supply them. *)

val coinduct : syntax:Syntax_context.t -> Kernel.term -> Kernel.thm -> Tactics.tactic
(** Apply an explicit invariant to a checked coinduction theorem, at the
    goal's class dictionaries where the theorem quantifies any. Generates its
    preservation and initial-invariant obligations; reconstructs with actual
    proofs through the existing derived subgoal rule. *)
