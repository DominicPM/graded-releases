(** Kernel replay of the SMT engine's refutation certificates
    ([Logic.SMT.Certificate]).

    A certificate with a leaf that has no replayer is refused first, by its
    leaf kind ({!unsupported}). The extracted checker
    ([Logic.SMT.Certificate.Check.check], exported in
    [Graded_solvers.Smt_engine]) then runs as a fast filter with no
    proof authority: a certificate it refuses is refused before any kernel
    work. The refutation is then replayed by
    {!Clausal_refutation.reconstruct}. The input clauses are the units of the
    assertions, then of the quotation's definitions ({!Smt_terms.definitions}),
    each refuted under the denial of its atom by the assertion's theorem or
    the definition's, by its kind:
    - [Case], a definition [t = r] or [c ⇒ t = r] of a case analysis [t]
      on a value [v], [c] a tester at [v]: its closed theorem from the
      cases law at [v], the eliminator's equations and the selectors' at
      each constructor, at grade I;
    - [Unfolding], [c a₁ … aₙ = r]: the kernel's definition
      [c = λx₁ … xₖ. b] of the constant, its type variables instantiated
      at the application, applied to each argument by application
      congruence, and the redexes at the head of the result's spine
      reduced by β-conversion, with no search; the result must be the
      quoted equation up to α-equivalence. The theorem's grade is the
      definition's, which quotation admits only at grade I, joined with
      the support of the application's own types and terms;
    - [Cited], an instance [h a₁ … aₙ = r'] of a cited fact that defines
      [h]: the fact's asserted theorem specialised at the witnesses, which
      must give the quoted equation.
    None of these adds a proof rule: each is kernel inference from a
    definition, a datatype law or an assertion. Every lemma is proved by
    the kernel replayer of its leaf:
    - a congruence explanation, by kernel congruence over the terms of its
      nodes;
    - Farkas weights, by the kernel arithmetic replayer over the comparisons
      of the clause ({!Linear_arithmetic.reconstruct_weights});
    - an integer branch tree, by the same replayer with case splits, each
      leaf's weights cleared to an integer combination of its branch's
      constraints ({!Linear_arithmetic.reconstruct_integer_refutation});
    - a degree-two product certificate, by the same replayer over the
      weighted products, equation multiples and squares that it names, each
      derived in the kernel, an affine multiplier or root being denoted at
      the carrier of the clause's comparisons
      ({!Linear_arithmetic.reconstruct_products});
    - a definitional clause of an integer quotient or remainder by a
      positive numeral, or of an absolute value, by the arithmetic method
      under the laws its carrier registers for the operation
      ({!Linear_arithmetic.arithmetic_method_tactic});
    - a definitional clause of an integer quotient or remainder by any other
      divisor, a term, zero or a negative number, whose clauses are guarded
      by the divisor's sign and cite a product, by the same method from the
      laws of division at its dividend and divisor
      ({!Linear_arithmetic.division_laws});
    - a clause of the split of an equation between arithmetic terms into its
      two comparisons, a half of [x = y ⇔ x ≤ y ∧ y ≤ x], by the carrier's
      order laws ({!Linear_arithmetic.order_laws}), proved once for the
      replay: the equation rewrites reflexivity [x ≤ x] to a comparison,
      and antisymmetry gives the equation from both; a clause of another
      shape, by the arithmetic method under those laws and totality;
    - a read lemma of arrays, by the law of the arrays descriptor of the
      carrier of its store or constant array ({!Array_solver.read_same},
      {!Array_solver.read_other}, {!Array_solver.read_constant}) at the read
      that its clause equates, under the guard as the law states it, or by
      beta-reduction for a constant array written as an abstraction;
    - an array extensionality lemma [Extensional a b k w], the clause
      [a = b ∨ ¬(a k = b k)], by the assumption [a k = b k ⇒ a = b] on which
      its witness [k] is declared fresh to {!Clausal_refutation.reconstruct};
    - a datatype lemma, by the laws the datatype registry holds for the
      instance of its nodes ({!Smt_terms.instance}): the injectivity or
      distinctness law of the constructors of an equation, the eliminator's
      equation at a construction for a tester, the same after the
      selector's definition for a selector, the cases law of a value, with
      fresh witnesses for each case's fields, for exhaustiveness, eta and
      expansion, and, for a cycle through the fields of constructions of one
      instance, the subterm relation's equations and the definition of its
      well-foundedness, by induction at the predicate of being off the
      cycle, a read [a j] of an array [a] that a function-space field [x]
      equals reaching the value [x j] stored in that field;
    - a definitional clause of a connective or a proxy by structural
      chaining ({!Propositional_chaining}), failing which by intuitionistic
      search ({!Iprover}), over the hypotheses of its literals with each
      argument of its node a fresh proposition, since the clause is a
      tautology whatever its arguments are, and that refutation
      instantiated at the arguments;
    - a definitional clause of a conditional, the case analysis [e x y v]
      whose condition is the tester [c] of the first of two constructors
      without fields at [v] ({!Smt_terms.conditional_instance}), by the
      cases law at [v]: in each case the eliminator's equation gives [c]
      or [¬c] and [t = x] or [t = y], and these refute the clause's
      hypotheses propositionally;
    - a rewriting lemma [¬r ∨ r'] without word steps by its steps, bottom
      up: each step's node, with the arguments that earlier steps
      rewrote, by congruence, and that to the step's result over the
      subterms that the two share as fresh propositions, by reflexivity or
      the symmetry of equations, or by structural chaining, which reads the
      regrouped, reordered and repeated conjunctions and disjunctions of a
      rewrite and their units as they are and splits on the excluded
      middles that a classical step needs, or else by the same search; a
      step of the simplification of arithmetic, by the arithmetic method at
      the goal's laws ({!Linear_arithmetic.arithmetic_method_tactic}): the
      fold of ground arithmetic and the removal of a sum's zero summands
      by their equations, and the decision of a comparison of numerals or
      of a term with itself, or of an equation between numerals, by the
      formula or its negation; the equations, joined by transitivity, give
      [r = r'], so [r'] from the hypothesis [r] where [r'] is the target
      and no step is classical, and otherwise falsity against the
      hypotheses [r] and [¬r'], from which each excluded middle is
      discharged by its double negation, which holds intuitionistically. A
      step that rewrites a conditional, as the node or an argument, or
      whose rule does not relate its sides as they stand while it has
      conditionals below it, is replayed by the cases of the values of
      their conditions, at most four, each case with every such value its
      constructor and each case analysis at a constructor reduced by the
      eliminator's equation, the reduced sides related by the step's rule
      or, for formulas, each decided to [⊤] or [⊥] by a tautology or the
      arithmetic laws. A step of arithmetic without the goal's laws is
      refused naming its rewrite;
    - either of these where that finds no proof, and any other rewriting
      lemma, by structural chaining, failing which by intuitionistic search,
      over the hypotheses of its literals, each equation among them read in
      both orientations, since the core orders the arguments of the
      equations it builds, and, when neither finds a proof, again with every
      equation within the hypotheses and the target in the term order,
      since a rewrite orders
      the arguments of equations anywhere within a formula, such as the
      conjuncts of a conjunction; the word steps of a rewriting lemma first
      rewrite those hypotheses and the target by their equations at the
      quotation's machine words ({!Word_replay.equations}), given
      [computation];
    - an instance [Instance k ts] of a quantified fact, the clause
      [¬q ∨ i] of the fact's atom [q] and the instance [i] of its matrix at
      the nodes [ts], by ∀-elimination of the closed universal that [q]
      stands for ({!Smt_terms.quote_fact}) at the terms of [ts], in binder
      order, provided that this is [i]'s term. A node under a binder of a
      fact has no term, so no instance term has a bound variable free.

    A fresh constant that a datatype expansion [Expand u e xs ws] chooses
    as a witness stands for the field of [u] at its place among [xs] when
    [u] is an application of [e]'s constructor: the eliminator at the
    field's type, selecting that field in [e]'s constructor's branch and
    giving the witness's inhabitant in [ws] in every other, applied to [u].
    So no witness needs a choice, and the expansion holds of these terms. A
    fresh constant that no leaf chooses as a witness stands for the first
    node of its sort, as the checker's chosen node does; every lemma holds
    whatever its value. A fresh constant that an array extensionality lemma
    [Extensional a b k w] chooses as its index [k] stands for a fresh
    variable, named apart from the context, every quoted term and each
    other witness, declared with the evidence [⊢ ∃x. a x = b x ⇒ a = b]:
    were there no such [x], every [x] would have [a x = b x], by reductio,
    so [a = b] by extensionality, and the inhabitant [w] would be one. The
    refutation discharges the assumption by ∃-elimination at that
    evidence, so it rests on the classical reductio, at grade [C], and is
    refused under a bound that does not admit [C] ({!unsupported}). A
    fresh constant of a sort with no earlier node is refused, since the
    sort may be empty.

    The witnesses [w̄] of a Skolem lemma [Skolem k ws], whose clause
    [q ∨ ¬b] says that the fact [q ≡ ∀x̄. φ] holds or its matrix fails at
    them, stand for fresh variables declared with the evidence of the
    choice [∃w̄. q ∨ ¬b], which is assumed: the lemma holds under its
    opened body. Once the refutation concludes falsity, the choice is
    discharged: its failure gives [¬¬φ] at every [w̄], so [φ] where the
    matrix is stable under double negation, as the checker's test reads it
    (a negation, a conjunction of stable parts, an implication to a stable
    consequent, an equivalence of stable sides, or a propositional
    combination of comparisons that the arithmetic laws decide), at the
    grade of those laws, and by reductio where the bound admits [C]; so
    [q], which at quoted terms of the witnesses' types makes the choice
    hold. A matrix that neither makes
    stable is refused as {!Lacking_laws}, and so is a witness type with no
    quoted term. Chaining ({!chain}) refuses a Skolem lemma, whose choice
    only a refutation of falsity discharges.

    A bit-blasting lemma replays at the machine words of the quotation
    ({!Word_replay}), given [computation] and an interface of the words that
    binds the realizability of the reference blaster
    ({!Word_replay.missing}). The wires of the refutation are then the atoms
    [lift (v n)] of a fresh variable [v], named apart from every other term,
    declared with the evidence that the telescope is realized at the words
    of its opaque entries, which the refutation, and chaining
    ({!chain}), discharge by ∃-elimination at grade [I]: a gate clause holds
    of [v], and a link's wire holds exactly when its comparison of the
    source words does. The unit clause of an equation of words that the
    bit-vector theory decides by linear forms, which preprocessing did not
    see, such as an equation in a fact's instance, replays by the same
    interface's soundness of that decision ({!Word_replay.decided_equation}),
    at grade [I].

    The first clause of the unfolding of a denied membership reads that its
    word is over the alphabet from an asserted membership
    ({!String_replay.unfold}), so the hypotheses of the asserted
    memberships' theorems are premises of the reconstruction: a lemma may
    rest on them besides its literals' hypotheses, and the refutation
    carries them, as it carries those of the input clauses.

    Every other certificate is refused by its class ({!refusal}):
    - a gap in replay's coverage ({!gap}): a definitional clause of an
      exclusive or or a distinctness, of a conditional whose condition is
      not the tester that quotation writes, and of a real quotient, an
      integer part or an integer test, an acyclicity
      lemma across datatype instances that are not the sorts of one group
      at one instance nor a nested datatype and its containers, through a
      nested container without membership equations at its constructors,
      over a datatype without a recorded subterm relation or such a group,
      or with a read that does not follow the field step to the array it
      reads, and the string lemmas and clauses that {!replay} names;
    - an interface that the goal lacks: a bit-blasting lemma, a word
      equation or a wire of a bit-blasting telescope without the replay of
      bit-blasting lemmas, and a string lemma without the goal's
      computation or the laws of its strings interface;
    - a grade that the goal's bound does not admit, as for array
      extensionality below [C];
    - an arithmetic leaf without the goal's arithmetic laws;
    - a malformed certificate, with a definitional clause of an absent node
      or of a node that has no definitional clauses, which the engine never
      emits, or one that breaks a symmetry of the assertions, which the
      route's search never makes.
    Every other rule used holds at grade [I], so the theorem rests only on
    the assertions' theorems, a cited universal fact among them, the source laws of the arrays descriptors and
    the registered laws and selector definitions of the datatypes, at their
    own grades, and, when an array extensionality lemma occurs, on
    reductio, at [C]. *)

type certificate =
  Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node
  Graded_solvers.Smt_engine.Logic.SMT.Certificate.Basic.certificate
(** A refutation certificate of the extracted engine, over the nodes of its
    term table. *)

exception Lacking_laws of string
(** An arithmetic lemma that the laws visible to the goal do not replay,
    since its carrier lacks a law that reading its atoms needs, or a law of
    division that a clause of a quotient by a divisor term needs, as the
    reason names. This is a gap in the goal's context rather than a defect
    of the certificate or the replayer. *)

type gap =
  | Exclusive_or_definition
      (** A definitional clause of an exclusive or, which only an SMT-LIB
          script writes: quotation reads [¬(p ⇔ q)] as a negated
          equivalence. *)
  | Conditional_definition
      (** A definitional clause of a conditional whose condition is not the
          tester of the first of two constructors without fields, which only
          an SMT-LIB script writes. *)
  | Distinctness_definition
      (** A definitional clause of a distinctness, which only an SMT-LIB
          script writes: quotation reads disequalities as negated
          equations. *)
  | Quotient_definition
      (** A definitional clause of a real quotient by a term. Only SMT-LIB
          scripts emit one: [smt] reads a field's quotient as an
          uninterpreted term and asserts the field's quotient laws at it,
          which say what the engine's definition says. *)
  | Cycle_across_instances
      (** An acyclicity lemma whose cycle crosses datatype instances that
          are not the sorts of one group declared together, at one instance
          of its parameters. *)
  | Cycle_without_subterm_relation
      (** An acyclicity lemma over a datatype with no recorded subterm
          relation, declared in no group with others. *)
  | Cycle_without_membership_equations
      (** An acyclicity lemma through a nested container whose membership
          has no equation at the constructor of one of its steps
          (the nesting's [member_equations]): a container
          without a registered interface, or a constructor with a field
          that holds members otherwise than as an element or a value of the
          container itself. *)
  | Read_out_of_order
      (** An acyclicity lemma with a read step that does not follow the
          field step to the array it reads. *)
(** A leaf or certificate shape that the engine emits and replay does not
    cover yet: no registration or grade would replay it. Each constructor
    goes when its replay lands. *)

type refusal =
  | Gap of gap  (** A gap in replay's coverage. *)
  | Interface of string
      (** The goal lacks an interface that the leaf's replay reads, or the
          goal's computation, as the reason names: a registration to add. *)
  | Grade of {what : string; world : World.t}
      (** The leaf's replay rests on [world], as [what] says, which the
          goal's bound does not admit. *)
  | Laws of string  (** The named arithmetic leaf has no arithmetic laws of the goal. *)
  | Context of string
      (** The goal lacks a fact replay needs, as the reason names: a string
          clause that holds of the words of SMT-LIB's alphabet but not of
          every source word, at a word that no asserted membership puts over
          the alphabet ({!String_replay.Alphabet}). *)
  | Malformed of string
      (** The certificate has a shape that the engine never emits on the
          route, as the reason names: a defect of the engine rather than of
          replay's coverage. Such shapes are a string clause that the
          predicate of its kind names ({!String_replay.Shape},
          {!String_replay.evaluation_refusal},
          {!String_replay.split_refusal},
          {!String_replay.star_slice_refusal},
          {!String_replay.star_append_refusal},
          {!String_replay.star_factor_refusal},
          {!String_replay.derivation_refusal} and
          {!String_reduction_replay.refusal}), and a refutation that breaks a
          symmetry of the assertions: only the solver of SMT-LIB scripts
          breaks one ({!Smt_route.engine}), so replay has none to replay. *)
(** Why replay refuses a certificate before any kernel work, by class. *)

val reason : refusal -> string
(** The message of a refusal, naming the refused leaf or shape. *)

val replay :
  control:Search_control.t -> signature:Kernel.signature -> context:Kernel.term list ->
  bound:World.t -> ?arithmetic:Algebra_laws.environment * Linear_weights.limits ->
  ?computation:Computation.environment -> Smt_terms.t -> assertions:(int * Kernel.thm) list ->
  certificate -> Kernel.thm
(** [replay ~control ~signature ~context ~bound ?arithmetic ?computation
    quotation ~assertions certificate] proves falsity from the hypotheses of
    the assertions' theorems. Each assertion is the position of its Boolean
    node in the quotation, with a theorem of the node's term, in the order
    the certificate numbers them, before the definitions that
    {!Smt_terms.problem} asserts after them. [arithmetic] gives the laws
    and allowances
    of the arithmetic replayer; without it an arithmetic leaf is refused. The
    numbers of the certificate's weights and splits are read under the
    coefficient allowance of those limits. [computation] is the goal's
    computation, by which the unfoldings of memberships, the loops of
    words, the lengths of words, the evaluations of string operations, the
    reductions of slices, characters and first differences, and the
    disequalities of words replay through the laws of the quotation's
    strings interface ({!String_replay}, {!String_reduction_replay}), the
    arithmetic leaves among them under [arithmetic]; without it every
    string lemma is refused, as is an unfolding without an interface that
    binds the memberships and their laws ({!String_replay.missing}), the
    first clause of a denied membership without the laws of the alphabet
    ({!String_replay.unfolding_missing}), a loop without one that binds the
    laws of words that meet themselves again ({!String_replay.loop_missing}),
    a length without the laws of lengths ({!String_replay.length_missing}),
    an evaluation without the matcher's law
    ({!String_replay.evaluation_missing}), a reduction without the laws of
    slices or of first differences that it reads
    ({!String_reduction_replay.missing}), a disequality without the laws
    of first differences ({!String_reduction_replay.disequality_missing}),
    the clauses of unfoldings that {!String_replay.refusal} names, at the
    assertions' Boolean nodes, so that the first clause of a denied
    membership replays at a word that an asserted membership puts over the
    alphabet, resting on that assertion's hypotheses, the evaluations that
    {!String_replay.evaluation_refusal} names and the reductions that
    {!String_reduction_replay.refusal} names. By
    [computation] too, the bit-blasting lemmas replay through the
    quotation's machine words, as above.

    A constructor split [Cases k branches] replays by the registered cases
    law of the datatype of [k]'s node at its term [t], at grade [I]. In
    each case [t = c xs], at fresh variables [xs] named apart from the
    context, every quoted term and the fields of the enclosing splits, the
    branch's certificate refutes the assertions with that equation asserted
    after them, over the nodes that the checker appends for the branch
    ([Check.branch_nodes]), its field constants standing for [xs]; the
    branch's equation node must state the case. ∃-elimination discharges
    each case and ∨-elimination joins them.

    Distinct nodes may denote one kernel atom, as the comparison [x ≥ y]
    that the engine interns for the split of an equation denotes [y ≤ x]. An
    arithmetic leaf reads that atom once, and a propagation hint that the
    shared atom leaves satisfied is dropped, since it propagates nothing over
    the kernel atoms; the clausal checker judges every hint kept.
    @raise Refusal.Refused naming the refused step or leaf.
    @raise Lacking_laws when the carrier of an arithmetic leaf lacks a law
    that reading its atoms, or a quotient by a divisor term, needs.
    @raise Linear_weights.Beyond_allowance when a number or a count of the
    certificate exceeds the allowances of [arithmetic]. *)

type session
(** A certificate prepared for replay: gated, checked, and with the
    certificate's nodes denoted in the kernel, those of a split's branches
    when replay opens the branch at its fields' variables. *)

val prepare :
  control:Search_control.t -> signature:Kernel.signature -> context:Kernel.term list ->
  bound:World.t -> ?arithmetic:Algebra_laws.environment * Linear_weights.limits ->
  ?computation:Computation.environment -> Smt_terms.t -> assertions:(int * Kernel.thm) list ->
  certificate -> session
(** [prepare] takes the arguments of {!replay} and does its work up to the
    kernel proof: the gate ({!unsupported}), the extracted checker, the
    theorems of the quotation's definitions, the denotation of the
    certificate's nodes, a witness's among them, and the string replay that
    [computation] gives. So a session is proved by
    {!refutation} or by {!chain} with no second search or check.
    @raise Refusal.Refused naming the refusal. *)

val words : session -> Word_replay.t option
(** The replay of the session's bit-blasting telescope, whose wires are
    atoms of its lemmas, when the certificate blasts or rewrites words; none
    for a split, whose branches each have their own. *)

val lemma_atoms : session -> Kernel.term list list
(** The kernel atoms of the literals of each lemma of the certificate, in
    proof order: a node's term, or the atom of a wire; none for a split,
    whose branches' atoms may mention their fields' variables. *)

val refutation : session -> Kernel.thm
(** Falsity from the hypotheses of the assertions' theorems, as {!replay}
    proves it, which is [refutation (prepare …)].
    @raise Refusal.Refused naming the refused step or leaf.
    @raise Linear_weights.Beyond_allowance as for {!replay}. *)

val chain :
  decide:(Kernel.term -> Kernel.thm option) -> ?denial:Kernel.term -> session -> Kernel.term ->
  (Kernel.thm, string) result
(** [chain ~decide ?denial session g] proves [g] from the assertions other
    than [denial], by default [¬g], so that a session that refuted the
    premises with the denial [¬w] of a conjunction [w] chains to a conjunct
    of [w] with [~denial:¬w]. It does so at
    their grade and the grades of the laws used, with no reductio, by unit
    propagation over the certificate's lemmas, which hold whatever the
    assertions are. The atoms known start as the assertions, true; the
    negation [¬b] of an atom known true makes [b] false. A lemma fires when
    no literal holds and at most one is open:
    - falsity when no literal is open, by its replayer, and then [g] by ex
      falso;
    - the negation of the atom of a sole open negative literal, by its
      replayer under that atom and ¬-introduction;
    - the atom [q] of a sole open positive literal, by its replayer with [q]
      as its target: congruence proves an equation it explains, or a
      Boolean atom from [⊤ = q]; ∀-elimination an instance; structural
      chaining or intuitionistic search a definitional or rewriting
      clause's atom; the read,
      injectivity, tester, selector, eta and expansion laws the equation or
      atom they conclude; and Farkas weights that deny [q] alone the sum of
      the asserted comparisons that [q] is. A replayer that proves falsity
      under [¬q] instead, as the other arithmetic ones do, gives [q] by
      cases on [q ∨ ¬q] where [decide] proves that, once for each atom, as
      the route's decision of an atom does by the arithmetic laws, the
      decisions of equations and, for a wire of a bit-blasting telescope,
      the cases of its Boolean ({!Word_replay.decide_wire}), or, before
      [decide] is asked, where [q] is a tester at a value of a quoted
      datatype instance, by the cases law at that value, at grade [I].
    An equation is known in either orientation, and any other atom up to
    the orientation of the equations within it, since a rewrite orders the
    arguments of equations anywhere within a formula: a premise and the
    engine's copy of it are one atom, so a split on one of them settles
    both. Each fired theorem must rest
    on its clause's other hypotheses, each discharged by the known theorem
    of it, and on the assumptions of the refutation's fresh variables, as
    the replay of a bit-blasting lemma rests on the realization of its
    telescope at the wires' assignment; the theorem of [g] discharges these
    by ∃-elimination at grade [I], as {!refutation} does. A fired theorem
    may also rest on the hypotheses of the asserted memberships other than
    the denial of [g], as the replay of a denied membership's first clause
    does, which [g]'s theorem keeps, since they are the premises chaining
    starts from. Chaining ends at [g] known true, or for a conjunction [g]
    each of its conjuncts known true, at falsity, or at a fixpoint.

    At a fixpoint chaining splits into two cases, each chained in turn and
    each required to end at [g] or falsity, joined by ∨-elimination: on a
    known disjunction [a ∨ b] whose disjuncts are both unknown, when a
    lemma mentions one, or one is [g], a disjunction or falsity, each case
    with its disjunct known true; or else on an open atom [q] of a lemma
    that [decide] decides, by cases on [q ∨ ¬q]. Known
    disjunctions come first. Splits nest at most eight deep, and make at
    most four cases for each lemma in all. Neither rule needs reductio, so
    the theorem stays at the grade of the assertions and the laws used.

    A case that no split closes is [Error], naming where its chaining
    stopped: the first lemma in proof order that a replay could not fire,
    or else the first that splits into cases on several open positive
    literals, one that chaining reached, with a literal falsified, first,
    or else the first with several open literals. A certificate with an
    array extensionality lemma is not chained, since its replay chooses the
    lemma's witness classically.

    Through a constructor split chaining proves [g] in each branch, under its
    case, and the cases law joins them, as {!refutation} does; the split is
    the certificate's, so it is not counted among chaining's own. The first
    branch whose chaining stops is the [Error].
    @raise Linear_weights.Beyond_allowance as for {!replay}. *)

val extensional_pairs : Smt_terms.t -> certificate -> (Kernel.term * Kernel.term) list
(** [extensional_pairs quotation certificate] are the arrays [a] and [b] of
    each array extensionality lemma [Extensional a b k w] of the certificate,
    in proof order, each pair once, denoted in [quotation] extended by the
    certificate's nodes; a pair that has no term is left out, and a
    certificate that splits or breaks a symmetry has none. A client that
    proves [a = b] otherwise, as pointwise at grade [I], can assert it and
    search again, so that no lemma chooses a witness. *)

val unsupported :
  ?arithmetic:Algebra_laws.environment * Linear_weights.limits -> ?bound:World.t ->
  ?computation:Computation.environment -> ?asserted:int list -> Smt_terms.t -> certificate -> refusal option
(** [unsupported ?arithmetic ?bound ?computation ?asserted quotation
    certificate] is the refusal that {!replay} with the same [arithmetic],
    [bound], [computation] and assertions at the positions [asserted], none
    by default, meets first, found
    from the certificate's structure alone, before the check and any kernel
    work: a refutation that breaks a symmetry ({!Malformed}), a wire
    of a bit-blasting telescope without the replay of bit-blasting lemmas,
    an array extensionality lemma under a [bound] that does not admit [C],
    or the first
    lemma in proof order whose leaf has no replayer, a definitional clause by
    its node in [quotation] extended by the certificate's nodes, and the
    divisor's node for a quotient or remainder. Without [arithmetic] every
    arithmetic leaf is refused. The classification names every leaf kind
    and every operator of a definitional clause, with no default, so an
    export that adds one does not compile until it is classified. It is
    [None] when every leaf has a replayer, so that only the checker or a
    replayer itself can refuse the certificate. Replay chooses each leaf's
    replayer by the same classification, so the two cannot disagree. *)

val leaf_counts : certificate -> (string * int) list
(** The number of lemmas of each leaf kind in a certificate, over every
    branch of a constructor split and the inner refutation of a symmetry
    breaking, named by the leaf's constructor
    ([Congruence], [Farkas], …) in the order the certificate type declares
    them, omitting the kinds that do not occur. *)
