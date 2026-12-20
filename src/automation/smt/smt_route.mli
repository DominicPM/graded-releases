(** The route of the [smt] method through the SMT engine extracted from
    [Logic.SMT.Engine]: a goal becomes a problem of the engine, the engine
    proposes a refutation, and the kernel replays it.

    The goal is read by its shape, with the kernel's rules: falsity is
    refuted as it stands, a negation [¬A] by asserting [A], an implication
    [A ⇒ B] by proving [B] with [A] asserted, and any other proposition
    [G] by asserting its denial [¬G]. A conjunction [W] with a conjunct
    that would be denied is denied whole, so that one refutation, searched,
    checked and replayed once, concludes it, chaining to its conjuncts
    together; failing that each conjunct is concluded from that refutation,
    its denial giving [¬W], by the decisions and the chaining below or by
    the cases of a guard, and only a conjunct that none of these concludes,
    or that is a negation, an implication or falsity, is proved alone, as
    every conjunct is when the engine gives no refutation of [¬W].
    The other assertions are the propositions of the focused premises and
    of the chained facts, each once, so that the engine never meets a
    repeated assertion; ambient facts are never used. With arithmetic, each
    assertion is first restated with its dictionaries as the elaborator
    writes an instance's ({!Rewrite.ground_dictionaries_conversion}), so that
    a class's law cited at a carrier, whose operations reach the carrier's
    through superclass coercions, meets the goal's atoms; and the
    instances of the laws that specify an operation by the cases of the
    order at its applications among the assertions, such as [(0 ≤ t ⇒ |t| =
    t) ∧ (t ≤ 0 ⇒ |t| = -t)] at [|t|], are asserted too
    ({!Linear_arithmetic.specification_instances}). Quotation reads a
    reversal of words as an uninterpreted term, so with a strings interface
    whose reversal laws the goal's bound admits, their instances at each
    reversal among the ground assertions, such as [reverse (reverse t) = t]
    and [reverse (a ++ b) = reverse b ++ reverse a], are asserted as well
    ({!Reflective_strings.reversal_instances}).

    A universal premise [∀x̄. φ] is a quantified fact of the problem, which
    the engine instantiates by E-matching, its matrix quoted over its bound
    variables ({!Smt_terms.quote_fact}) before the ground assertions. A type
    variable that its hypotheses, context and free variables do not use is
    instantiated at the types at which the ground assertions use the
    premise's constants, each consistent instance a fact of its own, at
    most eight. A fact that defines a head, such as a cited
    [∀a b. (a && b) = bool.case b False a], is also asserted at each of
    the first eight uninterpreted ground applications of the head, so that
    quotation defines the terms of those instances, which an instance that
    the engine makes would leave undefined. With arithmetic, a law of a
    class, a premise binding a
    variable of a class's dictionary type, is had at each instance with
    those variables the dictionaries that class inference finds at its
    types among the goal's variables, as the elaborator would write them
    ({!Algebra_laws.at_dictionaries}), and an instance at which one does
    not resolve is not had; an instance binding nothing else is a ground
    assertion. A universal premise is left out when a bound variable is
    applied, or occurs under an abstraction or a quantifier of the matrix,
    when its classes have no instance at the types it is instantiated at,
    or when no ground term fixes one of its type variables; the reasons are
    named when the search proposes no refutation. Before quotation, each
    premise and each assumed antecedent moves its quantifiers outwards
    where intuitionistic logic allows it: [(∃x. P) ⇒ Q] becomes
    [∀x. P ⇒ Q], [¬∃x. P] becomes [∀x. ¬P], [A ⇒ ∀y. B] becomes
    [∀y. A ⇒ B], also under a universal prefix, and a conjunction with a
    quantified conjunct is split. An existential premise is opened at fresh
    witnesses by ∃-elimination, which keeps the grade, the witnesses joining
    the goal's context. A ground premise so rewritten, an existential one
    among them, is asserted as it stands as well, so that an atom of the
    goal that it states still meets it. Where the bound admits C and the goal is not proved
    without it, a denied universal [¬∀x. P] is read as [∃x. ¬P], by
    reductio, and opened in turn. A universal left inside a ground
    assertion, as under a disjunction, is a fact that is not asserted
    ({!Smt_terms.quote}): the engine instantiates it where its atom holds
    and chooses Skolem witnesses where it fails, which replay discharges by
    the stability of its matrix ({!Certificate_replay.refutation}). An
    existential left so stays uninterpreted. The engine reads a natural carrier as the integers, so
    each quoted term of one that is not a numeral, nor under a fact's
    binder, is also asserted nonnegative, by the carrier's law
    ({!Linear_arithmetic.nonnegative}), except a sum and a product with a
    numeral factor, whose nonnegativity the engine's linear arithmetic
    derives from that of their parts; and each truncated difference
    [x - y] of one, which quotation reads as an uninterpreted term, by its
    two cases [(x ≤ y ∧ x - y = 0) ∨ (y < x ∧ (x - y) + y = x)]
    ({!Linear_arithmetic.truncated_differences}). Quotation reads a
    quotient [n / d] or an inverse [d⁻¹] of a field as an uninterpreted
    term too, so each quoted one is asserted with what the field's laws say
    of it, [¬(d = 0) ⇒ d ⋅ (n / d) = n] and [d = 0 ⇒ n / d = 0]
    ({!Linear_arithmetic.quotient_laws}).

    The assertions are quoted into the engine's term table ({!Smt_terms}),
    and the search proposes a refutation of them, which carries no proof
    authority. A refutation with a lemma that has no replayer is refused by
    its leaf kind ({!Certificate_replay.unsupported}), as a defect when the
    certificate is malformed and as a gap in coverage or in the goal's
    context otherwise; otherwise
    {!Certificate_replay.prepare} checks it with the extracted checker, in
    the trace span ["smt engine check"], and {!Certificate_replay.refutation}
    replays it into a kernel proof of falsity from the assertions, in the
    trace span ["smt engine replay"]. An instance of a fact is replayed by
    ∀-elimination of the fact's theorem, so a cited fact makes the theorem
    exactly as strong as the fact itself.

    From the denial of [G], the goal follows without reductio when the
    arithmetic laws decide [G] by cases ({!Linear_arithmetic.decide_atom}),
    as they decide a comparison or an equation of an ordered carrier, or
    when [G] is an equation of words of a strings interface, or failing one
    of a bit-vector theory interface, that binds a decision of their
    equations, [equal_decided], stating [s = t ∨ ¬(s = t)] for its words
    [s] and [t]: the decision is specialised where its conclusion matches
    [G ∨ ¬G], and at a binder that this leaves open, such as the dimension
    dictionary of machine words, to the instance that the goal's
    [computation] resolves; or, failing such an interface, when [G] is an
    equation of an enumeration, a registered datatype whose constructors
    take no argument, by its cases [x = c₁ ∨ … ∨ x = cₙ] at each side that
    is not a constructor, the sides equal at the same constructor and apart
    by distinctness at two, for an enumeration of at most sixteen
    constructors, since two sides take a case for each pair of them, and a
    larger one is declined with a reason naming that cap, which the refusal
    of the goal repeats; or when [G] is a membership of a word of a strings
    interface that binds a decision of its memberships, [member_decided],
    stating [w ∈ L ∨ ¬(w ∈ L)] for its words [w] and the languages [L] of
    its expressions, specialised in the same way; or when these decide each
    atom of [G] under its negations, conjunctions, disjunctions and
    implications, whose cases follow from those of their parts; and
    otherwise when chaining forward from the other premises over the
    refutation's lemmas proves [G] ({!Certificate_replay.chain}), as it
    does where congruence, instances of facts, clauses with at most one
    open literal and case splits on known disjunctions and on atoms that
    these decisions decide, or on the wires of a bit-blasting telescope by
    the cases of their Booleans ({!Word_replay.decide_wire}), refute [¬G],
    in the trace span
    ["smt engine chaining"]. The
    one search serves both. Only when neither proves [G] does it follow by
    reductio, where the goal's grade admits [C].

    Below a grade admitting [C], [G] is then split on a guard: the first
    atom [D], in proof order, of a lemma of the refutation whose clause has
    the atom of [G], that is not [G], nor a premise or the body of a
    negated one, whose free variables are the goal's, and that these
    decisions decide. A read over a write [¬(i = j) ∨ a(i := v) j = v], for
    one, is guarded by its index equation [i = j]. Under [¬D], a refutation
    of the premises with [¬D], without [¬G], gives falsity; under [D], [G]
    follows from a refutation of the premises with [D] and [¬G] as above,
    chaining from [D], with no further split. The cases are joined by
    ∨-elimination on the decision [D ∨ ¬D], with no reductio, in the trace
    span ["smt engine split"]. These two searches draw on what is left of
    the request's allowance ([remaining]), so that [smt (work n)] bounds
    their work together with the work before them. When the split does not
    close, or there is no guard, the goal is refused, naming the lemma at
    which chaining stopped and why the split did not close.

    A premise, or a conjunct of a premise, that states [∀x̄. a x̄ = b x̄],
    with its bound variables the last arguments of both sides, in order,
    and free in neither [a] nor [b], also gives [a = b], by abstraction and
    eta over each variable fixed fresh, and that equation is asserted with
    the premises: functions equal at every argument are equal, at the
    premise's grade and whatever their argument type. Two arrays [a] and
    [b] that an extensionality lemma of the refutation equates are first
    proved equal pointwise: the route proves [a x = b x] at a fresh index
    [x] under the theorems that refutation asserts, which are the goal's
    premises with the antecedents and cases its derivation has assumed,
    but no denial of an equation of functions; [a = b] follows by
    abstraction and eta, with no witness chosen. That proof takes the same
    step only for arrays of a smaller type, such as the entries of an
    array of arrays, so it ends, and the steps of one goal make at most a
    fixed number of such proofs. The equations so proved are asserted with
    the premises and the search runs again. Only an extensionality lemma
    that remains is replayed at [C], choosing its witness. When reductio or
    a lemma replayed at [C] makes the theorem stronger than its premises,
    the outcome says so, so that a caller can prefer a route that proves
    the goal without it. The theorem is certified against the original
    goal, as every method's is. *)

type unrefuted =
  | Satisfied
      (** The engine found a model of the assertions as quotation reads
          them. Where quotation leaves a term that an arithmetic operation
          heads uninterpreted, as a fraction whose denominator's inverse its
          carrier cannot cancel, or reads a carrier's comparisons as atoms,
          that is a model of an abstraction only, which the route reports as
          its own incompleteness, naming the terms, rather than as a
          countermodel. *)
  | Undecided of string
      (** The search stopped without deciding, for the reason given, such
          as an allowance it spent. *)
(** Why a search proposes no refutation. *)

type explored =
  (Graded_solvers.Smt_engine.Logic.SMT.Core.Model.model,
   Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node)
    Graded_solvers.Smt_engine.Logic.SMT.Certificate.Basic.outcome
(** What the engine's search answers, unread: a proposed refutation, a
    model, or why it decided neither. *)

type search = {
  propose :
    Graded_solvers.Smt_engine.Logic.SMT.Certificate.Check.problem ->
    (Certificate_replay.certificate, unrefuted) result;
      (** A search under its own allowance. *)
  remaining :
    Graded_solvers.Smt_engine.Logic.SMT.Certificate.Check.problem ->
    (Certificate_replay.certificate, unrefuted) result;
      (** A search under what is left of the request's allowance once every
          search of the request so far has drawn on it, refused at once
          when nothing is left. *)
  explore :
    Graded_solvers.Smt_engine.Logic.SMT.Certificate.Check.problem -> (explored, string) result;
      (** A search for whatever the engine answers, such as a model to read
          witnesses from, under what is left of the request's allowance as
          for [remaining]; an [Error] says that allowance is spent. *)
  refusals : unit -> int;
      (** The lemmas that the engine's theories have withheld, in the
          searches so far that finished, because the certificate checker's
          test refused them ([Logic.SMT.Core.Workspace.submit_checked]). A
          theory withholds a lemma only when it would send one that the
          checker rejects, so a nonzero count is a defect of that theory's
          solver; the search goes on without the lemma. *)
}
(** The engine's search: a refutation of the problem's assertions, or the
    reason it proposes none, such as a model it found or an allowance it
    spent. *)

val default_work : int
(** The extracted steps that the engine's search may take when [smt] names
    no allowance: one million. *)

val engine : control:Search_control.t -> ?work:int -> unit -> search
(** The engine's search ([Logic.SMT.Engine.search_problem_with_refusals],
    whose answer is [Logic.SMT.Engine.search_problem]'s) under an
    allowance of extracted steps, drawn on a local count rather than on the
    proof search of [control], with its loop limited to as many steps and
    its other limits at the engine's defaults. It never breaks a symmetry
    of the assertions: [search_problem] has no symmetry breaking, which only
    the solver of SMT-LIB scripts adds
    ([Logic.SMT.SMTLIB.Solve.solve_broken]), so the route has no symmetric
    certificate to replay. A search that proposes one is a defect of the
    engine ({!Certificate_replay.Malformed}), which the route reports as
    such, not a gap in its coverage. [propose] has [work] steps,
    {!default_work} by default. [remaining] and [explore] have [work] less
    the steps that every search of this [engine] has spent, so that the
    searches made through it share one allowance. A search that spends its allowance
    proposes nothing, and its reason says so. Each runs in the trace span
    ["smt engine search"]. The lemmas that a finished search's theories
    withheld add to [refusals], and a nonzero count of one search is the
    trace event ["smt engine refusals"]. *)

val machine_words :
  control:Search_control.t -> goal:Tactics.goal -> ?computation:Computation.environment ->
  ?interfaces:Reflection_registry.t -> Kernel.term list -> Machine_words.t list
(** The machine words of the types of the terms' subterms that a bit-vector
    theory interface of [interfaces] matches ([bitvector_theory]), at the
    dictionary and width of the goal's [computation], as {!prove} quotes
    them; none without the computation. Refused with {!Refusal.Refused} for
    a matching interface without the roles that {!Machine_words.create}
    needs. *)

type outcome =
  | Proved of Kernel.thm
      (** The goal, certified, at no stronger grade than its premises and
          facts. *)
  | Classical of Kernel.thm
      (** The goal, certified, at a grade above its premises and facts,
          which the goal's grade admits: a denied proposition that neither
          a law nor chaining proves is concluded by reductio, or a lemma of the refutation,
          such as array extensionality, is replayed at [C]. *)
  | Refused of string
      (** A gap in the route's coverage: a term at a carrier of a
          registered machine-word interface, which quotation does not read
          yet, the search's reason for proposing no refutation, with the
          universal premises left out, the first leaf of the refutation
          without a replayer, a refutation beyond the allowances of its
          replay, such as a number too large for the arithmetic replayer, an
          arithmetic lemma whose carrier lacks a law visible to the goal that
          reading its atoms needs, or a denied proposition that neither a law,
          chaining nor a split on a guard proves below a grade admitting [C],
          with the lemma at which chaining stopped. *)
  | Defect of string
      (** A malformed refutation ({!Certificate_replay.Malformed}), a
          refutation whose leaves all have replayers that the extracted
          checker refuses, a replayer that fails on its leaf, a failure of
          quotation or of the route's own kernel steps, or a theorem that
          does not certify against the goal. Each is a defect of the engine
          or of the route, never of the goal. *)
(** What the route gives a goal. *)

val prove :
  control:Search_control.t -> signature:Kernel.signature -> ?arithmetic:Algebra_laws.environment ->
  ?computation:Computation.environment -> ?interfaces:Reflection_registry.t ->
  ?datatypes:Datatype_registry.state -> ?vocabulary:Derivation_registry.registration -> search:search ->
  Kernel.thm list -> Tactics.goal -> outcome
(** [prove ~control ~signature ?arithmetic ?computation ?interfaces
    ?datatypes ?vocabulary ~search facts goal] proves [goal] from its focused premises and the chained
    [facts] by replaying the refutation that [search] proposes for each
    engine problem of the goal's shape, the universal ones as quantified
    facts. [arithmetic] reads the ordered carriers of the quoted terms,
    replays the arithmetic leaves, decides comparisons and tells the
    dictionary types of classes; without it no type is arithmetic. A type of the
    assertions' terms that an arrays interface of [interfaces] matches is
    quoted as arrays through that interface, whose source laws replay the
    array lemmas, where every dictionary that its update role leaves to a
    store resolves in the goal's scope, such as the decidable equality of its
    index type; another function type stays uninterpreted. The registered
    [datatypes] are quoted as datatype sorts, whose laws replay the datatype
    lemmas. Without the interface or the datatypes, neither is read. The
    words of a type that a strings interface of [interfaces] matches are
    quoted through it, and the unfoldings of their memberships
    replay by its membership laws and the goal's [computation]
    ({!String_replay}). The machine words of a type that a bit-vector theory
    interface matches ([bitvector_theory]) are quoted as bit-vectors through
    it ({!Machine_words}), at the dictionary and width of the goal's
    [computation]; the bit-blasting lemmas and word rewrites replay at those
    words ({!Word_replay}), and its [equal_decided] decides their
    equations. Machine words that only the word route of [sat] reads
    ([bitvector]) are refused. A condition [p] that a ground assertion
    decides by the [drop] of an SMT-LIB [vocabulary]
    ({!Smtlib_registration}), as in [if drop p then x else y], is related
    to [p] by the vocabulary's law of [drop], [lift (drop p) ⇔ p], asserted
    at [p] where the goal's bound admits the law's grade, [C] for the
    library's. A Boolean test such as [x <? y] or [x ≤? y], as in
    [if x <? y then x else y], is related to the comparisons by the
    instances at it of the laws that decide it
    ({!Evaluation.boolean_test_laws}), and an operation that a registered
    law specifies by the two cases of the order, such as [min], by that
    law's instance at it, at an ordered carrier
    ({!Linear_arithmetic.specification_instances}) and at machine words,
    whose order is linear. The first refusal or defect met ends the
    route. The outcome is reported to the trace of [control] from the engine
    ["smt engine"]. Cancellation, and the exhaustion of the request's steps
    or of the process's memory, propagate unchanged. *)
