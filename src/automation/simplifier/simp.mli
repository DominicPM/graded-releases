(** Ordered conditional rewriting, and the tactics that use it.

    A {!simpset} carries five things:

    - {e rewrite rules}, each of the form [⊢ ∀xs. c1 ⇒ ... ⇒ cn ⇒ l = r].
      A rule fires when [l] matches a subterm; its conditions are then
      proved by simplifying them in turn, which may fire further
      conditional rules, to the depth of {!set_limit}.  A rule whose two
      sides are instances of each other, such as commutativity, is
      {e permutative}: it fires only when it makes the term smaller in
      {!term_ord}, so a set of permutative rules normalises rather than
      loops.  A closed natural-number argument of a rule's left side is
      brought to the normal form a goal's would have before the rule is
      matched, by the unconditional rules of its head and the procedures
      keyed on that head or on none: a rule stated in successors, such as
      [(n + n) mod Suc (Suc Zero) = Zero], meets [(n + n) mod 2], whose
      numeral the folding of closed arithmetic keeps whole.  So is a
      numeral at a carrier of the left side that holds no variable the rule
      matches, as the [2] of a goal's fact [c ⋅ l / 2 = k], which a goal
      meets as [c ⋅ l / (1 + 1)] where the numeral's equations are in the
      simpset.
    - {e congruence rules}, which say how to descend into the subterms of a
      term and what may be assumed while doing so.  With the standard
      {!conj_cong} and {!imp_cong}, the left conjunct of a conjunction is
      available while its right conjunct is simplified, and the antecedent
      of an implication while its consequent is.
    - {e simplification procedures}, conversions written in ML and tried on
      the terms whose head constant is their key.
    - {e split rules}, which replace a proposition about a term by one case
      for each shape that term may have.  A split is taken on the whole
      proposition, once everything else has been done, and only where some
      rewrite is waiting on the term it splits; {!basic_ss} holds none.
    - a {e solver}, tried on a side-condition before simplification is.

    Nothing here is trusted.  A simplification is a theorem [⊢ t = t']
    derived by the kernel's rules, so it carries the grade its rules
    required: a simpset containing a classical rule, such as
    {!classical_disj_cong}, simplifies more, and its results are at [C].
    The tactics bound the simplification by the goal's grade ({!with_bound}),
    so that under a constructive bound a classical rule is passed over and
    the intuitionistic ones still simplify; the tactics also check the
    result's grade against that bound, as a backstop. *)

open Kernel

(** {1 The term order} *)

(** A total alpha-invariant order comparing sizes at every subtree, then
    lexicographic structure. Both right associativity and ordered permutation
    decrease this order, including when operands are compound terms.
    Size annotation and comparison use explicit worklists. *)
val term_ord : term -> term -> int

(** [term_ord t u < 0]. *)
val term_less : term -> term -> bool

(** {1 Simpsets} *)

(** A set of rewrite rules, congruence rules, procedures and a solver. *)
type simpset

(** No rules, no congruences, no procedures, and a solver that never
    succeeds. *)
val empty_ss : simpset

(** The propositional rewrites of {!Rewrite.basic_rewrites}, beta-reduction, the
    one-point rules for existentials and universals
    ({!Quantifier_conversion.exists_equation_conversion},
    {!Quantifier_conversion.exists_leaf_conversion},
    {!Quantifier_conversion.exists_disjunction_conversion} and
    {!Quantifier_conversion.forall_equation_conversion}), the elimination of a
    vacuous quantifier whose type has an element by {!element}, and the
    congruences {!conj_cong} and {!imp_cong}; all at [I].  Beside them,
    [¬¬p] is rewritten to [p], at [C], where it is assumed and the bound
    admits [C] ({!with_polarity}). *)
val basic_ss : simpset

(** Add the rewrite rules a theorem yields: its conjuncts are split, its
    antecedents become conditions, and a conclusion that is not an
    equation becomes one, with [¬p] giving [p = ⊥] and anything else
    [p = ⊤].  A local fact, resting on hypotheses, is also read through
    the simpset's readings, [∀x ← c. Q x] as [∀x. x ∈ c ⇒ Q x].

    A rule cannot rewrite when its left side is a variable, or occurs in
    its right side, or when it leaves a variable of its right side or
    conditions undetermined, gives its right side or conditions a type
    variable its left side lacks, has a quantified condition that matches
    its left side again, rewrites a closed term to a local variable or a
    constant to a term on one, or would close a cycle with the simpset's
    rules.  Of these, an equation whose left side is a variable, or that
    loops, closes a cycle, or rewrites a closed term or a constant so, may
    be the wrong way round, and is read from right to left if that can
    rewrite.  Otherwise the rule is dropped, and a conjunct whose
    statement is a quantification, implication or equation gives instead
    the rule [statement = ⊤], which closes that statement where the goal
    says it outright.  Each reversal, rule and dropped rule is reported to
    the trace of {!configure}. *)
val addsimps : ?strict:bool -> simpset -> thm list -> simpset
(** With [strict:true], register every rule exactly as it is written,
    neither reversed nor replaced by its statement, and raise
    {!Refusal.Refused} for one that cannot rewrite. Explicit source
    attributes use this mode to report failed registrations. *)

(** [addsimps_opened ss variables theorems] adds the rules of each
    [∀variables. th], read from [th] itself, the statement already
    specialised to [variables], which its context holds: they are the
    rules' pattern variables, as {!addsimps} makes them of the universal
    statement by specialising it, named as it names them when nothing else
    in the statement's context shares their names.  So deleting the
    universal statement removes them.  Specialising costs a pass over the
    statement for each universal, which a statement with many, such as a
    wide datatype's case equation, cannot afford. *)
val addsimps_opened : simpset -> term list -> thm list -> simpset

(** Remove the rules a theorem yields. *)
val delsimps : simpset -> thm list -> simpset

(** Record constants as class operations.  A rewrite added afterwards of
    such an operation at a dictionary, [op d = t], is also used backwards
    in matching, so that a class-generic rule, which reaches the operation
    through its dictionary variable, rewrites a term at an instance. *)
val add_operations : simpset -> constant symbol list -> simpset

(** Record constants, given generically, as superclass coercions.  A
    coherence law added afterwards, [∀d. p d = q d] between two routes of
    them, lets matching take a dictionary reached along one route for the
    same dictionary reached along another. *)
val add_coercions : simpset -> term list -> simpset

(** The class operations and the rewrites of them that matching inverts.
    {!clear_simps} keeps them: they describe the classes, not the rules. *)
val dictionaries : simpset -> Dictionary_matching.dictionaries

(** The simpset matching through these class operations and equations, as a
    goal's coherence premises extend the theory's, or as the front end adds
    its class inference and the instances' own equations
    ({!Dictionary_matching.with_resolver}, {!Dictionary_matching.with_unfoldings});
    its rules are unchanged. *)
val with_dictionaries : simpset -> Dictionary_matching.dictionaries -> simpset

(** Record a declared class's dictionary type, including a class with no
    superclasses. Discarding an implicit dictionary alone does not justify
    bypassing ordinary argument normalization. Preserved by imports and by
    restricted simpsets. *)
val add_dictionary_type : simpset -> simple_type -> simpset

(** A source of elements of types, beyond the propositions, variables and
    functions {!element} finds itself: [elements ~scope ty] is an element of
    [ty] over the variables [scope], such as a class's constant at a
    dictionary among them. *)
val with_elements : simpset -> (scope:(string * simple_type) list -> simple_type -> term option) -> simpset

(** The variables a simplification may leave in its result's context: the
    goal's, which the simplification tactics set. *)
val with_scope : simpset -> term list -> simpset

(** The grade a simplification must stay within: the goal's, which the
    simplification tactics set.  A rewrite rule, congruence rule or split
    rule whose {!Tactics.support} exceeds it is never tried, a rewrite
    rule's instance that exceeds it, through the dictionaries its match
    chose at a type whose instance is stronger, is not used, and the result
    of a procedure or the solver that exceeds it is not used; each one
    passed over where it would have applied is reported to the trace as
    skipped for grade.  Where a tactic then finds nothing to simplify, it
    fails saying that the grade of what it passed over exceeds the goal's,
    rather than that there was nothing to do.  Without a bound, as
    {!empty_ss} has none, nothing is passed over. *)
val with_bound : simpset -> World.t -> simpset

(** Where a proposition stands: [Positive] where it is to be proved,
    [Negative] where it is assumed, and [Mixed] where it is read both ways,
    as an equation's sides and a function's arguments are. *)
type polarity = Positive | Negative | Mixed

(** The simpset for a proposition standing at [polarity], under the bound
    set first: the tactics simplify a goal's conclusion [Positive] and its
    assumptions [Negative].  Below it, a negation's operand and an
    implication's premise stand opposite their term, a conjunct, a
    disjunct, an implication's conclusion and a quantifier's body stand
    with it, any other operand stands [Mixed], a congruence rule's guard is
    assumed and a side-condition is to be proved.  A rewrite that holds
    only classically, as [¬¬p = p] in {!basic_ss} does, is made only where
    a term is assumed: it strengthens an assumption, but would take a
    conclusion the intuitionistic search proves, [¬¬p] by refuting [¬p], to
    one it does not.  Where the bound does not admit [C], or the polarity is
    [Mixed], nothing is tracked, as {!empty_ss} tracks nothing. *)
val with_polarity : simpset -> polarity -> simpset

(** An element of a type, if one is to be had without assuming the type
    inhabited: [⊤] for a proposition, a variable of the scope, one the
    source of elements supplies, or a constant function into a type that
    has one. *)
val element : simpset -> simple_type -> term option

(** Add congruence rules, each replacing any rule for the same head
    symbol.  A premise has the form [∀xs. a1 ⇒ ... ⇒ ak ⇒ l = r xs]: it
    may bind variables and assume guards, as [∀x. x ∈ ys ⇒ f x = g x]
    does, and its subterm [l] is then simplified at fresh variables under
    the simplified guards as local assumptions.  Its right side is a
    variable of its own, applied to distinct bound variables: one not in
    the rule's left side, and not the result of another premise, since
    simplifying one premise instantiates its result throughout the rule.
    A rule breaking this fails with {!Refusal.Refused}. *)
val addcongs : simpset -> thm list -> simpset

(** Add laws [⊢ ∀P v. every P v = (∀x. member x v ⇒ P x)] of containers'
    universal predicates, through which a local fact [every Q c], as the
    hypothesis [∀t ← ts. P t] of an induction over a nested datatype, is
    also read as [∀x. member x c ⇒ Q x]: its rules rewrite [Q x] where
    [x] is a member of [c], as under a congruence rule's premise. A lemma
    is read only as it is stated. A law whose left side is not the
    container's predicate constant applied to the predicate and the value,
    as a function's [∀i. P (v i)] is not, is ignored: such a container's
    hypotheses are stated member by member already. *)
val add_readings : simpset -> thm list -> simpset

(** Remove the congruence rules for the head symbols of the given ones. *)
val delcongs : simpset -> thm list -> simpset

(** [add_proc ss name key conv] adds a procedure, tried on the terms whose
    head constant is [key], or on every term if it has none.  The
    conversion is given the simpset in force, so it may call the
    simplifier back; it should raise {!Not_applicable}, or return [⊢ t = t] unchanged, when it
    does not apply.  An equation about any other term is a bug in the
    procedure, and raises [Invalid_argument].  With [rule], the procedure stands for rewrite rules,
    and {!clear_simps} drops it with them.  With [early], it is tried on a
    term before the term's subterms are simplified as well as after: for a
    procedure that decides a term whose subterms the rules would rewrite out
    of the shape it reads, such as a comparison of numerals that rewriting
    would write in successors. With [cited], which needs [rule], a proof may
    name the procedure as it names a fact, in a simplifier section: it then
    stands for a family of rewrites too large to state one by one, each
    proved in the kernel when a term needs it. With [operand], the name
    of a type constructor, which needs [key], it is tried only where the
    head's first argument has a type of that constructor, as read off the
    head's own type, and before the procedures of [key] without one: a
    procedure deciding equations of one datatype's values is then not
    tried on the equations of any other type, however many such
    procedures are registered. With [offered], which needs [cited], the
    procedure is held only to be cited: it is not tried until a proof cites
    it, whereupon {!cite_proc} brings it into force, for a family of
    rewrites that would change too many terms to apply unasked, such as the
    expansion of a bounded quantifier into its instances. A procedure of
    the name already present is replaced. *)
val add_proc :
  ?rule:bool -> ?early:bool -> ?cited:bool -> ?offered:bool -> ?operand:string -> simpset -> string -> string option ->
  (simpset -> Conversion.conversion) -> simpset

(** Remove a procedure by name. *)
val del_proc : simpset -> string -> simpset

(** Whether a procedure of the name is present, in force or offered. *)
val has_proc : simpset -> string -> bool

(** Whether a procedure of the name is present and may be cited. *)
val citable_proc : simpset -> string -> bool

(** [cite_proc ~from ss name] adds to [ss] the citable procedure [name] of
    [from], as a simplifier section citing it does after [only:] has emptied
    the rules and the procedures that stand for them. The procedure is in
    force in the result, one that [from] only offers too. Fails when [from]
    has no such procedure. *)
val cite_proc : from:simpset -> simpset -> string -> simpset

(** Set the solver tried on a side-condition before the simplifier is.  It
    receives the simpset in force and the condition, and returns a proof of
    it if it finds one.  A proof of anything else is a bug in the solver,
    and raises [Invalid_argument]. *)
val set_solver : simpset -> (simpset -> term -> thm option) -> simpset

(** Set how deeply conditional rewriting may nest; 20 by default. *)
val set_limit : simpset -> int -> simpset

(** Drop the rewrite rules, and the procedures that stand for rules,
    keeping the congruences, the other procedures and the solver. *)
val clear_simps : simpset -> simpset

(** The rules of a simpset, as the theorems they came from. *)
val simp_rules : simpset -> thm list

(** The theorems of the rules whose left side has the constant of the given
    canonical name at its head. *)
val rules_for : simpset -> string -> thm list

(** The conclusions of every rule {!addsimps} could make from a theorem,
    reversed readings and whole statements included: how a profile names
    the fact a rule came from. *)
val made_rules : thm -> term list

(** The congruence rules of a simpset. *)
val congruences : simpset -> thm list

(** {1 Split rules}

    A split rule [⊢ ∀P d. P d ⇔ ⋀i (∀ys. d = pi ⇒ P pi)] replaces a
    proposition about a term by one case for each shape the term may have.
    Since [=] at [prop] is [⇔] it is an equation, so splitting is a rewrite
    like any other and the tactics still leave at most one subgoal.

    A split rule's left side is not a pattern — both its variables are open,
    and every subterm of a proposition would answer it as well as any other —
    so the splitter is not looking for a match.  It looks instead, as
    Isabelle's does, for the scrutinee of a {e case combinator}: a function
    whose rules take that argument apart by the split rule's patterns, each
    only to select one of its other arguments or to give a constant, as
    [case n c (x # xs) = c x xs] and [(False && b) = False] do.  A recursive
    function waiting for a constructor, such as [distinct t], is not one,
    and does not set off a split of [t].  Once split, the case application reduces, so a split
    does not set itself off again.  Beyond that, each scrutinee is split at
    most once in a simplification, and at most {!set_split_limit} splits
    are made altogether.

    A proposition to prove splits into what each case must show; an
    assumption splits, as with Isabelle's [split_asm] rules, into which
    case holds: [P d] becomes [⋁i (∃ys. d = pi ∧ P pi)], derived from the
    split rule at its grade, so that the reasoner takes the cases apart.

    {!basic_ss} holds no split rules, so simplification splits nothing
    unless asked; the classical reasoner is what turns it on. *)

(** The split rule a cases theorem [⊢ ∀d. ⋁i ∃ys. d = pi] yields, at the same
    grade: a classical cases theorem gives a classical split rule. *)
val mk_split : thm -> thm

type split
(** A checked split equation with a variable predicate and scrutinee, and case
    branches applying that predicate to the corresponding constructor pattern. *)

val split_of_thm : thm -> split
(** Validate the full split-rule shape, raising {!Refusal.Refused} with the reason if
    the theorem cannot be used as a split. *)

val split_type : split -> simple_type
(** The type of the checked rule's scrutinee. *)

val apply_split : split -> term -> Conversion.conversion
(** Apply an already validated rule, checking its instance against the goal. *)

(** Add split rules.  A theorem that is not of the right shape is ignored,
    and each one ignored is reported to the trace of {!configure}. *)
val addsplits : simpset -> thm list -> simpset

(** Remove split rules. *)
val delsplits : simpset -> thm list -> simpset

(** Drop the split rules, keeping everything else. *)
val clear_splits : simpset -> simpset

val same_without_rewrites : simpset -> simpset -> bool
(** Whether two simpsets simplify alike once {!clear_simps} and
    {!clear_splits} have cleared them, whatever request they run under:
    the same congruences, procedures, solver, dictionaries, scope, bound,
    depth and limit. *)

(** The split rules of a simpset, as the theorems they came from. *)
val splits : simpset -> thm list

(** The variables a split may take apart, each with the type constructors
    met on the way to it from the inputs a combined reasoner froze. *)
type split_scope

(** The inputs, frozen before the first split. *)
val split_scope : Kernel.term list -> split_scope

(** [widen_split_scope ss scope ~fresh facts] adds to a scope the fields
    its variables were split into, and theirs in turn, as the goal and
    assumptions [facts] show them: a hypothesis [v = C x y], with [C] a
    pattern of a split rule of [v]'s type, or, for a variable no longer
    present, substituted away in this round, the one instance of such a
    pattern on distinct variables among [fresh], those the round
    introduced.  So a record holding a list may be split, and then the
    list it holds.  A field is added only when its type constructor is
    none of those met from the input it comes from: the tail of a list, a
    list itself, is never added, and since the constructors are finitely
    many, the scope grows only so far.  A hypothesis [t = C x y] for a
    term [t] that is no variable records the fields [x] of [t]'s own type
    as unfolded ({!restrict_splits}).  A variable no longer present
    leaves the scope. *)
val widen_split_scope : simpset -> split_scope -> fresh:Kernel.term list -> Kernel.term list -> split_scope

(** Limit case splits to a scope. A scrutinee that is a variable must be
    one of the scope's. A combined reasoner fixes the scope before its
    first split, so newly introduced recursive fields cannot trigger an
    unbounded sequence of further case analyses. A scrutinee built from a
    field, such as [look k] for the [k] of a previous split's [Just k], is
    split whatever its variables, since splitting it takes no field apart,
    unless it has the type of one of them, and that variable is a field a
    split of such a built term found at that term's own type, such as the
    [m] of [n div 2 = Suc m]: a case on [m div 2] would unfold the same
    recursive step again. A variable
    whose split binds only fields of types properly within its own, such
    as the Boolean [b] of a [Just b] or the pair [p] of an [(a, p)], is
    split anywhere: the types such splits meet shrink, so the splits
    end. *)
val restrict_splits : simpset -> split_scope -> simpset

(** Set how many splits one simplification may make; 20 by default.  A
    negative limit raises [Invalid_argument]. *)
val set_split_limit : simpset -> int -> simpset

(** [split_conversion rule s] splits a proposition on the scrutinee [s], which
    the caller has chosen: it abstracts every occurrence of [s] and instantiates
    the rule.  It fails if [s] does not occur. *)
val split_conversion : thm -> term -> Conversion.conversion

(** {1 Congruence rules} *)

(** [⊢ ∀p p' q q'. (p = p') ⇒ (p' ⇒ (q = q')) ⇒ ((p ∧ q) = (p' ∧ q'))]. *)
val conj_cong : thm

(** [⊢ ∀p p' q q'. (p = p') ⇒ (p' ⇒ (q = q')) ⇒ ((p ⇒ q) = (p' ⇒ q'))]. *)
val imp_cong : thm

(** [⊢ ∀p p' q q'. (p = p') ⇒ (¬p' ⇒ (q = q')) ⇒ ((p ∨ q) = (p' ∨ q'))],
    which needs the excluded middle: a simpset with this rule simplifies a
    disjunct under the negation of the other, and its results are at [C]. *)
val classical_disj_cong : thm

(** {1 Simplifying} *)

(** [simp_conversion ss t] is [⊢ t = t'] with [t'] the normal form of [t]: its
    subterms are simplified, by a congruence rule where one governs the
    head symbol and structurally otherwise, then the result is rewritten at
    the top, and whatever that produces is simplified again.  It returns
    [⊢ t = t] when nothing applies. Kernel work during the conversion polls
    its Search_control for cancellation. *)
val simp_conversion : simpset -> Conversion.conversion

(** Simplify the conclusion of a theorem. *)
val simp_rule : simpset -> thm -> thm

(** Simplify the conclusion of a theorem with the supplied simpset and the given
    extra rewrites. *)
val simplify : simpset -> thm list -> thm -> thm

(** {1 Tactics}

    The four tactics differ in what they do with the assumptions, as
    Isabelle's do: the [asm_] forms use them as rewrite rules on the
    conclusion, and the [full_] forms simplify the assumptions themselves,
    each with all the others.  An assumption that becomes [⊤] is dropped,
    and one that becomes [⊥] closes the goal.  Each fails if it changes
    nothing, and solves the goal if the conclusion becomes [⊤]. *)

(** Simplify the conclusion with the supplied simpset and the given rewrites. *)
val simp_tactic : simpset -> thm list -> Tactics.tactic

(** {!simp_tactic}, also using the assumptions as rewrite rules. *)
val assumptions_simp_tactic : simpset -> thm list -> Tactics.tactic

(** {!simp_tactic}, also simplifying each assumption by the rules alone. *)
val full_simp_tactic : simpset -> thm list -> Tactics.tactic

(** Simplify the assumptions, each with the others, and then the
    conclusion with all of them: the whole simplifier, and what {!simp}
    abbreviates. *)
val assumptions_full_simp_tactic : simpset -> thm list -> Tactics.tactic

(** {!assumptions_full_simp_tactic}: the tactic to reach for. *)
val simp : simpset -> thm list -> Tactics.tactic

(** {!simp_tactic} with an explicit simpset. *)
val simp_tac_ss : simpset -> Tactics.tactic

(** {!assumptions_simp_tactic} with an explicit simpset. *)
val asm_simp_tac_ss : simpset -> Tactics.tactic

(** {!full_simp_tactic} with an explicit simpset. *)
val full_simp_tac_ss : simpset -> Tactics.tactic

(** {!assumptions_full_simp_tactic} with an explicit simpset. *)
val asm_full_simp_tac_ss : simpset -> Tactics.tactic

val configure : simpset -> Search_control.config -> simpset
(** Set work, cancellation and trace delivery for future conversions. The
    default budget is 10000 normalisation visits, including unconditional
    rewrites and recursive procedure calls using the supplied simpset. Each
    top-level conversion gets a fresh counter. Active invocations cannot be
    reconfigured. Exhaustion raises {!Search_control.Resource_limit}, whose
    message names the cap and the steps the request has taken of its own
    allowance;
    cancellation raises {!Search_control.Cancelled}. Neither is rewrite failure.
    Unlike a search engine's node limit, this cap is a guard against a simpset
    that loops, a defect to be reported rather than a goal to give up on, so
    it stays an error through every tactic alternative and every tactic built
    on the simplifier. *)

val with_work_limit : simpset -> int -> simpset
(** Set the work limit of each future top-level conversion, as {!configure}
    does, keeping the simpset's control: a simpset that already shares an
    enclosing request's budget ({!with_control}) keeps sharing it, so the
    request's own limit and cancellation still bound every conversion.
    @raise Invalid_argument for a limit below one, or inside a running
    conversion. *)

val with_control : simpset -> Search_control.t -> simpset
(** Share an enclosing request's budget and callbacks, including recursive
    conversions. The configured per-conversion limit remains in force: every
    normalisation visit consumes both budgets, and recursive conversions share
    both. Independent top-level conversions receive fresh local counters but
    continue consuming the request counter. This invocation-local simpset cannot
    be imported. Arbitrary native callbacks must cooperate by returning or invoking the simplifier. *)

(** A simplification procedure uses this exception when its input is outside
    its domain. Other exceptions report an error and propagate to the caller. *)
exception Not_applicable

val merge : simpset list -> simpset
(** Canonically join imported rewrites and split rules, in one pass and
    independently of ancestor order. Conflicting named procedures,
    congruences or solver policies are refused with {!Context_merge.Conflict}. Resource limits take the
    stricter value. Active per-invocation state cannot be imported. *)

val rejoin : before:simpset -> joined:simpset -> simpset -> simpset -> simpset
(** [rejoin ~before ~joined simpset other], where [joined] is
    [merge [before; other]], is [merge [simpset; other]], made from [joined]
    by joining again only what [simpset] changed of [before]: the rules of
    the heads at which the two differ, and each other field the two do not
    share physically. A theory's successive simpsets each joined with one
    other, as support joins them with the hidden theories', cost
    what each adds rather than the whole join. *)

val disagreement : simpset -> simpset -> string option
(** The first part at which two simpsets differ, or [None]: their rules,
    congruences, split rules, procedures, readings, avoided variables and
    dictionaries compared physically and in order, their dictionary types
    in order, and their limits. A validation compares a join made in two
    ways with it. *)

val forget_indexes : simpset -> unit
(** Drop the discrimination nets the simpset's rewrites have been indexed
    by so far, as built on first use; a later use builds them again.
    Snapshots and importers that share a head's rules share its net, so this
    changes no rewrite, only what is retained. *)

val difference : simpset -> simpset -> simpset
(** The rewrites, split rules, congruences, procedures and dictionary
    registrations of the first simpset absent from the second, which it
    extends; every other setting is the first's. *)

val same_registrations : simpset -> simpset -> bool
(** Whether two simpsets hold the same rules, splits, congruences,
    procedures, readings and dictionary equations, in the same order, the
    theorems compared structurally ({!Syntax.compare_thm}) and procedures by
    name: what {!difference} keeps. *)

val same_whole : simpset -> simpset -> bool
(** Whether two simpsets know the same class dictionary types and class
    operations, by name: what {!difference} keeps whole. *)
