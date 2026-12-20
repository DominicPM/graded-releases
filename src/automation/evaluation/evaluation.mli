(** Proof-producing evaluation of closed arithmetic on numerals.

    A closed expression over ℕ, over a commutative ring, or over a linearly
    ordered field is evaluated to its value, and a comparison of two such
    expressions to [⊤] or [⊥].  The expressions understood are built from
    numerals, [0], [1], [+], [⋅], [^] with a natural exponent, natural
    scaling [n • x], and:

    - at ℕ, [Suc], [Zero], truncated [-], [div] and [mod];
    - in a commutative ring, negation and subtraction;
    - in a linearly ordered field, the inverse [x⁻¹], so that [x ⋅ y⁻¹] is
      division;
    - a numeral-preserving map between carriers, such as [of_nat] from ℕ
      and [of_int] from ℤ into a ring: a constant applied to any arguments
      before the last, such as the dictionaries of a cast into every ring,
      whose laws say [f 0 = 0] and [f (numeral k) = numeral k], and
      [f (-x) = -(f x)] if its domain has negation.  The laws are found by
      their statements, whatever they are named, among the simplifier's
      rules about the constant and the laws registered [[algebra]];
    - a function defined by recursion on [Zero] and [Suc], such as the
      factorial, at closed natural arguments: its [simps] equations are
      applied after a numeral argument is written as the successor of its
      predecessor, one step at a time, so the values stay binary;
    - a function with an explicitly registered [[algebra]] computation
      equation, including a definition opted in by [declare f.def [algebra]].
      Its visible equations must fit the goal's grade. Beta reduction of
      local bindings is certified too. Unregistered definitions stay opaque;
      cyclic equations are refused, and expansion consumes the usual budget.
      Supplied rigid constructor arguments must match the checked equation.
      An equation may hold under premises, as [0 ≤ x ⇒ |x| = x] does, and
      a law may state several in one conjunction, as the specification of
      [abs] does: each applies where its premises at the call, closed then,
      evaluate to [⊤].

    A call's arguments are evaluated before its equation is chosen only
    where some equation of its head has a pattern that is not a variable,
    as a match evaluates its scrutinee: the test of a conditional
    [if b then x else y], which is [bool.case x y b], the subject of any
    other eliminator, a [fun]'s matched parameters, or the word that a law
    such as [unsigned (numeral k) = numeral k] reads.  Such an argument at
    a carrier is evaluated to its value, and any other, such as a Boolean
    test or a datatype's value, as far as evaluation takes it.  A natural
    value meets a pattern [Zero] or [Suc n] as the numeral [0] or the
    successor of its predecessor, whether the pattern is the argument's own
    or lies within it, as the [Zero] of [f (a, Zero) = …] meets the value
    [(2, 0)] of a pair.  The other
    arguments are substituted as written, so that the branch of a
    conditional not taken is never evaluated and a recursion through a
    conditional ends, at ℕ and at every other carrier alike.  An equation
    of fewer arguments than the call, such as [f = λx. …], rewrites the
    call's leading arguments and is applied to the rest.  A call that no
    equation fits although every argument they inspect is a value, as
    [magnitude 7] beside a registered [magnitude 0 = 0], lies outside its
    equations: within a law's right side the simplifier may still compute
    it, as it computes a natural atom of a head with no equations.

    A class operation at a concrete instance, such as the [exponent_width]
    of a float format at the instance for [set 16], computes by the
    instance's unfoldings: [m d = m_d] for each operation [m] and the
    instance's own function [m_d], which are the instance's meaning as the
    [case] equations are a datatype's.  Other definitions stay opaque.  A
    constant's own equations, such as its [case] equations or an
    instance's unfoldings, are found throughout the ancestry, whether or
    not an import makes their theory visible.

    In a goal, a closed term of a type that is no carrier, such as a float,
    a structure over a word, or the outcome of a rounding, a datatype of a
    float and flags, is evaluated as data: by the equations of the
    constants it calls, its inspected arguments first, so that a case
    analysis, a structure's selector and a conditional reduce once their
    subject is a constructor; a call of a constant with no equations, such
    as a constructor, has the values of its arguments.  The values of a
    function or predicate type are left as they are.  An equation between
    two data values, each a constructor of a datatype or a codata view, is
    decided by the constructors' laws in the simplifier, read at variables so that no argument is rewritten: [⊥]
    for different constructors, and the equations of the arguments, each
    decided in turn, for the same one.  So [halve 7 = Rounded 3 True]
    holds and [(5 <? 3) = True] evaluates to false, rather than remaining
    as [False = True].  A call of an opaque definition is not a
    constructor: an equation between two such calls is left as it is.

    A closed proposition that is a call, such as a [let] heading a goal,
    which is [let_in a (λx. p)], or a predicate whose definition is
    registered, is unfolded by the first of its head's equations that fits,
    and the result is evaluated in turn.

    Comparisons [=], [≤] and [<] are decided at ℕ and in linearly ordered
    domains, where positive natural numerals denote positive elements.

    The bit operations [AND], [OR], [XOR], [NOT], [<<] and [>>] are
    evaluated on numerals too, by laws found among those registered
    [[algebra]] by their statements.  At ℕ a conjunction or exclusive
    disjunction is split into the operation on the lowest digits and on the
    halves, [(m AND n) = (m mod 2 AND n mod 2) + 2 ⋅ (m div 2 AND n div 2)],
    and recurses on the digits until an argument is zero or the two are equal,
    where [0 AND n = 0], [m AND m = m], [0 XOR n = n], [m XOR m = 0] and their
    mirror images apply; a disjunction is [(m XOR n) XOR (m AND n)]; a shift
    multiplies or divides by a power of two.  At any other carrier, such as
    the words of a width, an operation is decided at ℕ through a map [f] from
    the carrier to ℕ that the laws give: [f] of the operation is a term in [f]
    of its arguments, such as [unsigned (x AND y) = unsigned x AND unsigned y],
    [f 0] and [f (numeral k)] are known, and [f] is injective.  The image is
    evaluated at ℕ and the numeral of the value has the same image, so the two
    words are equal.

    A carrier with a registered law [m • 1 = 0], for an [m] that evaluates to
    a numeral of at least two, as [2 ^ dimension_of univ] does for a word (the
    library's own constants in the right side of a law are evaluated by the
    simplifier), is of finite characteristic: every value is brought below
    [m], a negative one to its complement, by the vanishing of the numeral
    of [m], which is [m • 1].  An equation between two values is then decided
    by their images, which differ where the values do.

    A Boolean test that a comparison decides, such as [x == y] of the class
    [eq] or [x ≤? y] of a decidable order, is decided at closed values of a
    carrier too.  Its laws are found by their statements among the
    simplifier's rules about its head constant: [r x x = c], such as
    [equal_refl], for two values that are the same numeral, and the laws
    [P ⇒ r x y = c] whose premise [P] is a comparison [=], [<] or [≤] of
    [x] and [y] or its negation, such as [equal_other], [compare_le] and
    [compare_not_le].  A law reflecting the test into a proposition,
    [(r x y = c) ⇔ P], such as [compare_less_true] and [compare_less_false]
    for [x <? y], is read as the decisive law [P ⇒ r x y = c], so that a
    test stated by such laws, one for each verdict, is decided in either
    direction.  The premise at the two values is decided as above,
    so that [((2 : word 2) == 0) = False] and
    [((2048 : ℕ) ≤? 2049) = True] cost what their comparisons cost.  The
    latest verdicts on two values, of a comparison or a test, are kept in a
    1024-entry cache of this numeral environment and reused, so that a list
    walk comparing the same few values over and over proves each comparison
    once.

    The host computes candidate values, comparisons, quotients and common
    divisors to guide evaluation; none of those answers is trusted as a proof.
    Each result is certified through kernel inferences. Values are binary
    numerals, and their sums and products are certified by
    rewriting with the digit equations of the prelude's [Prelude.Num],
    carried to the carrier by the laws the library registers [[algebra]],
    so that no numeral is ever unfolded into successors.  A sum of long
    numerals is taken four digits at a time: the sum of two blocks of four
    digits, with or without a carry, is derived once per evaluation from
    those equations, over variables for the higher digits and with the sum
    of the higher digits as its hypothesis, and each block of a sum is one
    instance of it, its hypothesis discharged by the sum of the higher
    blocks.  For
    {!evaluate_conversion} and the evaluator of {!Computation}, the
    evaluation methods' own, those laws and the instances they are read at
    are taken from the whole loaded ancestry, imported or not
    ({!Algebra_laws.with_ancestry}): they belong to the numerals, and a
    client does not import a theory only so that its arithmetic evaluates.
    The simplifier's procedures and the deciders of other methods use the
    visible laws, as those methods do.  Which carriers are
    commutative rings, ordered or fields is read off the same laws, not off
    named classes.  A comparison is certified by the separating difference
    [x + d = y] with [d] positive, a truncated difference, quotient or
    remainder likewise by the sum or product that characterises it, and a
    fraction is kept in lowest terms by cancelling the common factor its
    numerator and denominator are shown to have.  The result is a kernel
    theorem whose grade is that of the library laws it rests on, never above
    the goal's bound: a law the library proves only above the bound is not
    used, and a term that needs it is left as it is. *)

val evaluate_conversion : Algebra_laws.environment -> Tactics.goal -> Conversion.conversion
(** [⊢ t = t'] with every closed arithmetic subterm of [t] replaced by its
    value and every decided comparison by [⊤] or [⊥], then the logical
    constants simplified.  A subterm whose evaluation needs a law the
    library does not provide, such as what a cast is at a negation, is left
    as it is.  A definition is opaque unless its equation is registered as
    an algebra law, as a recursive function's equations need not be: when
    nothing changes it fails, naming the definitions the term applies that
    no registered equation computes. *)

val fold_conversion : Algebra_laws.environment -> Tactics.goal -> Conversion.conversion
(** [⊢ t = t'] with every closed arithmetic subterm of [t] replaced by its
    value, as {!evaluate_conversion} does, but for a term the goal does not
    state, such as an instance of a registered law: a closed natural subterm the
    evaluator does not know, such as [dimension_of univ] at an index type, is
    first rewritten by the theory's simplifier, then evaluated.  The subterms
    with free variables, and the logical structure, are left as they are, so an
    atom of the instance still matches the goal's.  Fails when nothing changes.
    The carriers and laws the evaluation finds are kept across the terms the
    conversion is applied to. *)

val decide_conversion : Algebra_laws.environment -> Tactics.goal -> Conversion.conversion
(** {!evaluate_conversion}, except that a term evaluating to [⊥] is rewritten to
    it rather than refused: how another method refutes a false closed
    comparison, such as [arith] its final [1 ≤ 0]. *)

val literal_comparison_name : string
(** ["literal_comparison"], the name under which the proof methods' simpset
    holds {!literal_comparison}, and by which a proof cites it in a
    simplifier section, as in [simp only: literal_comparison]. *)

val literal_comparison : Algebra_laws.environment -> Simp.simpset -> Conversion.conversion
(** A simplification procedure deciding, to [⊤] or [⊥] or to the test's
    value, a comparison [=], [<] or [≤] of two terms of closed arithmetic
    over literals of a carrier, or a Boolean test that a comparison
    decides, such as [x == y] or [x ≤? y], between them.  A literal is
    [0], [1], a numeral such as [97], or at ℕ [Zero]; closed arithmetic is
    built from literals by [+], [⋅], [-], [^], [div], [mod], negation and
    [Suc].  It is recognised by its shape before any carrier is sought,
    since the procedure is tried
    on every term.  The verdict is certified as {!decide_conversion}
    certifies it, without writing either side in successors.  The
    simplifier would rewrite the sides before reaching the comparison, so
    it is to be tried early (see {!Simp.add_proc}).  The certificate uses
    the constructive laws alone, read from the ancestry as the evaluation
    methods read them, so a power at ℕ is decided where no import makes
    the monoid laws visible.  Which heads are Boolean tests, and the laws
    deciding them, are read from the theory's own simpset: a rule no
    import makes visible, such as [[m ..< m] = []], never makes its head a
    test the procedure decides.  Any other term raises
    {!Simp.Not_applicable}. *)

val boolean_test_laws : Simp.simpset -> string -> Kernel.thm list
(** [boolean_test_laws simplifier] gives, by the name of a head constant
    [r], the laws deciding the Boolean test [r x y] as {!literal_comparison}
    reads them from the simplifier's rules: the unconditional laws
    [⊢ P ⇒ r x y = c] whose premise [P] is a comparison of [x] and [y] or its
    negation, such as [compare_le] and [compare_not_le], or, for a test with
    none, those that its reflecting laws [⊢ (r x y = c) ⇔ P] give, such as
    [compare_less_true] and [compare_less_false]; [[]] for a head with
    neither. The reflecting laws are scanned once, when a head is first
    asked for. *)

val literal_arithmetic_name : string
(** ["literal_arithmetic"], the name under which the proof methods' simpset
    holds {!literal_arithmetic}, and by which a proof cites it, as in
    [simp only: literal_arithmetic]. *)

val literal_arithmetic : Algebra_laws.environment -> Simp.simpset -> Conversion.conversion
(** A simplification procedure evaluating a term of closed arithmetic over
    literals, in the sense of {!literal_comparison}, such as [13 div 2] or
    [2 ^ 10 + 1], to its value, certified as {!evaluate_conversion}
    certifies it; a quotient [n div d] or remainder [n mod d] of ℕ by the
    decomposition [d ⋅ q + r = n] with [r < d].  A value that a rule of the
    simpset in force rewrites, as the numeral equations unfold a numeral
    into sums, is not given, so that the procedure never folds what a rule
    unfolds, except for a quotient or remainder, which no rule writes.  It
    is to be tried early, and any other term raises {!Simp.Not_applicable}. *)

val numeral_successor_name : string
(** ["numeral_successor"], the name under which the proof methods' simpset
    holds {!numeral_successor}, and by which a proof cites it, as in
    [simp only: evenb.simps numeral_successor]. *)

val numeral_successor : Algebra_laws.environment -> Simp.simpset -> Conversion.conversion
(** A simplification procedure by which a natural numeral meets the [Zero]
    and [Suc] patterns of a function's own equations, those of its [fun]
    or its case combinator, without the numeral being written in
    successors: at a call [f … k …] with a numeral [k] where an equation
    has [Suc p], [k] is read as [Suc m], [m] the numeral of its
    predecessor ({!natural_view}), and [0] as [Zero] where it has [Zero],
    below the constructors the two share too, as in [Suc (Suc p)]; the
    call is then rewritten by that equation, so [evenb 2] becomes
    [notb (evenb 1)] and [case 2 of Zero ⇒ a | Suc k ⇒ g k] becomes
    [g 1]. Only an unconditional equation whose rules the simpset in force
    holds is used, and only the arguments its patterns inspect are read,
    so a numeral is never unfolded where no equation asks for it: a law
    about an operation, such as [m + Suc n = Suc (m + n)], is not the
    operation's own equation, and [x + 7] stays as it is. A recursion
    through [Suc] still takes one rewrite for each step it makes. It is
    tried after the rules, and any other term raises
    {!Simp.Not_applicable}. *)

val evaluate_tactic : Algebra_laws.environment -> Tactics.tactic
(** Rewrite the goal by {!evaluate_conversion}, solving it if it becomes [⊤]. *)

(** {1 Numerals for other evaluators}

    A computation over data, such as {!Computation}, meets arithmetic on
    numerals at its leaves.  It evaluates the operands of an operation
    itself, since they may be calls of its own functions, and asks here for
    the operation on their values, certified as {!evaluate_conversion}
    certifies it. *)

type numerals
(** The carriers and laws the numeral evaluator has found, kept across the
    terms it is asked about.  The terms it has evaluated, with their values
    and theorems, are remembered while those terms remain in use outside
    it, and up to 65536 of the latest however briefly they were used, so
    that an operation rebuilt on the same values is evaluated once, while a
    long computation sharing one evaluator does not retain every operation
    it has certified. *)

val numerals : ?atoms:Simp.simpset -> Algebra_laws.environment -> Tactics.goal -> numerals option
(** The numeral evaluator for a goal with the laws and instances of the
    environment as given, or [None] when the binary numerals of the prelude
    are not available.  A decider writing numbers into its own certificates
    passes the theory's visible environment, so that it writes a number as
    a numeral only where the theory has numerals to read it with;
    {!Computation} passes the environment's ancestry.  [atoms], by default
    the environment's simplifier, rewrites a closed natural term met in a
    library law that the evaluator does not know: {!Computation} passes the
    theory's own simpset, as every method rewrites only by the rules the
    imports make visible, while the laws are proved with the ancestry's. *)

val numeral_operation : numerals -> Kernel.term -> bool
(** Whether a term is closed arithmetic, a comparison or a Boolean test
    that {!numeral_value} can decide once its operands are numerals: a
    literal, [Suc], one of the arithmetic operations of a carrier, a cast
    between carriers, a comparison [=], [<] or [≤] at a carrier, or a
    Boolean test that a comparison decides at a carrier.  It is read off
    the head constant and the type, so a test of lists is not one. *)

val numeral_value : numerals -> Kernel.term -> Kernel.thm option
(** [⊢ t = v] for a {!numeral_operation} [t] over numerals, [v] its value, the
    truth value of a decided comparison, or the result of a decided test;
    [None] when an operand is not a numeral or a law is missing. An operation
    of a carrier that a simplification rule also gives the shape of a test,
    as [n < d ⇒ n div d = 0] does the natural quotient, is computed by the
    carrier where that rule does not decide it. A value of a
    field is in lowest terms: a numeral or its negation, the inverse of a
    numeral or its negation, or [p ⋅ d⁻¹], each part of which is its own
    value. *)

val numeral_one : numerals -> Kernel.term -> Kernel.thm option
(** [⊢ numeral d One = 1] for the numeral of one at a carrier, in the form
    {!numeral_value} gives the value one, [1] the carrier's own one, as the
    source writes it; [None] for any other term. *)

val natural_view : numerals -> Kernel.term -> Kernel.thm option
(** [⊢ n = Zero] or [⊢ n = Suc m] for the natural numeral [n], [m] the numeral
    of its predecessor, so that a numeral meets the patterns of a function
    defined by recursion on [Zero] and [Suc] without being unfolded into
    successors; [None] for any other term. Successful views share a
    1024-entry cache in this numeral environment;
    hash collisions replace entries only after comparing actual terms. This
    bounds entry count, while proof size remains subject to caller limits.
    Caller work and cancellation are polled even on hits. Refusals are not
    cached, and no state is shared across numeral environments. *)

val natural_machine_value : numerals -> Kernel.term -> int option
(** Read a normalized natural literal only when it fits a machine integer.
    Reading stops at the machine's value-bit count and charges each digit.
    This is untrusted data conversion, not evidence for a proposition. *)

val natural_machine_term_opt : numerals -> int -> Kernel.term option
(** Construct a nonnegative natural literal when the current imports supply
    its numeral carrier and laws, or [None] if those are unavailable. The
    prelude's digit syntax alone does not establish this capability.
    Negative input raises [Invalid_argument]; cancellation and resource
    exhaustion propagate unchanged. *)

val natural_machine_term : numerals -> int -> Kernel.term
(** Construct a natural literal of a nonnegative machine integer, using the
    current numeral carrier. Raises {!Refusal.Refused} when its laws are unavailable;
    {!natural_machine_term_opt} represents that case explicitly.
    No equation or theorem is asserted. *)

val numeral_term : numerals -> Kernel.simple_type -> string -> Kernel.term option
(** The value, in the form {!numeral_value} gives values, of a decimal at a
    carrier: digits, after a minus sign when negative, and after them a slash
    and the digits of a positive denominator for a fraction, which is
    reduced. [None] when the type has no carrier or the decimal denotes none
    of its values, such as a negative natural or a fraction of integers.
    Large values are written in full; no equation is asserted. *)

val numeral_decimal : numerals -> Kernel.term -> string option
(** The decimal, in the form {!numeral_term} reads, of a value of a carrier
    in the form {!numeral_value} gives, or of a literal; [None] for any other
    term. This is untrusted data conversion, not evidence. *)

val numeral_literal : numerals -> Kernel.term -> bool
(** Whether a term is a numeral in the form {!numeral_value} gives its
    values: [zero_value d] or [numeral d k] at a dictionary [d], for a [k]
    that is a well-formed string of binary digits.  The natural [Zero] and
    [Suc m], and [one_value d], are not literals in this sense. *)
