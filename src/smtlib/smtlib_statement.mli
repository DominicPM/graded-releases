(** The statement that an SMT-LIB script's assertions are unsatisfiable
    together, as Graded source: a lemma [script] that fixes the script's
    declared symbols, assumes its assertions, one clause each, and shows
    [⊥]. A certified answer proves the statement by [smt] and then checks
    it against the meaning the library computes from the script's bytes
    ({!Smtlib_validation}), so the translation is a proposal, trusted only
    for a script that the validation does not read. It is printed so that
    it can be reviewed.

    The translation names no theory. A statement is read in a vocabulary
    that its caller supplies: the imports of one library theory, each
    opened, which bring the integers, the reals, the truth values and the
    decisions below, with their notation, which the translation writes. A
    proof of the statement cites the laws of the decisions, which the
    translation names only by their roles ({!law}): the vocabulary's
    [register smtlib_vocabulary] declaration binds them.

    The generated front end ([Logic.SMT.SMTLIB.Elaboration.Script]) reads
    the script first, as the engine does. It checks sorts, resolves
    [define-fun] and [let], and shares each repeated term as one node of its
    term table, so the translation reads the problem the engine solves, with
    the front end's normal forms: [(- x)] is a negation, chained comparisons
    and equations are conjunctions of binary ones, [distinct] at the
    Booleans is pairwise exclusive disjunction, and an equation that is the
    argument of a function stands under a proxy, which denotes it.

    {1 Scripts}

    Only a script with exactly one [check-sat], and no [check-sat-assuming],
    [push], [pop], [reset] or [reset-assertions], has a statement; any other
    is refused as an [incremental script]. The statement covers the
    assertions in scope at that [check-sat], in order.

    {1 Sorts and symbols}

    [Bool] is [bool], [Int] is [ℤ] and [Real] is [ℝ]. A declared sort is a
    type variable, [α], [β] and on, and {!statement.sorts} says which sort
    each stands for. A declared constant or function is a fixed variable,
    named [s_] followed by its name with each character other than an ASCII
    letter, digit or [_] written as [_], and a numeric suffix where two
    names would coincide. A Boolean symbol is a truth value, so that a
    conditional can decide on it: in a formula it is read as [p = True].
    [(_ BitVec n)] is [word n], the machine words of [Data.Word.Type] whose
    width is the numeral type [n]. Other sorts are refused for now: arrays,
    datatypes, strings and regular languages.

    {1 Formulas}

    [true], [false], [not], [and], [or], [=>] and the equivalence of
    formulas are [⊤], [⊥], [¬], [∧], [∨], [⇒] and [⇔]. [xor] is [¬(a ⇔ b)].
    [distinct] is pairwise [≠]. A Boolean [ite c x y] is
    [(c ⇒ x) ∧ (¬c ⇒ y)]: classically the conditional, and
    intuitionistically its weakest reading, so that a refutation of it is
    the strongest theorem. Equations and comparisons are [=], [<], [≤], [>]
    and [≥]. The front end reads an existential at the head of an
    assertion, in positive position, as fresh constants, which are fixed
    variables named after the bound variables: refuting the assertion for
    every value of them refutes the existential. Any other quantified
    formula is refused.

    {1 Terms}

    Numerals are [(n : ℤ)] at the integers and [(n : ℝ)] or [(p / q : ℝ)]
    at the reals; the front end reads a numeral at the reals exactly in the
    logics of real arithmetic alone. [+], [-], [*] and negation are the
    ring's. SMT-LIB leaves [div], [mod] and [/] by zero unspecified, any
    total value being allowed, while Graded's division by zero gives zero;
    so a division is translated only when its divisor is a nonzero numeral
    or the negation of one, as [x div n], [x mod n] and [x / n], and
    otherwise refused as [division by a non-numeral] or [division by zero].
    Integer [div] and [mod] are Euclidean in both, with a remainder that is
    never negative. A conditional term [ite c x y] is [if d then x else y],
    where [d] is the decision of [c] below.

    A bit-vector literal of width [n] is the numeral [(v : word n)]. [bvnot],
    [bvand], [bvor], [bvxor], [bvneg], [bvadd], [bvsub], [bvmul] and
    [bvurem] are [NOT], [AND], [OR], [XOR], negation, [+], [-], [*] and
    [mod] at the words; [bvsrem] is [signed_remainder]; [bvshl] and
    [bvlshr] shift by the unsigned value of their amount, [x << unsigned y]
    and [x >> unsigned y]. The front end writes [bvnand], [bvnor],
    [bvxnor] and [bvcomp] by these. These are the operations that [smt]'s
    machine-word profile replays. The quotients [bvudiv] and [bvsdiv], whose
    value at a zero divisor SMT-LIB fixes and the words' does not, the
    comparisons, which [smt] reads only as atoms of arithmetic, and the
    operators that change a width are refused, by name, as is any other
    operator.

    {1 Decisions}

    The decision of a condition is a truth value equal to [True] exactly
    when the condition holds, built from truth values alone: [True],
    [False], a Boolean symbol, [notb], [&&], [||], a conditional; [a <? b]
    and [a ≤? b] for comparisons at [ℤ], [b <? a] and [b ≤? a] for [>] and
    [≥]; [a == b] for equations at [ℤ], and [notb (a == b)] for each pair of
    a [distinct]. [=>] is [notb a || b], the equivalence of two decisions
    [if a then b else notb b] and their [xor] [if a then notb b else b].
    Any other condition, such as a comparison at [ℝ] or an equation at a
    declared sort, is decided classically by [drop c], and the statement is
    then at grade C.

    {1 Sharing}

    A term or formula that one assertion reads more than once, in the same
    reading, is named once by a Graded [let] at the head of that assertion
    when its text is longer than 32 bytes, so that the statement grows with
    the front end's table rather than with the script's unshared size. Each
    [let] names a subterm of the assertion, after the subterms it uses. *)

type law = Less | Less_equal | Equal | Lift_true | Lift_false | Drop
(** A law that a proof of a statement cites: that of a decision, [<?],
    [≤?] or [==], that it is [True] exactly when its comparison or
    equation holds; [lift True = ⊤] and [lift False = ⊥]; and
    [lift (drop p) ⇔ p]. The vocabulary names each by the role {!role}
    gives it in its [register smtlib_vocabulary] declaration, so that the
    translation names no law. *)

val role : law -> string
(** The role of a law in a [register smtlib_vocabulary] declaration:
    [less], [less_equal], [equal], [lift_true], [lift_false] and [drop]. *)

type fact =
  | Law of law
  | Instance of law * string
      (** The law at a proposition, written as the statement writes it but
          without its [let]s, for its first variable. *)
(** A fact that a proof cites, by the law the vocabulary names. *)

type value_sort = Boolean | Integer | Real | Declared of int | BitVector of int
(** The sort of a declared symbol's argument or value: [Bool], [Int],
    [Real], the declared sort with the given number, or [(_ BitVec n)] of
    the given width. *)

type symbol = {
  variable : string;  (** The fixed variable that stands for it. *)
  name : string;  (** Its name, as the script writes it without bars. *)
  arguments : value_sort list;  (** The sorts of its arguments, none for a constant. *)
  result : value_sort;  (** The sort of its value. *)
}
(** A declared symbol that the statement fixes as a variable. *)

type resizing = {
  operation : string;
      (** The operation as the laws of [Logic.SMT.BitVector.Theory.Words]
          name it: [extract], [zero_extend], [sign_extend], [repeat] or
          [concatenate]. *)
  parameters : int list;  (** Its indices: the positions of an extraction, or the amount or count. *)
  operands : int list;  (** The widths of its operands. *)
  width : int;  (** The width of its result. *)
}
(** An operation of the statement whose result has another width than an
    operand, read at the word type of each width: a concatenation is read
    resized to the word type of its width. *)

type statement = {
  sorts : (string * string) list;
      (** Each type variable that stands for a declared sort, with the sort
          as the script writes it, in order of the sorts' numbers. *)
  renamed : (string * string) list;
      (** Each fixed variable whose name is not [s_] followed by the name of
          its symbol, with that name, in order of first use. *)
  symbols : symbol list;
      (** The declared symbols that the statement fixes, in order of first
          use, by which a validation instantiates the statement at a
          model's values ({!Smtlib_validation}). *)
  declaration : string;
      (** [lemma script:] with its [fixes], [assumes] and [shows ⊥]
          clauses and no proof, declared at grade C when [classical]. *)
  classical : bool;
      (** Whether the statement reads the reals, whose order and field are
          classical, or decides a condition by [drop]. *)
  widths : int list;
      (** The widths of the bit-vector sorts the statement reads, each
          once, in increasing order. *)
  resizings : resizing list;
      (** The operations that change a width, each once, in order of first
          use, by which a validation instantiates their laws at those
          widths. *)
  facts : (fact list, string) result;
      (** The facts that a proof of the statement by [smt] cites besides its
          assumptions, or why there are none: the law of each decision
          operation it uses, in the order of {!law}; where a condition is
          decided by [drop], the laws of [lift], since [smt] reads [lift]
          only by its cited equations; and then the law of [drop] at each
          condition decided by [drop], in order of first use, since [smt]
          does not instantiate a law over a proposition and a proof's facts
          cannot name an assumption's [let]s. A condition longer than
          64 KiB so written leaves no facts. They guide a proof, which the
          kernel checks, and are not part of the statement. *)
}

val of_script : string -> (statement, string) result
(** The statement of the text of a script, or why the script has none: the
    front end's refusal of it, as [the front end refuses the script: …], or
    the first part of it outside the translation above, or, as a defect
    of the translation, a problem not in the binary form that the front end
    produces. The front end's
    elaboration charges the work hook ([Solver_control]), so a caller's
    deadline can bound it ({!Smt_solve.monitored}). *)

val source : imports:string list -> statement -> string
(** The statement as the body of a theory read in the vocabulary
    [imports]: an [open import] line for each, in order; a comment naming the sort that each type variable stands
    for and the symbol of each renamed variable; and the declaration. The
    parts are separated by blank lines. *)
