(** Certified unsat answers for the text of an SMT-LIB script: the kernel's
    theorem that the script's bytes are unsatisfiable under the library's
    reader and semantics ([Logic.SMT.SMTLIB.Semantics.Validation]), with
    the translation of {!Smtlib_statement} as an untrusted proposer.

    {1 The validated route}

    A certificate is Graded source, checked as a theory with the
    vocabulary's imports checks it:

    - a definition [script_text] of the script's bytes, as a string
      literal;
    - the proposer's lemma [script], which fixes the script's symbols,
      assumes its assertions and shows [⊥], proved by [smt] as before;
    - the theorem [script_unsatisfiable], that
      [Validation.unsatisfiable_text o script_text] for every oracle [o],
      or every faithful one where the script's meaning consults the oracle.

    The theorem is proved through [unsatisfiable_text_by_computation]: for
    a model [M] left as a variable, one [compute] reads the bytes through
    the library's lexer and reader and runs the script, keeping the
    arithmetic operations folded ([compute (opaque t)]), and at the reals
    their numerals, order and decimals too; [simp only] with the reflection
    laws of the decisions, and with an equation giving each decimal the
    script writes its value ([SmtlibArithmetic.decimal_value]), turns the false truth value into
    the negation of a proposition [Φ M]. At the bit-vectors, the computation
    reads a bitvector of each width as the bitvector of a word, keeps the
    word operations folded and applies the laws of the reference semantics
    on words ([Logic.SMT.BitVector.Theory.Words]), so that [Φ M] equates
    words; and [blast] refutes [Φ M] by the
    lemma [script], instantiated at the values [M] gives the script's
    symbols. So [Φ] is what the kernel computes from the bytes, never what
    the proposer says: a statement that does not follow from the script's
    meaning fails the last step, and one that says less than the meaning
    only makes [smt]'s proof harder. The proposer's statement, its laws
    and its symbol map guide the proof and are not trusted.

    {1 Translation trusted}

    A script longer than the size limit, one whose text is not UTF-8, so
    that no string literal spells it, and one with a quantifier, which the
    library's semantics does not read, and one that divides reals, whose
    meaning takes the oracle's reciprocal, keeps the lemma alone. Its answer
    says the translation is trusted and why. *)

type vocabulary = {
  imports : string list;  (** The theories it imports, by name in source order. *)
  registrations : string list;  (** The text of each [register] declaration it makes. *)
}
(** A vocabulary theory as a statement reads it: its imports, each of which
    the statement opens, and its registrations, among which that of
    [smtlib_vocabulary] names the laws a proof of the statement cites. *)

val read_vocabulary : Graded_editor.Workspace.t -> string -> (vocabulary, string) result
(** The vocabulary theory of that name, read from the workspace, or why it
    cannot be read. *)

val read_back : Graded_research.Research_branches.branch -> string option
(** Why the statement a branch formulates does not read back, if it does
    not: each assumption of its obligation, and its conclusion, displayed
    as checked theorems are, must parse back to the same term up to
    alpha-equivalence. *)

val default_size_limit : int
(** The largest script, in bytes, whose translation is validated by
    default: 10240, which the kernel reads in under a minute, where a script
    of 100 KB takes more than a quarter of an hour. *)

val trusted_reason : size_limit:int -> string -> string option
(** Why a script's translation is trusted rather than validated, if it is:
    a script longer than [size_limit] bytes, whose text is not UTF-8, that
    writes [exists] or [forall], or that divides reals. *)

val validation_imports : string list
(** The theories a certificate imports besides the vocabulary's, each by
    the declaration that joins it: the bytes, the bit-vectors and the words'
    reference semantics, the meanings of values and the validation of
    answers, by alias, and the strings, opened, for the literal. An unsat
    certificate imports the lists by alias besides, and writes them by their
    constructors, since the lists opened would make a statement's [drop]
    ambiguous; a sat certificate opens them, for its tables' literals. *)

type certificate = {
  source : string;
      (** The certificate as theory source: its imports, the statement's
          {!statement_comments}, and then exactly the text that the kernel
          checked. *)
  account : string;  (** The grade, hypotheses and foundational axioms of its last theorem, as comments. *)
}

val statement_comments : Smtlib_statement.statement -> string list
(** A line comment naming the sort that each type variable stands for, and
    then one naming the symbol of each renamed variable. Each sort and
    symbol is written as the string literal of its name in the script
    ({!Graded.Lexer.quote}), so a name that contains a line break, which a
    quoted SMT-LIB symbol may, cannot end its comment and add text that
    nothing checked, and one with an invisible or direction-changing
    character shows it as an escape. *)

val statement_source : imports:string list -> Smtlib_statement.statement -> string
(** The statement as the body of a theory read in the vocabulary
    [imports]: an [open import] line for each, in order; its
    {!statement_comments}; and the declaration. The parts are separated by
    blank lines. *)

val shallow_proof : work:int -> string list -> string
(** The proof of the proposer's lemma: its assumptions and the cited laws,
    by [smt] with an allowance of [work] engine steps. *)

val deep_source :
  text:string -> universe:string -> shallow:string -> Smtlib_statement.statement -> string * string
(** The route and the theorem of a validated certificate. The route defines
    the script's bytes and states the proposer's lemma with its proof
    [shallow]; the theorem says that the bytes are unsatisfiable, over the
    universe type variable [universe], with its proof. A defect of the
    proposer, such as a statement that misreads the script, makes the
    theorem's proof fail; nothing here is trusted. *)

val universe : Smtlib_statement.statement -> string
(** A type variable for the universe of the declared sorts that the
    statement's own type variables do not use. *)

val account : Graded.Theory.t -> Graded.Kernel.thm -> string
(** What a theorem rests on, as comments: its grade, its hypotheses and the
    foundational axioms its certificate records. *)

val law_names : Graded.Theory.t -> vocabulary -> ((Smtlib_statement.law -> string), string) result
(** The name by which a proof cites each law, by the vocabulary's
    [register smtlib_vocabulary] declaration read in the theory, or why
    there are none. *)

val cited : Graded.Theory.t -> vocabulary -> Smtlib_statement.statement -> (string list, string) result
(** The facts a proof of the statement by [smt] cites besides its
    assumptions, each once, by the vocabulary's names. *)

val certify :
  Graded_research.Research_environment.t -> Graded_research.Research_branches.context ->
  vocabulary -> work:int -> validate:bool -> text:string -> Smtlib_statement.statement ->
  (certificate, string) result
(** The certificate of a script the engine refutes, checked in [context],
    the vocabulary's imports opened, or why there is none. With [validate],
    the certificate proves the theorem about the script's bytes described
    above. A failure of the lemma's proof says that the proof is refused, as
    without validation, and a failure of the theorem's proof that the
    translation is not validated. Without [validate], the certificate is
    the lemma alone, in the vocabulary's imports. *)

(** {1 Certified sat answers}

    A certificate of a [sat] answer is Graded source: [script_text], the
    script's bytes; [script_model], the engine's model written as finite
    tables over the universe ℕ ([Values.table_model]); and the theorem
    [script_satisfiable], that [Validation.satisfiable_text o script_text]
    holds for every oracle [o], or every faithful one where the script's
    meaning consults the oracle, at the reals and at declared sorts. It is
    proved through [satisfiable_text_by_computation] by computing the
    script's meaning in the model, so the engine's model is a proposal: a
    wrong value makes the proof fail. *)

val satisfiable_reason : size_limit:int -> string -> Smt_solve.Model.entry list option -> string option
(** Why a [sat] answer's model is not validated, if it is not: a reason of
    {!trusted_reason}; a model whose check did not pass in full or that
    gives a value no certificate writes (no entries); or a function applied
    to a real, whose table entries computation does not compare. *)

val certify_satisfiable :
  Graded_research.Research_environment.t -> Graded_research.Research_branches.context ->
  vocabulary -> text:string -> Smt_solve.Model.entry list -> (certificate, string) result
(** The certificate of a script that the model with those entries
    satisfies, checked in [context], the vocabulary's imports opened, or why
    there is none: a refused proof says that the model is not validated. *)
