(** The SMT-LIB command line: the generated SMT engine on one script.

    [graded_cli smtlib [--timeout SECONDS] [--steps N] [--blasting eager|lazy]
    [--statistics] [--print-statement | --certify [--work N]]
    [--vocabulary THEORY] [--root DIRECTORY] [--jobs N] SCRIPT.smt2] reads
    the script and runs it as the SMT benchmarks do ({!Smt_solve.run}): the generated SMT-LIB
    front end elaborates it and the generated engine solves its queries in
    turn on one engine, with the collector set as the benchmarks run it
    ({!Runtime_options.collect_for} [Solving]). The answer of the last
    query is printed on standard output as SMT-LIB writes it: [sat],
    [unsat] or [unknown], or [unsupported] when the front end refuses the
    script.

    No answer is a kernel proof. An [unsat] answer's certificate has passed
    the generated certificate checker of the engine's export and then the
    independent checker exported on its own ({!Smt_independent}), both
    native code from the unverified code generator; a [sat] answer's model
    has passed the runner's own untrusted check in full. Every other answer
    is [unknown], with the reason on standard error: a refutation that the
    independent checker refuses, cannot read, did not finish judging or
    could not run, because the two exports are out of date with each
    other; a model that fails the check, or that the check reads in part on
    trust or cannot evaluate; a query the engine leaves undecided; and a
    script stopped at [--timeout]. The front end's error for an unsupported
    script goes to standard error too. [--statistics] writes the run's seconds,
    the engine's deterministic work-hook ticks and the runner's fields to
    standard error as one JSON object.

    [--print-statement] solves nothing. It prints the Graded statement that
    the script's assertions are unsatisfiable together
    ({!Smtlib_statement}), which a certified [unsat] answer proves, once that
    statement has been elaborated in a private context of its vocabulary
    ({!Graded_research.Research_branches.open_context}): the imports of the
    theory [--vocabulary] names, read from its header beneath [--root] and
    each opened, in order, with the theories of [--root] loaded as the
    shared options say and the collector set for checking; and each of its
    assumptions and its conclusion, displayed as the checked theorems of a
    theory are, has been read back to the same term up to alpha-equivalence.
    Otherwise it prints [unknown (not certified: REASON)], with the
    statement, if there is one and its vocabulary can be read, on standard
    error. [--print-statement] and [--certify] need [--vocabulary], which
    nothing else takes.

    [--certify] makes an [unsat] answer a kernel theorem. Once the engine
    refutes the script, its statement is read back as for
    [--print-statement] and then checked, with a proof, as a declaration
    of the same private context: [using assms] and the statement's facts
    ({!Smtlib_statement.statement.facts}), [by (smt (work N))], where [N]
    is [--work], by default the larger of smt's default allowance and
    eight times the work-hook ticks the engine spent on the script. Only
    when the kernel accepts that declaration is [unsat] printed, followed
    by the statement's source, its proof, and comments giving the
    theorem's grade, its hypotheses and the foundational axioms its
    certificate records. The theorem says what the statement says: the
    translation from the script to the statement is the one step the
    kernel does not check, and it is printed so that it can be reviewed.
    A refutation that is not so certified, because the script has no
    statement, the statement does not read back, or the kernel refuses the
    proof or the deadline stops it, is answered
    [unknown (not certified: REASON)]; when it is certified, the
    independent checker's verdict does not matter. A script longer than
    [--validate-bytes] keeps the statement's lemma alone, and its answer is
    [unsat (translation trusted: REASON)].

    With [--certify], a model that the runner checked in full is validated
    by the kernel too: the theorem that the script's text is satisfiable is
    proved by computing its meaning in the model, and [sat] is printed
    with that theorem's source and account. A model outside what the
    validation reads, or one the runner did not check in full, is printed
    [sat (model untrusted: REASON)] or [sat (model untrusted)], and one the
    kernel refuses [sat (model not validated: REASON)]. Any other answer is
    printed as without [--certify]. *)

val synopsis : string

val run : unit -> int
(** Run the command line of [Sys.argv]: [0] once an answer or a statement is
    printed, and [1] when the script cannot be read. *)
