(** Differential fuzzing of the generated SMT engine against z3.

    [smt_fuzz.exe [--seed S] [--count N] [--logic QF_UF|QF_LRA] [--size K]
    [--defects DIRECTORY]]

    Each case is a seeded random SMT-LIB script: for QF_UF, equations,
    disequations and predicate applications over constants of one
    uninterpreted sort under a unary and a binary function, with Booleans
    under the functions; for QF_LRA, linear comparisons and equations over
    real variables with small rational coefficients. Atoms are combined by
    random Boolean structure ([and], [or], [not], [=>], [xor], [ite], [=])
    into [K] assertions. The script goes through the same front end and
    engine as the benchmarks ({!Smt_solve}). An answer contradicting z3's,
    or a refusal of the front end, is written to
    [DIRECTORY/S13-defect-smt-fuzz-LOGIC-SEED-CASE.md] with the script, and
    the run exits with status 1. Unknown answers and timeouts are counted,
    not reported. Requires z3. *)
