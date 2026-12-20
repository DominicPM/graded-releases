(** Differential fuzzing of the generated SAT solver.

    [sat_fuzz.exe [--seed S] [--count N] [--variables V] [--ratio R]
    [--defects DIRECTORY]]

    Each case is a seeded random CNF with [V] variables and about [R ⋅ V]
    clauses of mixed length (one to five literals, repetitions and
    complementary pairs allowed). The generated solver searches the
    problem the [sat] tactic prepares; a model must satisfy the clauses, a
    refutation must replay through the kernel at grade [I], and the answer
    must agree with exhaustive search (at most 20 variables) or z3. Any
    disagreement, malformed answer or replay refusal is written to
    [DIRECTORY/S13-defect-sat-fuzz-SEED-CASE.md] with the instance in
    DIMACS, and the run exits with status 1. Cases are reproducible from the
    seed and case number. *)
