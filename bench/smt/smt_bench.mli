(** SMT benchmarks of the generated SMT engine linked into [smt].

    [smt_bench.exe [OPTIONS] (MANIFEST [ARCHIVE ...] | --files PATH ...)]

    Each instance runs in its own process: the generated SMT-LIB front end
    elaborates the script and the generated engine solves its queries in
    turn ({!Smt_solve}). The answer of the last query is compared with the
    status the script declares for it. An [unsat] answer has passed the
    generated certificate checker. After solving, outside the time limit,
    the independent checker exported on its own ({!Smt_independent}) judges
    it again within {!Smt_solve.independent_limit} seconds of processor time,
    which the process's limit allows for; the record's [independent] and
    [independent_seconds] give its verdict and time, and [seconds] the
    solving alone. A refutation it refuses is reported as
    ["invalid-refutation"] and counted wrong, and one it did not finish
    judging, ["timeout"], is counted neither solved nor wrong
    ([unsat_unverified], {!Bench_report}).
    A [sat] answer's model has passed the runner's own check
    ({!Smt_solve.run}); a model that fails it is reported as
    ["invalid-model"] and counted wrong, and a model the check leaves
    unchecked or partial is counted neither solved nor wrong
    ({!Bench_report}). A script that the front end refuses is reported as
    ["unsupported"], with the error, its offset and the front end's
    response. Instances are
    grouped into families by the directory below the logic directory, and
    each record names its instance by {!Bench_corpus.instance}'s unique
    [name].

    Options: the time limits of {!Bench_timing} ([--timeout S], default 60;
    [--processor-time], under which [seconds] is the instance's processor
    time and the reference solver keeps its own wall limit;
    [--kill-after S]; [--wall-backstop S]), [--jobs N] (default
    4), [--steps N] (the steps of the engine's CDCL loop for each query,
    default 10⁹), [--blasting eager|lazy] (whether the cone of a bit-vector
    atom is blasted once the atom is registered or once it is first
    assigned, by default as the engine's limits say), [--solve-equations]
    (the assertions are solved for their definitions before they are
    rewritten, which the engine's limits leave off), [--models] (each
    [sat] record gives the values of the declared constants in its [model]
    field, {!Smt_solve.run}; a model too large for the record's JSON limits
    is given as [{"omitted": B}], its encoded size in bytes, beside the
    unchanged answer and model check), [--per-family K] (an
    evenly spaced sample of at most [K] instances of each family, in path
    order), [--max-bytes B] (skip larger scripts), [--reference z3],
    [--statuses FILE] (reference solvers' answers, {!Bench_report.read_statuses},
    by which an answer to a script that declares no status is judged),
    [--output FILE], [--summary FILE], [--label TEXT]. The time limit belongs to the harness; [ticks] counts
    the engine's deterministic work-hook steps, and [core_usage] the
    process's processor time on performance cores and the instructions it
    retired ({!Bench_pool.run}), so that runs at different loads can be
    compared by their work. *)
