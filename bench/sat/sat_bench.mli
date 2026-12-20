(** SAT benchmarks of the generated solvers linked into [sat].

    [sat_bench.exe [OPTIONS] (MANIFEST [FAMILY ...] | --files PATH ...)]

    Each instance runs in its own process. The default {e engine} mode runs
    the generated solver on the instance's clauses and checks any model
    against them; a model that falsifies a clause is reported as
    ["wrong-model"] and counted wrong. Its refutations are not checked.
    [--replay] runs the [sat] tactic's pipeline instead: the clauses become
    kernel assumptions over fresh [prop] variables, the solver searches the
    problem {!Clausal_refutation.prepare} numbers, and every refutation is
    replayed by {!Clausal_refutation.reconstruct}; the record carries the
    replay time, the theorem's grade and any refusal, and a refutation whose
    replay is refused is counted wrong ({!Bench_report}). A replay that the
    deadline stops before the kernel finishes is marked [timeout] and is
    neither: the answer is counted unverified, not solved.
    Each record names its instance by {!Bench_corpus.instance}'s unique
    [name].

    Options: the time limits of {!Bench_timing} ([--timeout S], the harness
    deadline per instance, default 60; [--processor-time], under which the
    deadline counts the instance's processor time and [seconds] is that
    time, as in [smt_bench]; [--kill-after S]; [--wall-backstop S]),
    [--jobs N] (default 4), [--fuel N] (solver fuel, default 10⁹: the
    deadline decides), [--limit K] (instances per family), [--reference z3],
    [--statuses FILE] (reference solvers' answers, {!Bench_report.read_statuses}),
    [--output FILE] (JSON lines, default standard output), [--summary FILE]
    and [--label TEXT]. A summary table is printed on standard error.
    Time limits belong to the harness: the solver's own budgets stay
    deterministic, and [ticks] counts its work-hook calls. *)
