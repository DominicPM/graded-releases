(** Per-instance benchmark records and their summaries.

    A record is a JSON object with at least [family], [answer] and
    [seconds]; [expected] is ["sat"] or ["unsat"] when known, and a nested
    [reference] object holds a reference solver's [solver], [answer] and
    [seconds]. An answer is judged by its {e status}: the expected answer
    when the script declares one, failing that the answer of every reference
    solver that decided the instance, in the record's [reference] or in a
    table of {!statuses}, and none when they differ. An answer is {e wrong}
    when it is ["invalid-model"], a claimed model that fails the harness's
    own check, ["wrong-model"], a model that falsifies a clause, or
    ["invalid-refutation"], a refutation that the SMT runner's independent
    checker does not accept ([Smt_independent]); when the
    kernel refused the replay of its refutation ([replay] with [accepted]
    false); or when it is ["sat"] or ["unsat"] and differs from its status.
    A replay that its deadline stopped before the kernel finished ([replay]
    with [timeout], or, in a record written before that field existed, a
    refusal whose [error] is ["timeout"]) is no refusal. It is {e solved}
    when it is ["sat"] or ["unsat"], is not wrong, is not a ["sat"] whose
    [model_check] is other than ["passed"], and is not an ["unsat"] whose
    [independent] check is ["timeout"] or whose replay did not finish: a
    model the check left ["unchecked"], with a formula without a value, or
    ["partial"], with terms read from the model on trust, is counted apart,
    as the SMT bench's model check reports it, and so are a refutation that
    the independent checker did not finish judging within its bound
    ([unsat_unverified]) and one whose replay did not finish
    ([unsat_unreplayed]). A record without an [independent] verdict, from a
    run before that check existed, is judged as before. *)

type statuses
(** The answers reference solvers gave to instances, by the logic an
    instance states and its name. *)

val no_statuses : statuses
(** The table without instances. *)

val read_statuses : string -> statuses
(** The table written in a file one JSON object a line, with the
    instance's [instance] name as its records give it, its [logic] when the
    script states one, and [answers], an object from each reference
    solver's name to its answer. Only ["sat"] and ["unsat"] answers count. *)

val solved : ?statuses:statuses -> Graded_wire.Json.t -> bool
(** Whether the record's own answer solves its instance. *)

val wrong : ?statuses:statuses -> Graded_wire.Json.t -> bool
(** Whether the record's own answer contradicts its status, is a model that
    fails its check, or is a refutation whose replay was refused. *)

val summary : ?statuses:statuses -> label:string -> timeout:float -> Graded_wire.Json.t list ->
  Graded_wire.Json.t
(** Per family and in total, with answers judged against [statuses] as well:
    instances, solved and wrong counts, the counts of sat answers whose
    model was left unchecked or partial and of unsat answers left
    unverified or whose replay did not finish, which are neither, the
    {e undecided} instances, whose process a wall-clock backstop killed
    before their processor-time limit decided them ({!Bench_pool.limit}),
    PAR-2 (mean of the solving time, or twice [timeout] when unsolved), the
    sorted solving times (cactus data), and the same counts for the
    reference solver when the records carry one. Families keep their order
    of first appearance. *)

val print_table : Graded_wire.Json.t -> unit
(** A plain-text table of a {!summary} on standard output. *)
