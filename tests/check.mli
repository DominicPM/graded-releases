(** Assertion helpers shared by the test executables.  A failed assertion is
    counted and reported, and the executable exits with status 2 as it ends,
    by returning or by [exit], if any failed or if a test module ran neither
    an assertion nor a block, so that one executable, and every test module
    linked into it, reports every failure of a run.  Assertions may be made
    from several domains: each is counted, and a domain spawned inside a
    block reports under its name.  A test module that uses more processor
    time than [GRADED_TEST_TIMEOUT] seconds (by default 1800, and without
    limit when it is 0) ends the executable with status 3, naming the block
    it was in. *)

open Graded

(** {1 Assertions} *)

(** [check name condition] counts and reports a failure named [name] unless
    [condition] holds. A failure is reported under the names of the blocks
    ({!run}) enclosing it, so [name] need only be unique within its block. *)
val check : string -> bool -> unit

(** [check_eq name ~show expected actual] is a failure unless the values are
    [equal] (by default, structurally equal), reporting both. Kernel values
    are compared with the equalities below, never structurally: their
    representation carries caches and declaration records that polymorphic
    equality would inspect or loop on. *)
val check_eq : ?equal:('a -> 'a -> bool) -> string -> show:('a -> string) -> 'a -> 'a -> unit

(** [run name block] runs a block of assertions, counting an exception that
    escapes it as one failure, so that later blocks still run. Each failure
    inside it is reported as [name: assertion], after the names of any
    blocks enclosing this one. *)
val run : string -> (unit -> unit) -> unit

(** [succeeds name f] is a failure named [name] unless [f ()] returns,
    reporting the exception it raised: an assertion for a step, such as a
    compiled client's run, that checks what it runs by raising. *)
val succeeds : string -> (unit -> unit) -> unit

(** End a test module: it fails if neither an assertion nor a block ran in
    it, and each of its blocks in which no assertion ran is named, since such
    a block checks something only if it raises when that fails. The next
    module has the whole processor-time limit. The verdict waits for the
    executable to end, when the failures are counted, with the seed that
    repeats the run when a randomised test ran, and, with
    [GRADED_TEST_VERBOSE] set, the number of assertions. With
    [GRADED_TEST_VERBOSE] set, each module also reports the processor time
    it used, which decides how test modules share executables. *)
val finish : unit -> unit

(** Declare this run of the executable a helper that asserts nothing, such as
    a child process a test spawns or a mode that prints the data a test
    checks: ending it gives no verdict. *)
val helper : unit -> unit

(** {1 Randomness} *)

(** [random_state default] is a generator for one randomised test, seeded
    with [default], or with [default] and the integer in [GRADED_TEST_SEED]
    when that is set: every run is deterministic, and another seed explores
    further. A test seeds each of its generators distinctly. *)
val random_state : int array -> Random.State.t

(** {1 Expected failures}

    Each requires its function to raise one exact exception. Returning, or
    raising any other exception, is a failure reported with both what was
    expected and what happened. *)

(** [fails_with name expected f] requires [f] to raise [Failure expected]. *)
val fails_with : string -> string -> (unit -> 'a) -> unit

(** [refused_by_kernel name expected f] requires [f] to raise
    [Kernel.Refused expected], as a kernel operation whose condition does not
    hold does. *)
val refused_by_kernel : string -> string -> (unit -> 'a) -> unit

(** [conflicts_with name expected f] requires [f] to raise
    [Context_merge.Conflict expected], as a join of conflicting contexts
    does. *)
val conflicts_with : string -> string -> (unit -> 'a) -> unit

(** [refused_with name expected f] requires [f] to raise
    [Refusal.Refused expected], as a refusal of what a reader wrote does. *)
val refused_with : string -> string -> (unit -> 'a) -> unit

(** [invalid_with name expected f] requires [f] to raise
    [Invalid_argument expected]. *)
val invalid_with : string -> string -> (unit -> 'a) -> unit

(** [fails_reporting name expected f] requires [f] to raise a [Failure]
    whose message contains [expected]: a located parser diagnostic, or a
    refusal that begins with a temporary path. *)
val fails_reporting : string -> string -> (unit -> 'a) -> unit

(** [refused_reporting name expected f] requires [f] to raise
    [Refusal.Refused] whose message contains [expected]. *)
val refused_reporting : string -> string -> (unit -> 'a) -> unit

(** [refused_at name ~at expected f] requires a string reader's refusal
    whose first line is at [at] (line:column) and ends with [expected]. *)
val refused_at : string -> at:string -> string -> (unit -> 'a) -> unit

(** {1 Theorems} *)

(** Whether a theorem is at the constructive grade. *)
val is_constructive : Kernel.thm -> bool

(** Whether a theorem is at exactly the grade of a world. *)
val at : World.t -> Kernel.thm -> bool

(** A theorem with no context and no hypotheses at the constructive grade. *)
val closed_constructive : Kernel.thm -> bool

(** Theorems with the same context, hypotheses and conclusion up to
    alpha-equivalence, and the same grade. *)
val same_theorem : Kernel.thm -> Kernel.thm -> bool

(** {!Kernel.type_equal}: the same type. *)
val equal_type : Kernel.simple_type -> Kernel.simple_type -> bool

(** {!Kernel.term_equal}: the same term, bound names included; use
    {!Kernel.alpha_equal} for alpha-equivalence. *)
val equal_term : Kernel.term -> Kernel.term -> bool

(** {!same_theorem}. *)
val equal_thm : Kernel.thm -> Kernel.thm -> bool

(** The same resolved source location, names and inferred types. *)
val equal_occurrence : Parser.occurrence -> Parser.occurrence -> bool

(** The same theorems, in any order, each as often in one list as in the
    other. *)
val same_theorems : Kernel.thm list -> Kernel.thm list -> bool

(** The type of propositions. *)
val prop : Kernel.simple_type

(** [empty_type signature (name, arity)] declares a type constructor of this
    arity, with no values, in the signature: the comprehension type of the
    unsatisfiable predicate over the host type [a0 -> ... -> a(n-1) -> prop].
    It also declares the representation constant [name ^ "_rep"].  Its
    support is constructive. *)
val empty_type : Kernel.signature -> string * int -> Kernel.signature

(** The propositional variables [p], [q] and [r]. *)
val pv : Kernel.term

val qv : Kernel.term

val rv : Kernel.term

(** {1 Time and cost} *)

(** Seconds after which waiting on another process or domain means the
    awaited event will never come.  No machine load delays a correct run
    this long; a test of a limit itself constructs one that cannot race. *)
val patience : float

(** A deadline {!patience} seconds from now. *)
val patient_deadline : unit -> Deadline.t

(** [work f] is the result of [f] and the kernel work it charged: a measure
    of cost that, unlike elapsed time, does not depend on the machine. *)
val work : (unit -> 'a) -> 'a * int

(** [measure format ...] prints a line reporting a measurement when
    [GRADED_TEST_VERBOSE] is set to anything but [0], and nothing otherwise:
    a passing run is silent. *)
val measure : ('a, unit, string, unit) format4 -> 'a

(** {1 Diagnostics} *)

(** [captured action] is the result of [action] and the lines it gave
    {!Graded.Stderr_line.print}, from any domain, in order and written nowhere: a test
    that injects a fault asserts the report instead of printing it. *)
val captured : (unit -> 'a) -> 'a * string list

(** [reporting expected action] is the result of [action], requiring each
    fragment of [expected] to occur in some line [action] gives
    {!Graded.Stderr_line.print}, and every such line to contain a fragment of
    [expected] or of [permitted] (none by default), for what a race may or
    may not report. The lines are written nowhere. *)
val reporting : ?permitted:string list -> string list -> (unit -> 'a) -> 'a

(** [succeeds_in_child reports body]: whether [body] neither raises nor fails
    an assertion in a forked process of its own, {!reporting} [reports], and
    ends within {!patience}: a regression that strands a task or deadlocks
    then fails one test instead of hanging the executable. This process must
    not have started a domain. *)
val succeeds_in_child : ?permitted:string list -> string list -> (unit -> unit) -> bool

(** {1 Text} *)

(** [contains text fragment] is whether [fragment] occurs in [text]. *)
val contains : string -> string -> bool

(** {1 Files} *)

(** [temporary_directory prefix] is {!Scratch.directory}[ prefix]: a fresh
    private directory, its real path, whose name starts with [prefix]; it and
    everything in it is removed when the test executable exits, symbolic links
    unlinked rather than followed. *)
val temporary_directory : string -> string

(** Give this process, and the programs it starts from now on, a fresh runtime
    directory in place of the user's, removed when the executable exits: a
    test that listens or attaches as a research authority neither meets the
    sockets of the user's own servers nor leaves any beside them. *)
val private_sockets : unit -> unit

(** [built path] is [path] relative to the directory of the running test
    executable, where the build places the helper programs and the built
    source tree it runs: [built "workers/worker_probe.exe"] names the same
    program whichever directory the test is run from. *)
val built : string -> string

(** {1 Documents} *)

(** The value of a successful step, or its diagnostic as a failure. *)
val success : ('a, Diagnostic.t) result -> 'a

(** A theory read from its source, a failure reported as one diagnostic:
    see {!Theory_syntax.summary}. *)
val parse_theory : ?on_failure:(Theory_syntax.t -> unit) -> Source.t -> (Theory_syntax.t, Diagnostic.t) result

(** A proof script parsed from the whole of a text. *)
val script : string -> Proof_script.t

(** [check_theory initial name body] parses and checks the theory [name]
    with [body] between its header and its end, over [initial]; a parse
    failure is returned like a check failure. *)
val check_theory :
  ?extensions:Proof_method.extension list -> Theory.t -> string -> string ->
  (Theory_document.checked, Diagnostic.t) result

(** [check_document parent text] parses and checks the theory [text]
    declares as a new theory over [parent] and [imports]; a parse failure is
    returned like a check failure. *)
val check_document :
  ?control:Search_control.t -> ?extensions:Proof_method.extension list -> ?imports:Theory.t list ->
  ?uri:string -> ?version:int -> Theory.t -> string -> (Theory_document.checked, Diagnostic.t) result

(** {1 Outcomes} *)

(** An outcome that must succeed, reporting the diagnostic where it does not. *)
val check_ok : string -> ('a, Diagnostic.t) result -> unit

(** [rejected name ~code ~message outcome] requires a rejection with exactly
    this code and message, so that a different check refusing the same text
    cannot pass for the one named. *)
val rejected : string -> code:string -> message:string -> ('a, Diagnostic.t) result -> unit

(** [rejected_ending name ~code ~ending outcome] requires a rejection with
    this code whose message ends with [ending], for a message that lists
    every token the parser could have accepted. *)
val rejected_ending : string -> code:string -> ending:string -> ('a, Diagnostic.t) result -> unit
