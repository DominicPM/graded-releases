(** Assertion helpers shared by the test executables.  A failed assertion is
    counted and reported, and {!finish} exits with status 1 if any failed, so
    one executable reports every failure of a run.  An executable that ends
    without {!finish}, by returning or by [exit], still fails, with status 2,
    when an assertion failed. *)

open Graded

(** {1 Assertions} *)

(** The number of failures so far. *)
val failures : int ref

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

(** Exit with status 1 if any assertion failed, saying, when a randomised
    test ran, which seed repeats the run. *)
val finish : unit -> unit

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

(** {1 Text} *)

(** [contains text fragment] is whether [fragment] occurs in [text]. *)
val contains : string -> string -> bool

(** {1 Files} *)

(** A fresh private directory, its real path, whose prefix is [prefix];
    it and everything in it is removed when the test executable exits,
    symbolic links unlinked rather than followed. *)
val temporary_directory : string -> string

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
