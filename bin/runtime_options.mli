(** Shared explicit paths and error reporting for batch checking and editor
    transport. *)
type t = {
  root : string;
  library_path : string list;
      (** The directories given with [--library-path], in order: library roots,
          or directories of them. *)
  jobs : int;
  sdk : string;  (** The absolute Graded SDK directory, the Dune [src] build directory. *)
  compiler : Graded_host.Ml_compile.config;
  ml_timeout : float option;
  research_grace : float option;
  artefacts : [ `Off | `Cache | `Verify ];
  (** [`Cache] by default for long-lived engines, [`Off] for batch commands. Only
      theory images of imported loads may skip authored tactics. *)
  artefact_cache : string;  (** The absolute store directory, given or {!Graded.Theory_image.default_cache}. *)
  cold : bool;  (** CLI-only override that reads and writes no images, nor [html] cached pages, regardless of argument order. *)
  verify_images : bool;
  (** CLI-only [--verify-images]: [artefacts] is [`Verify], and each signed image is compared with a fresh check's. *)
  trusted_builders : string list;  (** The files of builder keys [--trusted-builder] gives, in order. *)
  shared_images : string list;  (** The shared image stores [--shared-images] gives, in order. *)
  remote_cache : Graded.Remote_cache.t option;
  (** The remote cache [--remote-cache] names, else the environment's
      {!Graded.Remote_cache.variable}; none without {!signed_images}. *)
  signed_images : bool;
  (** False when the environment sets [GRADED_SIGNED_IMAGES=off], as [make release-check] does: the store then
      trusts no builder and opens no shared store, whatever the configuration directory lists, and so reads none
      of the copies of signed images it already holds. *)
  writable : string list;
      (** The libraries named by [--writable-library], in order, which a
          research process's edits change besides the root's own; with any,
          the root's library is resolved with every library on the library
          path ({!Graded_editor.Library.span}). *)
  given : string list;  (** The options given on the command line, such as [--jobs], in order of name. *)
  passed : (string * string option) list;
  (** The options given on the command line in the order given, each with
      its value if it takes one, so that a command can start another
      process with the same settings. *)
}

exception Usage of string
(** A command line that cannot be run, with a fragment saying why. *)

type setup = {
  workspace : Graded_editor.Workspace.t;
      (** The root, or with {!libraries} the current library's workspace
          ({!Graded_editor.Library.workspace}), which reads the theories of
          the libraries it requires from their roots and writes only beneath
          its own. *)
  libraries : Graded_editor.Library.t option;
      (** The root's library and those it requires, when the root holds a
          {!Graded_editor.Library.manifest_file}: found on [--library-path],
          then among the libraries fetched for the root
          ({!Graded_editor.Library_store.fetched}), then on
          [GRADED_LIBRARY_PATH], then in the directory holding the root;
          with [writable], every library found there, those named written
          besides the root's own. *)
  admit : (importer:Graded.Theory_name.t -> Graded.Theory_name.t -> (unit, string) result) option;
      (** {!Graded_editor.Library.admits} for {!libraries}, which every loader
          of the setup is given; [None] admits every import. *)
  base : Graded.Theory.t;  (** The foundation every theory is checked over. *)
  read : Graded.Theory_name.t -> (Graded.Source.t, string) result;
      (** {!Graded_editor.Workspace.read} of [workspace]; a failure names the
          file by its path beneath its root. *)
  display : string -> string;  (** {!Graded_editor.Workspace.relative} for this root. *)
  backend : unit -> Graded.Theory_document.backend;  (** A fresh embedded-OCaml backend as configured. *)
  theory_images : Graded.Theory_image.t option;
  (** The store of trusted theory images, in [images] beneath [artefact_cache]:
      read and written for [`Cache], only written for [`Verify]. *)
}
(** What every tool checks theories with. *)

val parse : ?common:string list -> ?research:bool -> ?extra:(Arg.key * Arg.spec * Arg.doc) list -> ?argv:string array -> usage:string -> unit -> t * string list
(** Parse [--root], [--jobs], [--ml-sdk], [--ocamlc] and [--ml-timeout], and any [extra] options; [--help] prints
    [usage] and the options, and [--version] the executable's build, and each then exits with status 0.
    [--root] defaults to the current directory; one given explicitly that
    cannot be opened as a directory is a {!Usage} error, as is a negative
    [--memory-limit]. The default SDK is the Dune
    [src] build directory beside these executables; an explicit path permits
    launching from another working directory. Return positional arguments.
    [--jobs] must be positive and defaults to the processor's cores,
    {!Graded.Domain_budget.cores}.
    [--ml-timeout] must be positive and finite; without it [ml_timeout] is
    [None], and embedded OCaml has {!Graded_host.Ml_document.backend}'s
    default time limit. With [research] (default false), also parse
    [--research-grace], positive and finite, for
    {!Graded_research.Research_service.create}'s [grace]; without it, or
    without [research], that field is [None]. With [research], also parse
    [--writable-library NAME], repeatable, into [writable]; {!setup} refuses
    it for a root holding no manifest.
    [--memory-limit MIB] sets a budget of live major-heap data that stops
    work reaching it ({!Graded.Runtime_memory.configure}); zero sets none.
    Left out, there is none.
    [--artefacts off|cache|verify] defaults to [cache] with [research]
    (the language server and MCP engines) and to [off] otherwise.
    [--artefact-cache DIRECTORY] defaults to {!Graded.Theory_image.default_cache} of the root.
    [cache] is {!Graded.Theory_image}: an imported theory with a trusted image
    at its exact key takes every proof obligation's theorem from the image,
    executing no tactic, and every theory checked from source has its image
    written afterwards, from that check. [verify] reads no image and checks
    every proof from source, writing the image of each theory it checks.
    [off] neither reads nor writes images.
    Fresh batch commands also accept [--cold], which reads and writes no
    images, and for [html] no cached pages ({!Graded_presentation.Fragment_cache}),
    regardless of argument order, and [--verify-images], which is [verify]
    with every signed image of a trusted builder compared with the image the
    fresh check writes; with [--cold] or [--artefacts] it is a {!Usage}
    error. Long-lived research/editor
    processes accept neither: their actual nominal identities stay shared.
    [--trusted-builder FILE] and [--shared-images DIRECTORY], each repeatable,
    add trusted builder keys ({!Graded.Builder_signature.load}) and shared
    image stores to those the configuration directory lists. With
    [GRADED_SIGNED_IMAGES=off] in the environment ({!t.signed_images}), they,
    [--remote-cache] and [--verify-images] are {!Usage} errors, as is any
    other non-empty value of the variable.
    [--remote-cache URL] names the remote cache ({!Graded.Remote_cache})
    that {!setup} fetches the packs of required libraries from, an HTTP(S)
    URL or a directory; without it, a non-empty
    [GRADED_REMOTE_CACHE] names one, unless [GRADED_SIGNED_IMAGES=off]. A
    name that is neither is a {!Usage} error naming where it was given.
    [argv] (default [Sys.argv]) is the command line, program name first.
    [usage] is the command synopsis without a [usage:] prefix. An unknown
    option raises {!Usage}. [common], when supplied, selects which shared
    options the command accepts and lists in its help, [--cold] among them. [--version] remains
    available; [extra] options are unaffected. *)

val protect_host : unit -> unit
(** {!Graded.Runtime_memory.protect_host} for a batch command that loads
    theories: under a budget [--memory-limit] or [GRADED_MEMORY_LIMIT_MB]
    asked for, a stop at a footprint of twice the budget or 80% of physical
    memory. *)

val reexported : (Graded.Theory_name.t -> (Graded.Source.t, string) result) -> Graded.Theory_name.t list -> string list
(** The theories [names] and what they re-export, transitively, by public
    imports read from their headers before anything is checked: a directory
    theory stands for its directory.  A theory that cannot be read or parsed
    re-exports nothing here; its load reports why. *)

val roots : ?wrap_single:bool -> ?admit:(importer:Graded.Theory_name.t -> Graded.Theory_name.t -> (unit, string) result) ->
  (Graded.Theory_name.t -> (Graded.Source.t, string) result) -> Graded.Theory_name.t list ->
  Graded.Theory_name.t * (Graded.Theory_name.t -> (Graded.Source.t, string) result)
  * (importer:Graded.Theory_name.t -> Graded.Theory_name.t -> (unit, string) result) option
(** The one theory to load for the theories [names], so that a single load
    checks them all and shares their imports, with [read] and the library
    boundaries [admit] to load it with. With one theory, returns it directly
    unless [wrap_single] is set. Otherwise, creates a synthetic theory
    importing each requested theory, extends [read] to serve it, and lets it
    import across the boundaries, which no library's theory may: each
    requested theory is admitted as its own library's. The caller can omit
    the synthetic theory from its results. *)

type site_libraries = {
  collection : Graded_editor.Library.Collection.t;
      (** The root's library and every library on the library path, with
          the libraries each requires. *)
  roots : string list;  (** Their roots, the root's first. *)
  owners : Graded.Theory_name.t list;
      (** The theories that document the root's library and each library
          an entry of [--library-path] offers, from which every theory of
          it is reachable ({!Graded_editor.Library_wiring.owners}). *)
}
(** The libraries a documentation site spans. *)

val site_libraries : t -> site_libraries option
(** The libraries a documentation site of the root spans, when the root
    holds a library ({!Graded_editor.Library.Collection}). A site reads
    each theory from the library owning it and admits its imports as that
    library's own check does. Raises {!Usage} when the libraries cannot be
    gathered or resolved. *)

val setup : t -> setup
(** Open the root, raising {!Usage} when it cannot be, and build
    the foundation. An explicitly requested store that cannot be opened also
    raises; the implicit default store reports why on stderr and leaves
    artefacts off. Every mode but [cache] calls {!Graded.Kernel.Image.disable},
    so that no theorem in the process comes from an image. The store admits
    the signed images of the builders the configuration directory's
    [graded/trusted-builders] and [--trusted-builder] list, less those
    [graded/revoked-builders] revokes, and copies them from the shared stores
    [graded/shared-images] (one directory a line) and [--shared-images]
    name. A configured list or store that cannot be used is reported on
    stderr and not used; one the command line names raises {!Usage}. Without
    {!t.signed_images}, the store trusts no builder and reads no shared
    store, and the configuration directory's lists are not read.

    When the store reads images, or compares them with fresh checks
    ([--verify-images]), and the root holds a library, [setup] then fetches
    from {!t.remote_cache}, if any, the pack of each library the root's
    library requires, requirements first, under the key {!remote_key} gives
    ({!Graded.Theory_image.fetch_remote}). It says on stderr each pack
    fetched, each library the cache has no pack of, each pack refused and
    why, and that the cache is unreachable, after which it asks the cache
    nothing more; those libraries are then read from this machine's images
    or checked. *)

val remote_key : setup -> string -> string option
(** The key of the pack of the named library, one the setup resolved,
    in the remote cache ({!Graded.Theory_image.remote_key}): its sources,
    this build ({!Graded_build.Build_identity.digest}), and every library
    it requires, directly or not, by the digest of its sources. [None]
    without a store of images or a library. *)

val prover : Graded_editor.Library_lock.prover
(** This executable as a lock file records it: its release, kernel and
    build. *)

val lock : locked:bool -> setup -> unit
(** Record the libraries of a build in the current library's lock file
    ({!Graded_editor.Library_lock}), rewriting it only when its text would
    change; or, when [locked], require that the file exists and agrees with
    them, and write nothing. A root without a library has no lock. Raises
    {!Usage} when [locked] and the lock is missing, malformed or differs, or
    when [locked] is asked of a root that holds no library. A lock that
    cannot be written, as in a root the user cannot write, is reported on
    stderr and the command goes on. *)

val lock_libraries : locked:bool -> Graded_editor.Library.t -> unit
(** {!lock} for these resolved libraries, as a command that resolves them
    without a {!setup} records them. *)

val resolve_libraries : t -> Graded_editor.Library.t option
(** The root's library and those it requires, as {!setup} resolves them
    into {!setup.libraries}: [None] for a root holding no manifest. Raises
    {!Usage} when they do not resolve. *)

val verifier : ?whole:(Graded.Theory_name.t -> bool) -> ?results:bool -> ?exactness:bool -> setup -> Graded.Theory_loader.verifier option
(** The theory image session factory, {!Graded.Theory_image.verifier}. *)

val recorded : setup -> (Graded.Theory_name.t -> float option) option
(** How long theories' latest checks took, as the store of theory images
    records it ({!Graded.Theory_image.recorded_seconds}), for
    {!Graded.Theory_loader.create}'s [recorded]; nothing without a store. *)

val vouched : setup -> (Graded.Theory_name.t -> Graded.Source.t -> bool) option
(** Whether the theory images vouch for a theory's source
    ({!Graded.Theory_image.vouches}), if images are read. *)

val artefact_status : setup -> Graded_wire.Json.t
(** [graded_status.artefacts]: {!Graded.Theory_image.json}, or
    {!Graded.Theory_image.off_json} with no store. *)

val image_defects : setup -> int
(** The signed images that differed from fresh checks of the same theories,
    under [--verify-images] ({!Graded.Theory_image.comparisons}); a command
    that reports any fails. *)

val report_artefacts : setup -> unit
(** With a store, first {!Graded.Theory_image.drain}, so that a batch command
    writes its images before exiting. Then, on stderr, distinguish theories
    loaded from images from those checked from source, with hits, misses and
    writes, then the signed images copied from shared stores, each builder
    whose signed images were trusted, with its key and how many theories,
    and under [--verify-images] how many signed images were compared and
    each that differed, as a defect. Without a store, print nothing. *)

type workload =
  | Checking  (** Checking theories on several domains, as the checking frontends and engines do. *)
  | Routing  (** Relaying requests on the main domain, as an MCP bridge does. *)
  | Solving  (** Running a generated solver on the main domain, as [graded_cli smtlib] does. *)
(** What a process spends its time on, which chooses how its collector is set. *)

val collect_for : workload -> unit
(** Set the collector for [workload] from now on.
    - [Checking]: an 8M-word main nursery, 2M words for each domain spawned
      later, and a space overhead of 60.
    - [Routing]: 2M words for the main domain too.
    - [Solving]: the nursery and space overhead the runtime started with,
      for the main domain and those spawned later: its defaults, unless
      [OCAMLRUNPARAM] gave others. The SMT benchmarks run the generated
      engine at them.

    Idle pooled workers use smaller nurseries. An [s] or [o] setting in
    [OCAMLRUNPARAM] stands. A process that turns to checking, as a
    certifying [graded_cli smtlib] does after solving and an MCP bridge does
    when it serves research itself, calls this again before it checks. *)

val tune_runtime : workload:workload -> unit -> unit
(** Raise {!Usage} for a [GRADED_CORES] that is not a positive integer, or a
    [GRADED_MEMORY_LIMIT_MB] that is not a nonnegative integer, so that
    {!main} answers with the usage message and exit code 2. Install the
    host's memory measurements, {!Graded_host.Process_memory},
    and configure a process major-heap budget from [GRADED_MEMORY_LIMIT_MB]
    when it is set (zero sets none). Then {!collect_for} [workload]. A later
    [--memory-limit] overrides the budget. {!main} calls this first. *)

val failure : exn -> int * string
(** The exit status of a command that raised an exception, and the fragment
    that says why, lower case without a trailing full stop: {!Usage} (exit
    status 2); a refusal of the input, {!Graded.Refusal.Refused}, [Sys_error]
    or [Unix.Unix_error] (exit status 1); an exhausted resource as
    {!Graded.Control_exception.exhaustion} reports it, a budget, the stack
    or memory, with its message (exit status 4); and an interruption,
    [Sys.Break] or {!Graded.Control_exception.Cancelled}, as [interrupted]
    (exit status 130). A [Fun.Finally_raised] of a control exception, as when
    an interruption arrives during cleanup, is classified as that exception.
    Any other exception, {!Graded.Internal_error.Violated} among them, is a
    defect of the program, [internal error: …] with
    {!Graded.Internal_error.describe}'s text (exit status 3). *)

val report : program:string -> usage:string -> exn -> int
(** Report a failure on standard error as one line [program: fragment], as
    {!failure} classifies it, followed for a {!Usage} error by the [usage:]
    line, and return its exit status. A standard error that can no longer be
    written, as a pipe whose reader has gone, does not change the status. *)

val main : program:string -> workload:workload -> usage:string -> (unit -> int) -> 'a
(** Run a command-line tool for [workload] and exit with the code it
    returns, after {!tune_runtime}. A failure is reported as {!report} does,
    and the process exits with its status. [SIGUSR1], which asks a long run for a
    report ({!Heartbeat.watch}), is ignored outside the watches that answer
    it rather than ending the process. *)
