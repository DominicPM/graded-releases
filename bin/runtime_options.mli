(** Shared explicit paths and error reporting for batch checking and editor
    transport. *)
type t = {
  root : string;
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
  given : string list;  (** The options given on the command line, such as [--jobs], in order of name. *)
}

exception Usage of string
(** A command line that cannot be run, with a fragment saying why. *)

type setup = {
  workspace : Graded_editor.Workspace.t;
  base : Graded.Theory.t;  (** The foundation every theory is checked over. *)
  read : Graded.Theory_name.t -> (Graded.Source.t, string) result;
      (** The workspace's sources; a failure names the file by its path beneath the root. *)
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
    [--root] defaults to the current directory. The default SDK is the Dune
    [src] build directory beside these executables; an explicit path permits
    launching from another working directory. Return positional arguments.
    [--jobs] must be positive and defaults to the processor's cores,
    {!Graded.Domain_budget.cores}.
    [--ml-timeout] must be positive and finite; without it [ml_timeout] is
    [None], and embedded OCaml has {!Graded_host.Ml_document.backend}'s
    default time limit. With [research] (default false), also parse
    [--research-grace], positive and finite, for
    {!Graded_research.Research_service.create}'s [grace]; without it, or
    without [research], that field is [None].
    [--memory-limit MIB] sets a budget that stops a check reaching it; zero
    sets none, as does leaving it out.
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
    regardless of argument order. Long-lived research/editor
    processes do not accept it: their actual nominal identities stay shared.
    [argv] (default [Sys.argv]) is the command line, program name first.
    [usage] is the command synopsis without a [usage:] prefix. An unknown
    option raises {!Usage}. [common], when supplied, selects which shared
    options the command accepts and lists in its help. [--version] remains
    available; [extra] options are unaffected. *)

val reexported : (Graded.Theory_name.t -> (Graded.Source.t, string) result) -> Graded.Theory_name.t list -> string list
(** The theories [names] and what they re-export, transitively, by public
    imports read from their headers before anything is checked: a directory
    theory stands for its directory.  A theory that cannot be read or parsed
    re-exports nothing here; its load reports why. *)

val roots : ?wrap_single:bool -> (Graded.Theory_name.t -> (Graded.Source.t, string) result) -> Graded.Theory_name.t list ->
  Graded.Theory_name.t * (Graded.Theory_name.t -> (Graded.Source.t, string) result)
(** The one theory to load for the theories [names], so that a single load
    checks them all and shares their imports. With one theory, returns it
    directly unless [wrap_single] is set. Otherwise, creates a synthetic
    theory importing each requested theory and extends [read] to serve it.
    The caller can omit the synthetic theory from its results. *)

val setup : t -> setup
(** Open the root, raising [Invalid_argument] when it cannot be, and build
    the foundation. An explicitly requested store that cannot be opened also
    raises; the implicit default store reports why on stderr and leaves
    artefacts off. Every mode but [cache] calls {!Graded.Kernel.Image.disable},
    so that no theorem in the process comes from an image. *)

val verifier : ?whole:(Graded.Theory_name.t -> bool) -> ?results:bool -> setup -> Graded.Theory_loader.verifier option
(** The theory image session factory, {!Graded.Theory_image.verifier}. *)

val artefact_status : setup -> Graded_wire.Json.t
(** [graded_status.artefacts]: {!Graded.Theory_image.json}, or
    {!Graded.Theory_image.off_json} with no store. *)

val report_artefacts : setup -> unit
(** With a store, first {!Graded.Theory_image.drain}, so that a batch command
    writes its images before exiting. Then, on stderr, distinguish theories
    loaded from images from those checked from source, with hits, misses and
    writes. Without a store, print nothing. *)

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
(** Raise {!Usage} for a [GRADED_CORES] that is not a positive integer, so
    that {!main} answers with the usage message and exit code 2. Install the
    host's memory measurements, {!Graded_host.Process_memory},
    and configure a process major-heap budget from [GRADED_MEMORY_LIMIT_MB]
    when it is set (zero sets none). Then {!collect_for} [workload]. A later
    [--memory-limit] overrides the budget. {!main} calls this first. *)

val main : program:string -> workload:workload -> usage:string -> (unit -> int) -> 'a
(** Run a command-line tool for [workload] and exit with the code it
    returns, after {!tune_runtime}. Every expected
    failure is reported on standard error as one line [program: fragment],
    where the fragment is lower case without a trailing full stop: {!Usage}
    (followed by the [usage:] line, exit status 2); a refusal of the input,
    {!Graded.Refusal.Refused}, [Sys_error] or [Unix.Unix_error]
    (exit status 1); an exhausted resource
    as {!Graded.Control_exception.exhaustion} reports it, a budget, the
    stack or memory, with its message (exit status 4); and an interruption,
    [Sys.Break] or {!Graded.Control_exception.Cancelled}, as [interrupted]
    (exit status 130). Any other exception,
    {!Graded.Internal_error.Violated} among them, is a defect of the
    program, reported as [internal error: …] with
    {!Graded.Internal_error.describe}'s text and exit status 3. *)
