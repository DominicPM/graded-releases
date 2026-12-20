(** Compile embedded OCaml into an isolated executable. The host never links or
    evaluates user implementation code. *)
type module_ = {
  name : Graded.Ident.t;
  interface : Graded.Source.range;
  implementation : Graded.Source.range;
  visible : Graded.Ident.t list;
  scope : Graded.Namespace.t;
}

type binding = {
  name : Graded.Ident.t;
  module_name : Graded.Ident.t;
  value : string;
  origin : Graded.Source.range;
}

type command = Module of module_ | Method of binding

type quotation = private {
  id : int;
  stage : int;
  module_name : Graded.Ident.t;
  syntax : Graded.Ocaml_fragment.quotation;
}

type config = { compiler : string; includes : string list; archives : string list; dllpaths : string list }
(** Compiler search paths and ordered archives, with runtime search paths for
    shared native stubs required by those archives. *)

val development : ?compiler:string -> directory:string -> unit -> config
(** SDK paths beneath a Dune [src] build directory, compiled by [compiler]
    or, by default, by the compiler that built the SDK, whose path the
    build records in [sdk/ocamlc.path] there; [ocamlc] on [PATH] serves
    only where that record is missing. Installed layouts may supply their
    include directories and archives explicitly instead. *)

type artifact
(** A compiled worker executable in a directory this artifact owns. *)

val program : artifact -> string
(** The executable's path. Raises [Invalid_argument] once the artifact is
    closed. *)

val warnings : artifact -> Graded.Diagnostic.t list
(** The compiler's warnings about the embedded fragments, located in the
    theory source, as {!Ml_source.warnings} reports them. *)

val quotations : artifact -> quotation list
(** Resolve each stage's quotations in its declaration context before advancing
    the worker. Their references are fetched eagerly during module initialisation. *)

val close : artifact -> unit
(** Remove this artifact's owned compilation directory. Close its worker first. *)

val compile : ?cancelled:(unit -> bool) -> deadline:Deadline.t -> config ->
  command list -> (artifact, Graded.Diagnostic.t) result
(** Compile the source command sequence, pausing before every initializer and
    method registration. The host can interleave logical declarations and
    proof-method invocations without reinitialising private OCaml state.
    Interfaces restrict exports; binding values must have the worker's method
    type. User text may not spell an identifier beginning [graded_generated_]
    or [Graded_generated_], so the driver's connection, registry and generated
    modules are unreachable except through the documented worker API.
    Compilation has byte, command-count, time and output bounds. The deadline
    and cancellation also cover source generation and fragment scanning.
    Every failure is a diagnostic: a reserved identifier is
    [extension.reserved], a misplaced antiquotation [extension.antiquotation],
    a malformed one the scanner's [lex.antiquotation], and anything else,
    including a failure to create the compilation directory or an SDK archive
    that does not exist, [extension.compile]. Cancellation raises
    {!Process_run.Cancelled}, and an exception raised by [cancelled]
    propagates. Raises [Invalid_argument] for an empty command list. *)
