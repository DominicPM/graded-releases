(** Compile a generated candidate together with a client program and run it.
    Each call works in a fresh private directory, removed afterwards, and fails
    when a compiler exits unsuccessfully or a tool is missing. The client's
    run is an assertion ({!Check.check}): the client's own assertions check
    what the generated code computed, and a client that exits unsuccessfully
    is a failure reported with its output. Compilers come from
    {!Native_compiler}; limits are on processor time, so a loaded machine
    cannot fail a run. *)

val rust : ?external_client:bool -> client:string -> Graded_codegen.Native.candidate -> unit
(** Compile the candidate's Rust source with [client] and run the result. The
    source is included at the client's crate root, so private and
    [pub(crate)] items keep their meanings; with [external_client] it is
    compiled as the library crate [generated] that the client uses. *)

val ocaml : ?support:(string * string * string) list -> client:string -> Graded_codegen.Native.candidate -> unit
(** Compile each [(unit_name, interface, implementation)] support module in
    order, then the candidate and [client] with its unit opened, and run it. *)

val formatted : (string * string) list -> unit
(** Assert that each [(file name, text)] is already laid out as ocamlformat's
    default profile lays it out, as the corpus gate checks generated units,
    a failure naming those that are not and giving the formatter's layout of
    the first. *)

val rust_formatted : string -> unit
(** Assert that the Rust text is already laid out as rustfmt lays it out in
    edition 2024, as the corpus gate checks generated crates, a failure
    giving the formatter's layout otherwise. *)

val exact_rust : ?preamble:string -> client:string -> Graded_codegen.Native.candidate -> unit
(** Compile and run with the shared exact-arithmetic crate, which the rule in
    [tests/rust_runtime] builds once. The preamble is placed before the
    generated source; [client] follows it. Debug assertions and overflow
    checks are on, so an arithmetic overflow fails the client. *)

val runtime_module : string -> string * string * string
(** The runtime's module of a unit name, such as [term_view], as a support
    module: its name, interface and implementation. *)

val exact_ocaml : ?support:(string * string * string) list -> ?observe:(string -> unit) -> client:string ->
  Graded_codegen.Native.candidate -> unit
(** Compile and run with the shared exact-arithmetic module, the scoped work
    control that it charges by operand size, and Zarith. Support modules are
    compiled in order; [observe] receives the client's output once it has
    succeeded, and not when it failed. *)
