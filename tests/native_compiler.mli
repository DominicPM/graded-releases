(** Native compilers for the tests that compile and run generated code,
    selected through the same compatibility profiles and toolchain drivers as
    [--validate].

    A test compiling generated code must obtain its compiler here rather than
    naming [ocamlc] or [rustc] directly, so a host compiler below a profile's
    minimum fails the test instead of silently compiling the candidate.
    [GRADED_OCAMLC] and [GRADED_RUSTC] override the configured command; the
    override is probed in the same way. A compatible probe is a toolchain
    observation only, never source or native certification. A missing tool
    fails the test with a message naming what needs it. *)

val ocaml : unit -> string
(** The probed [ocamlc] invocation compatible with [Compatibility.ocaml]. *)

val ocaml_native : unit -> string
(** The [ocamlopt] beside the probed [ocamlc], so both compilers come from one
    installation and share its checked version. *)

val rust : unit -> string
(** The probed [rustc] invocation compatible with [Compatibility.rust]. *)

val cargo : unit -> string
(** The [cargo] that builds the exact-arithmetic Rust runtime, after checking
    it runs. *)

val zarith : unit -> string
(** The directory of Zarith's compiled OCaml library, as [ocamlfind] finds it. *)

val ocamlformat : unit -> string
(** The [ocamlformat] whose default profile lays generated OCaml out, after
    checking it runs. *)

val rustfmt : unit -> string
(** The [rustfmt] whose default configuration lays generated Rust out, after
    checking it runs. *)
