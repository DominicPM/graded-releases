(** The unchecked assumptions every native candidate carries, shared by the
    backends so that each names the same trust boundary in the same words.

    Code generation checks the source side: each emitted definition's
    functional IR is related to its source equations by a kernel theorem, and
    each recursion by a checked receipt. Guarded corecursion has no such
    receipt: its guardedness is a syntactic check of the IR, and is assumed
    ({!corecursion}). What lies beyond the IR is assumed:
    the lowering of the IR to native syntax, the target compiler and runtime,
    the native call stack, callbacks supplied by the caller, and the external
    implementations that mappings select. These functions name each of
    them; a backend adds only what is particular to it. *)

val common : language:string -> string list
(** The assumptions of every candidate in [language] (such as ["Rust"]):
    the compiler and runtime conform to the selected profile; the lowering
    from the checked IR to native source is unverified; native recursion has
    the stack depth it needs; callbacks agree with the source functions they
    stand for; and the serialized bytes have no certificate. *)

val corecursion : Functional_program.t -> string list
(** The assumption that the program's corecursive constructions are
    productive, when it has any: the generator admits a construction that
    calls itself by a syntactic check of its IR that each call is only
    stored in the layer it builds ({!Functional_recursion.guard}), not by a
    checked theorem, so that forcing a layer computes no other layer of the
    same construction. Each such construction is named. *)

val mappings : Mapping.t -> string list
(** The external obligations of a mapping selection: each operation and
    representation contract, each natural model contract and each external
    codata contract, with a statement that their implementations are supplied
    separately whenever there is one. Oracles follow the operations under
    their own heading, "Oracles (no semantic contract)". *)

val header : world:Graded.World.t -> digest:string option -> string list
(** The lines of the comment that opens each generated source file: the
    world of its checked source, the digest of the checked definitions and
    laws it implements (see {!Source_semantics.digest}), and that the file is
    generated, uncertified and not to be edited, with where its assumptions are
    recorded: the [externalAssumptions] of its target in the package's
    manifest, or a [NAME.assumptions] file beside a committed export. Lines are short enough for
    both formatters' default width once commented. *)

val header_digest : string -> string option
(** [header_digest source] is the digest that the {!header} of a generated
    source file [source] records, the first lines of the file being read;
    [None] when the file records none. *)
