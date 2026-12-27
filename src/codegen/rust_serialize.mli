(** Rust source and its companion documentation from a lowered program.

    Each generated file is laid out as [rustfmt --edition 2024] lays it out,
    through {!Pretty}, and spells every external path as briefly as its module
    allows ({!Target_path}). A file declaring a recursive datatype gets the
    crate-root link module whose [Link] holds the values of its recursive
    fields. Documentation references resolve through the linker, a source
    constructor naming its target spelling. *)

val serialize : ?control:Graded.Search_control.t -> ?on_event:(Functional_native.event -> unit) ->
  Rust_backend.settings -> linker:Doc_ir.linker -> Rust_ir.program -> (Native.candidate, Problem.t list) result
(** The candidate's source files, its companion document, its notices and its
    external assumptions, in the order of the program's declarations. A program
    that {!Rust_check} finds malformed is refused instead, and each source
    declaration whose generated function is malformed is reported to
    [on_event] as failed with its faults. *)
