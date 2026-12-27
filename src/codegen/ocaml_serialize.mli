(** OCaml source, interfaces and companion documentation from a lowered
    program.

    Each implementation and interface is laid out as ocamlformat's default
    profile lays it out, through {!Pretty}, and spells every external path as
    briefly as its scope allows ({!Target_path}). Modules nest by placement;
    a module that a namespace cycle needs early is printed in parts, and a
    top-level module hidden by a nested one of the same name is reached
    through an alias. A unit opens with the support modules the program uses:
    the work hook's ({!Ocaml_step}), the arrays' ({!Ocaml_array}) and the
    hybrid naturals' ({!Ocaml_natural}). A selected term codec ends a single
    unit with its [Term_codec] functor. Documentation references resolve
    through the linker, a source constructor naming its target spelling. *)

val serialize : ?control:Graded.Search_control.t -> ?on_event:(Functional_native.event -> unit) ->
  Ocaml_backend.settings -> linker:Doc_ir.linker -> Ocaml_ir.program -> (Native.candidate, Problem.t list) result
(** The candidate's units, their interfaces, its companion document, its
    notices and its external assumptions. A malformed program is a defect of
    lowering ({!Ocaml_check.require}), not a refusal, so no event is
    reported. *)
