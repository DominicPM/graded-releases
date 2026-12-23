(** The well-formedness of the OCaml intermediate form, checked once before it
    is serialised.

    The form is deliberately loose: locals, globals and literals are strings
    and a constructor's arity is not part of its type. Lowering keeps these
    invariants; this pass states them, so that a lowering defect is reported
    as a fault naming the definition, rather than as a failed assertion deep
    in the serialiser or as OCaml text that does not compile. *)

val faults : Ocaml_ir.compilation_unit list -> string list
(** Every violation in the units of a program, each naming the definition or datatype
    it is found in. A well-formed program has none:
    - every local an expression reads is bound by a parameter, a lambda, a
      tuple binding or a match branch around it;
    - a constructor is applied to, and a branch binds, as many values as its
      form takes, so that a tuple has the fields of its datatype, [Some] one,
      [None] none, a cons two and a record as many as its labels;
    - a [Stdlib] projection or negation is called with one operand;
    - an integer literal begins with a digit, after an optional [-], and
      continues with letters, digits and [_] only;
    - a datatype's form agrees with its constructors, as a list alias has a
      constructor of two fields and a record exactly one constructor with a
      field for each label. *)

val require : Ocaml_ir.program -> unit
(** Raise {!Graded.Internal_error.Violated} naming the faults unless there are
    none. A malformed form is a defect of lowering, not a refusal of the
    source. *)
