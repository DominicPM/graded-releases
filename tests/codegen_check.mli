(** Helpers for the tests of the code generator, kept apart from {!Check} so
    that the tests that do not exercise the code generator do not link it. *)

(** The value of a successful step of the code generator, or its problems,
    one per line, as a failure. *)
val chosen : ('a, Graded_codegen.Problem.t list) result -> 'a
