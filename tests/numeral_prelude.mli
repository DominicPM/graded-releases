(** A minimal synthetic prelude for tests over a bare foundation.

    An enumeration numbers its constructors by the natural numerals, which
    exist only where the prelude's numerals and the instances of [zero],
    [one] and [plus] at [ℕ] do. A test that declares an enumeration without
    loading the library imports this prelude instead, laid out as the
    library's is: [Prelude.Num] with the binary digits, [Prelude.Operations]
    with the three classes, the literals [0] and [1], [+], and [numeral]
    and its notation, and [Prelude.Addition] with the three instances at
    [ℕ], whose addition is a recursive method, and the simplification rules
    [(0 : ℕ) = Zero] and [(1 : ℕ) = Suc Zero]. Its names are the prelude's,
    the vocabulary the prover binds; nothing else of the library is
    there. *)

open Graded

val load : Theory.t -> Theory.t
(** [load foundation] checks the synthetic prelude over [foundation] and
    returns its umbrella [Prelude.Prelude], to import. *)

val checker : Theory.t -> (string * string) list -> string -> Theory.t
(** [checker foundation theories] checks, by name, a theory of [theories],
    named texts, over [foundation], with the synthetic prelude as the
    prelude they import and open without naming. The theories one call
    checks are not checked again by a later one. *)

val check : Theory.t -> string -> string -> Theory.t
(** [check foundation name text] checks the one theory [name], given by
    [text], as {!checker} does. *)

val over : Theory.t -> Theory.t
(** [over base] is a theory over [base] importing the synthetic prelude
    checked over [base], as the parent of a theory a test checks. *)

val fresh : unit -> Theory.t
(** [over] a fresh bootstrap's foundation. *)

val read : (Theory_name.t -> (Source.t, string) result) -> Theory_name.t -> (Source.t, string) result
(** [read otherwise] reads a synthetic prelude theory by its name, and any
    other theory by [otherwise], for a loader whose theories then import
    the synthetic prelude without naming it. *)

val source : string -> string option
(** The text of a synthetic prelude theory, by its name, for a test that
    reads theories through its own loader. *)
