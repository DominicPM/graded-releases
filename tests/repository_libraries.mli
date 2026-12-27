(** The libraries of this repository, read as one source of theories by the
    tests that load theories from more than one of them.

    The repository's libraries are the mathematics library in
    [src/mathematics] and each library whose root is a directory of
    [src/libraries], gathered as one {!Graded_editor.Library.Collection}. A
    test reads every theory from the root of the library that owns it, so a
    theory keeps its name when it moves to another library, and the test
    needs no change. The tests do not apply the libraries' import
    boundaries: the commands that check a library do. *)

open Graded

val search : string -> string list
(** The library path of the repository whose root is given: the mathematics
    library's root and the directory of the other libraries' roots, as
    {!Graded_editor.Library.resolve} reads it. *)

val collection : string -> Graded_editor.Library.Collection.t
(** The libraries of the repository whose root is given. Raises [Failure]
    when they cannot be gathered. *)

val root : Theory_name.t -> string option
(** The root of the library owning this theory in the repository holding
    the tests' directory, beneath which the theory lies at the path its
    name gives; none when no library owns it. Raises [Failure] when the
    repository's libraries cannot be gathered. *)

val read : Theory_name.t -> (Source.t, string) result
(** A theory's disk source from the root of the library that owns it in
    the repository holding the tests' directory. A theory that no library
    owns is an [Error] naming it. *)
