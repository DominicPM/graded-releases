(** The library table: the Graded declarations the generated theories use.

    The generated grammar and automaton are stated with the library's
    generic interface of context-free grammars and LR automata. The
    generator names none of its declarations itself: each role it needs,
    such as the type of grammar symbols or the constructor of a shift
    action, is a row of a table, with the Graded name that plays it and the
    theories that own that name, comma separated (empty or absent for the
    prelude). A role may instead be played by a template, a text in which
    each [·] stands for one argument, in order, as [· × location]. A role
    missing from every table is an error. *)

(** Loaded tables, which also record the theories their uses need. *)
type t

(** The tables in some files, read in order. A malformed row, or a role that
    two rows give, fails with the file and line. *)
val load : string list -> t

(** [use table role] is the Graded name that plays [role], and records that the
    theory being written needs its owners. It fails with [Failure] when no
    table has a row for [role]. *)
val use : t -> string -> string

(** [apply table role arguments] is the template of [role] with its [·]
    replaced by [arguments], in order, and records its owners as {!use} does.
    It fails with [Failure] when the role is missing or the template has a
    different number of [·]. *)
val apply : t -> string -> string list -> string

(** The owners of the roles used since the table was loaded or last {!reset},
    in order of first use. *)
val owners : t -> string list

(** [used table role] is whether [role] has been used since the table was
    loaded or last {!reset}. *)
val used : t -> string -> bool

(** Forget the roles and owners recorded so far, before the next theory is written. *)
val reset : t -> unit
