(** The names packages derive from a datatype's constructors.

    Object-language names are lower snake case, while constructors are
    upper camel case. A name derived from a constructor, such as the
    eliminator's function [if_read_memory] for [ReadMemory] or the
    discriminator [is_read_memory], spells the constructor in lower snake
    case after a prefix, and is numbered when two constructors would spell
    the same name. *)

val snake_case : string -> string
(** [snake_case name] spells [name] in lower snake case: [ReadMemory] as
    [read_memory] and [Suc] as [suc]. An underscore is put before an
    upper-case letter that follows a lower-case letter or a digit, so that
    a run of capitals is one word: [ABC] and [Abc] are both [abc]. *)

val distinct : taken:string list -> string list -> string list
(** [distinct ~taken names] keeps, in order, each name wanted once and
    not in [taken], and numbers every other: a name several want, or one
    already taken, is numbered in each place it is wanted by the least
    number from 1 that spells no name taken, numbered before or kept
    elsewhere. Beside a name [abc1] wanted once, two wanting [abc] are
    [abc2] and [abc3]. The results are distinct from one another and from
    [taken]. *)

val prefixed : string -> string list -> string list
(** [prefixed prefix constructors] names each constructor, given by its
    basename, by [prefix] and its {!snake_case} spelling, numbered by
    {!distinct} where two coincide: [prefixed "is_" ["ABC"; "Abc"; "Leaf"]]
    is [["is_abc1"; "is_abc2"; "is_leaf"]]. *)
