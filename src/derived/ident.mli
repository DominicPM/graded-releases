(** Hierarchical logical identifiers, including declaration members such as
    [List.list.induct]. Each component is an identifier. Namespace operations
    separately require uppercase structure components; declaration members
    can be lowercase. Kernel names use the canonical dotted spelling. Names
    are read from sources, so every check raises {!Refusal.Refused} on an
    invalid one. *)
type t

val subscript : string -> int -> bool
(** Whether a subscript digit [₀] to [₉] (U+2080 to U+2089) starts at the
    byte index. Subscript digits continue an identifier, as [N₁] and [x₀]
    do, but never begin one. *)

val mark : string -> int -> int
(** The byte length of the combining mark that starts at the byte index, or
    [0] where none does. The marks are those of the general-purpose blocks
    U+0300 to U+036F, U+1AB0 to U+1AFF, U+1DC0 to U+1DFF, U+20D0 to U+20FF
    and U+FE20 to U+FE2F, as the circumflex of [R̂] and the bar of [x̄]. A
    mark belongs to the character before it, so it continues an identifier
    but never begins one. *)

val valid : string -> bool
(** Whether a string is one identifier: a letter or [_], then letters,
    digits, subscript digits, [_], ['] and combining marks ([x], [N₁],
    [x1'], [le_refl], [x̄]). *)

val word : string -> bool
(** Whether every character is one that can continue an identifier, and the
    first is not a combining mark, which belongs to a character before it. *)

val make : string list -> t
(** Construct a nonempty path, checking every component. *)

val of_string : string -> t
(** Read a dotted path. Invalid or empty components are rejected. *)

val of_string_opt : string -> t option
(** {!of_string}, with [None] for a string that is no dotted path, as the
    kernel name of a symbolic constant such as [!] is not. *)

val equal : t -> t -> bool

val compare : t -> t -> int
(** Component by component, each by {!String.compare}; a path before any path
    it is a proper prefix of. *)

val components : t -> string list

val to_string : t -> string

val compare_spelling : t -> t -> int
(** [String.compare (to_string a) (to_string b)], without writing either. *)

val basename : t -> string

val short_spelling : string -> string
(** The last component of a dotted name, or the string itself when it is no
    dotted path. *)

val sibling : t -> string -> t
(** A name beside this one, in the same namespace. Generated constants cannot
    be members of the declaration they belong to: a dotted name is one token
    only while every component before the dot begins with a capital, so
    [Geometry.point.mk] would not lex, and a constant nobody can write is a
    constant nobody can use. Hence [Geometry.mk_point] beside
    [Geometry.point], exactly as an ordinary definition is named. *)

val qualify : t -> t -> t
(** Append a relative identifier to a namespace path. *)

val qualified : t -> t -> (t, string) result
(** {!qualify}, with the reason as a value when the path is no namespace. *)

val namespace : t -> t
(** Check that every component can name a namespace. *)

val block_namespace : t -> t
(** Check that a [namespace … where] block can be opened at this path:
    every component but the last can name a namespace, and the last may
    also be lowercase, the namespace of a type such as [tree], whose
    derived names [tree.case] and [tree.size] already live there. Whether
    such a type is declared is the theory's to check. *)
