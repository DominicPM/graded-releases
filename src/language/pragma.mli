(** Pragmas: directions to the checker about a declaration, written where
    its documentation may be, as [#\[allow(missing_documentation)\]]. A
    pragma is read only where a documentation block may start, before a
    theory's header, a command or a member, so a [#] in a term, as in
    [x # \[a, b\]] or [x ∈# \[a, b\]], is never one. Its [#] touches the
    [\[] after it.

    The only pragma is [allow], whose arguments name lints it silences for
    what follows it; the only lint is [missing_documentation]. *)

(** A lint a pragma may silence. *)
type lint = Missing_documentation

type t = { allowed : lint list; range : Source.range }
(** A pragma: the lints it allows, each once, and where it was written. *)

val starts : Lexer.token array -> int -> bool
(** Whether a pragma starts at the index: a [#] symbol that touches a [\[]
    after it. *)

val extent : Lexer.token array -> int -> int
(** The index after a pragma that {!starts} at the index: after the [\]]
    that closes its [\[], or the end of the tokens if none does. Only
    brackets nest, so a malformed pragma still has an extent, and
    {!read} reports what is wrong with it. *)

val read : Lexer.token array -> int -> (t * int, Diagnostic.t) result
(** Read the pragma that {!starts} at the index, and the index after it.
    A pragma other than [allow], a lint other than those of {!lint}, a
    repeated lint, and a malformed pragma are errors located at the fault. *)

val allows : lint -> t list -> t option
(** The pragma among those given that allows the lint, if any. *)

val spelling : lint -> string
(** A lint's name, as written in [allow(…)]. *)

val to_string : t -> string
(** The pragma as written, as [#\[allow(missing_documentation)\]]. *)
