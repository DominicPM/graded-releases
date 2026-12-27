(** One document snapshot with its lexical tokens, computed at most once.
    Editor queries on the same version share it instead of lexing again. *)

type t

val make : Graded.Source.t -> t

val source : t -> Graded.Source.t

val tokens : t -> Graded.Lexer.token array
(** The theory lexer's tokens, with headings and embedded OCaml. After a
    lexical error, only the tokens completed before it. Computed on first use
    and then retained ({!Graded.Shared_lazy}): domains may share a value and
    ask for its tokens at once. *)
