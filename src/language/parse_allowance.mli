(** How much one parse may build.

    A parse builds a chart of items: parser states, forest nodes and forest
    edges. Input that reads in few ways needs a bounded number for each
    token, and input that is ambiguous everywhere may need a number that
    grows with the cube of its length, so a parse is given a count of items
    to build and refuses the input that needs more. The count is of the
    work the input asks for, never of time or of the memory that happens to
    be free, so an input is read or refused alike on every run and every
    machine with the same setting. *)

type t
(** Items a parse may still build. It is spent as the parse goes, so
    attempts that share one share its bound. *)

val variable : string
(** [GRADED_PARSE_ITEMS], the environment variable that raises, or lowers,
    the items every parse may build: 1100000 where it is not set. *)

val setting : string
(** What {!variable} sets in this process, as an identity of the front end
    records it: the items, or why the setting is unusable. A whole record of
    a theory written under one setting is not installed under another, since
    the one may parse what the other refuses ({!Theory_image.create}). *)

val for_tokens : int -> t
(** The allowance of an input of this many tokens: what {!variable} says, or
    256 items for each token, up to {!Lexer.command_tokens} of them, where
    that is more. No input of more than a few hundred tokens has been seen
    to need more than 130 items a token, the most for deeply nested
    parentheses, so that whatever the lexer reads can be parsed unless it is
    ambiguous. Refuses with {!Refusal.Refused} a setting that is not a
    positive integer. *)

val of_items : int -> t
(** Exactly this many, at least one. *)

val spend : t -> bool
(** Spend one item, and whether there was one to spend. *)

val exhausted : t -> string
(** What a diagnostic says of an input that needed more: the limit, and how
    to raise it. *)
