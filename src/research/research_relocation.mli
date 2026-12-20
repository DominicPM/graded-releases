(** Moving a private research declaration's names into a destination theory. *)

val relocate : anchor:Graded.Theory.t -> final:Graded.Theory.t -> destination:string -> string ->
  string * (string * string) list
(** [relocate ~anchor ~final ~destination text] renames, in [text], every
    canonical name that [final] introduced after [anchor] beneath the
    namespace of [anchor]'s theory, to the same name beneath [destination],
    and returns the text with each renaming made. A namespace prefix alone is
    not ownership evidence: imported declarations with that prefix keep their
    names. Only name tokens are rewritten, never comments, documentation,
    headings or literals. Rewriting a name is not proof transport: the result
    must be checked in its destination. *)
