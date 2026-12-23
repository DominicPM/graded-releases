(** Where declarations are named in checked documents, read from the
    occurrences checking resolved: those the documentation's lists of users
    are made from. Nothing here is found by spelling alone. A use written
    with notation belongs to the notation, whose literal it is, and not to
    the constant the notation stands for. *)

val target : Queries.t -> Queries.cursor -> Graded.Documentation.entity option
(** The declaration named under the cursor: by a use, by a notation literal,
    by a documentation link, or where it is introduced. [None] for a
    variable and for text checking resolved to no declaration. *)

type site = Query_result.site = { range : Graded.Source.range; introduces : bool }

val sites : Queries.t -> Graded.Source.t -> Graded.Documentation.entity -> site list
(** Where a view's document names the declaration, in source order and
    without repeats, in the coordinates of this current text of the document;
    a site in a region edited since the check is left out. *)

val definition : Queries.t -> Graded.Documentation.entity -> Graded.Source.range list
(** Where a declaration that no open document makes is written, as
    {!Queries.entity_definition} finds it, at its name where that is written. *)

type document = { source : Graded.Source.t; view : Queries.t }
(** An open document whose current text has been checked in full. *)

val renamed_at : document -> Queries.cursor -> (Graded.Documentation.entity * Graded.Source.range, string) result
(** The declaration under the cursor and the range of its last component,
    which a new name would replace; or, as a sentence, why it cannot be
    renamed. Only a constant, type, class or fact can be. *)

val declares : document -> Graded.Documentation.entity -> bool
(** Whether a command of the document declares it. *)

val rename : documents:document list -> closed:(Graded.Theory_name.t * Graded.Source.t) list ->
  Graded.Documentation.entity -> string -> (Graded.Diagnostic.edit list, string) result
(** The edits giving the declaration this new last component wherever
    [documents], which must include the one declaring it, name it or a member of it, such
    as [twice.def] of [twice], in their mathematics and in documentation
    links. Prose and code spans are left alone.

    A rename that could change what a theory means is refused, with a
    sentence saying what stands in its way: a name that is not an identifier
    of the same capitalisation, or is reserved; the new name already written
    in one of the documents; the old name written where checking recorded no
    occurrence, as in embedded OCaml or [hide]; a copy an interpretation made
    of the declaration; a name generated from the old one, such as a class's
    [rep_order]; and any of these names in a [closed] theory, whose
    occurrences are not known. *)
