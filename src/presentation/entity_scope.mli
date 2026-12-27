(** The printing scopes of the theories a declaration card may be displayed
    in, used for the cards written when all pages have been written.

    A scope keeps the theory's whole fact table, so keeping every theory's
    would hold a library's worth of theorems until the site was finished.
    Only the theories a card can be displayed in are kept: a theory in the
    prelude namespace or importing no indexed theory, one declaring an
    interpretation, one holding a fact, definition or bundle that an
    interpretation transported and no import holds, and the first theory by
    name. The cards of what no theory owns are displayed in one of these, or
    in a theory that cited them ({!Entity_card.cite}). Release the scopes
    after the final cards.

    A kept scope outside the prelude namespace holds, of the theory's facts,
    only the copies it may display: those of an interpretation the theory
    declares and those it holds although no import does, or every copy it
    holds where it imports no indexed theory. A copy held through an import
    is displayed in a theory beneath. *)

type t

val create : unit -> t
(** No theory yet. *)

val add : t -> Entity_index.t -> Graded.Theory_name.t -> Graded.Theory.t -> imports:Graded.Theory_name.t list -> unit
(** Record a theory and the names of its imports, and keep its printing
    scope if a card may be displayed in it. The theory must be indexed
    first, with the theories it imports already added. The first scope added
    under a name is kept, matching {!Entity_index.declare}. Safe to call from
    several domains. *)

val theory : t -> Graded.Theory_name.t -> Graded.Theory.Presentation.t option
(** The printing scope of a named theory, if it was kept. *)

val first : t -> Graded.Theory.Presentation.t option
(** The scope of the first theory by name added so far. *)

val home : t -> Entity_index.t -> Graded.Documentation.entity -> Graded.Theory.Presentation.t option
(** The theory in whose scope a declaration is displayed. What an
    interpretation transported is displayed in the interpretation's theory
    where that has it, and otherwise in the theory where the copy was made:
    one that has it although none of its imports does, the first by name
    should several have made it. Since every theory importing one that has
    the copy has it too, this is the same theory in any site that
    publishes the declaration, however many theories that import it the
    site adds. *)

val release : t -> unit
(** Drop every printing scope retained by this table. No later lookup may use the
    value. *)
