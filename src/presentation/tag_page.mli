(** The page of a tag set: every declaration tagged in the list, grouped by
    the area its theory is in (the first component of the theory's name),
    each with its signature, grade, a link to the declaration and one to its
    source line. *)

type row = {
  head : Html.t;  (** Its kind, linked name and grades. *)
  body : Html.t;  (** Its actions, statement as written and elaboration. *)
}
(** A tagged declaration's entry, apart from the badges of the set whose
    page lists it. *)

val row : Entity_card.t -> Tag_index.item -> row
(** The entry of an item the cards' theory writes, made in that theory's
    job, while its signatures are printed. *)

val content : Tag_index.t -> (Tag_index.item -> row) -> Tag_registry.set -> Page_content.t
(** Pure page content, written to {!Tag_registry.page} after the shared frame
    is added, with each member's entry. *)
