(** The library's subjects, the directories at the top of its theory tree,
    and a page for each listing its theories. *)

type t = {
  name : string;
  theories : Entity_index.theory list;
}
(** A subject: its directory's name and its theories, in name order. *)

val subjects : Entity_index.t -> roots:Graded.Theory_name.t list -> t list
(** The subjects of the indexed theories in name order, each theory in the
    subject its name begins with. The first root, whose documentation leads
    the front page, is in none, and a subject of it alone is left out. *)

val path : string -> string
(** The page of the subject with this name, such as [subjects/Algebra.html]. *)

val rows : t list -> Html.t
(** A list of subjects, each linked to its page with the numbers of its
    theories and results and the summary sentence of the theory that
    introduces it: its directory's umbrella, or its single theory. *)

val content : t -> Page_content.t
(** A subject's page, from the index's rows of its theories alone: the
    summary of the theory that introduces it, then its theories, each linked
    with the summary sentence of its documentation and the number of results
    it proves. Theories at the subject's top level come first; those of each
    directory within it follow under a heading of its own, in the outline,
    indented by their depth below it, up to three steps. *)
