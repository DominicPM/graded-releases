(** The printing scopes of indexed theories, used for declaration cards
    when all pages have been written. Release them after the final cards. *)

type t

val create : unit -> t
(** No theory yet. *)

val add : t -> Graded.Theory_name.t -> Graded.Theory.t -> imports:Graded.Theory_name.t list -> unit
(** Capture a theory's printing scope and the names of its imports. The
    first scope added under a name is kept, matching {!Entity_index.declare}.
    Safe to call from several domains. *)

val theory : t -> Graded.Theory_name.t -> Graded.Theory.Presentation.t option
(** The printing scope of a named indexed theory. *)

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
