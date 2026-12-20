(** The tagged declarations of a set of checked theories.

    A block of documentation tags what it documents, which may be several
    declarations: a function and its equations, or a datatype and its
    constructors' induction rules. Each block counts once, for the
    declaration its command is named by ({!Entity_index.primary}). *)

type item = {
  entity : Graded.Documentation.entity;  (** The declaration the block documents, or the theory itself. *)
  theory : Graded.Theory_name.t;  (** The theory that writes the block. *)
  tags : Graded.Documentation.tag list;
  line : int;  (** The one-based line of the block's first line on the theory's source page. *)
}

type t

val create : Tag_registry.t -> t
(** No tagged block yet. *)

val add : t -> Graded.Theory_name.t -> Graded.Theory_document.Presentation.t -> unit
(** Collect the tagged blocks a theory writes. The first theory added under
    a name is the one read, as {!Entity_index.declare} indexes it. Safe to
    call from several domains. *)

val build : Tag_registry.t -> (Graded.Theory_name.t * Graded.Theory_document.Presentation.t) list -> t
(** {!add} each theory. *)

val registry : t -> Tag_registry.t

val items : t -> item list
(** Every item, in theory-name order and, within a theory, in source
    order. *)

val written_in : t -> Graded.Theory_name.t -> item list
(** The items whose blocks the theory writes, in source order. *)

val tags : t -> Graded.Documentation.entity -> Graded.Documentation.tag list
(** The tags of the block that counts for the declaration; none for any other
    declaration, and none for one whose block is untagged. *)

val members : t -> Tag_registry.set -> item list
(** The items with a tag in the set. *)

val problems : t -> (item * Graded.Documentation.tag * Tag_registry.problem) list
(** Every tag the registry does not accept, in the order of {!items}. *)
