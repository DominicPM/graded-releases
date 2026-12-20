(** The certified presentation of a container: its checked shape, contents
    and enabling, the proofs that certify it, and the terms that speak of its
    values.  Everything here is data and term construction; the laws proved
    about containers are in {!Container}. *)
type presentation = {
  parameter : Kernel.simple_type;
  value_type : Kernel.simple_type;
  shape_type : Kernel.simple_type;
  position_type : Kernel.simple_type;
  shape : Kernel.term;
  contents : Kernel.term;
  enabled : Kernel.term;
}
type prepared
type t = private {
  presentation : presentation;
  admissibility : Kernel.thm;
  representation : Kernel.thm;
}

val prepare : Kernel.signature -> presentation -> prepared

val obligations : prepared -> Kernel.term * Kernel.term

val certify : Kernel.signature -> prepared -> Kernel.thm -> Kernel.thm -> t
(** The first proof establishes the unique content at every enabled position.
    The second establishes unique realization of every admissible graph.
    Unenabled positions have no content, so empty element types need no defaults. *)

val admissible : presentation -> Kernel.term -> Kernel.term -> Kernel.term

val related : presentation -> Kernel.term -> Kernel.term -> Kernel.term -> Kernel.term
(** [related c relation left right]: equal shapes whose contents at matching
    positions are related. The relation may be heterogeneous: its second
    argument type is the element type of [right], whose shape and contents
    are those of the presentation at that element type. *)

val related_between : presentation -> presentation -> Kernel.term -> Kernel.term -> Kernel.term -> Kernel.term
(** [related_between source target relation left right] relates a value of
    [source] to a value of [target], whose presentation is supplied rather
    than instantiated. {!related} is the case of [source] at the element type
    of [right]. *)

val member : presentation -> Kernel.term -> Kernel.term -> Kernel.term
(** [member c x value] is [∃position. contents value position x]: [x] is
    stored at some position of [value]. A term constructor; no constant. *)

val every : presentation -> Kernel.term -> Kernel.term -> Kernel.term
(** [every c predicate value] is
    [∀position x. contents value position x ⇒ predicate x]: every stored
    value satisfies [predicate]. A term constructor; no constant. *)

val instantiate : (Kernel.simple_type * Kernel.type_variable) list -> t -> t

val at_element : presentation -> Kernel.simple_type -> presentation
(** The presentation at another element type. *)

(** {1 Generic certificates}

    Generic laws are proved once over opaque presentations and instantiated
    at each certified container. {!generic_certificate} and
    {!generic_target_certificate} are the only certificates made without
    proof: they exist only for the fixed presentations {!generic} and
    {!generic_target}, and their theorems keep the two obligations as
    hypotheses. Every other value of type {!t} comes from {!certify}, or is
    an {!instantiate} of such a value. *)

val generic : presentation
(** An opaque presentation over fresh type variables. *)

val generic_target : presentation
(** The opaque presentation at an independent element type: its own value
    type, shape and contents, sharing the shape and position types and the
    enabling predicate of {!generic}, as an instance at another element type
    does. *)

val generic_final : presentation
(** A third opaque presentation at its own element type, sharing the shape
    and position types and the enabling predicate of {!generic}, for laws
    over three element types. Its certificates are never assumed. *)

val generic_certificate : t
val generic_target_certificate : t
(** The certificates of {!generic} and {!generic_target}, as assumptions. *)
