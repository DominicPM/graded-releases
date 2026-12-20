(** Coinductive source types and their observations, found through the
    codata registry of a theory by kernel identity, never by name. *)

type kind =
  | Value  (** An observation of a field, such as a stream's head. *)
  | Recursive
      (** An observation of a whole value of the same codata type, after its
          indices, such as a stream's tail or a tree's indexed child. *)
  | Nested
      (** An observation of a layer that holds values of the same codata type
          inside another type, such as a lazy list's step or a rose tree's list
          of children. *)

type observation = private {
  constant : Graded.Kernel.term;  (** The observation, at this instance. *)
  name : string;  (** Its declared basename, a presentation hint only. *)
  position : int;  (** Its position among the type's observations. *)
  indices : Graded.Kernel.simple_type list;
      (** The argument types after the observed value; empty for a field. *)
  result : Graded.Kernel.simple_type;  (** The type observed after the indices. *)
  kind : kind;
}

type t = private {
  ty : Graded.Kernel.simple_type;  (** The instance, such as [stream ℕ]. *)
  observations : observation list;  (** In declaration order. *)
  unfold : Graded.Kernel.term;  (** The corecursor at this instance. *)
  unfold_simps : Graded.Kernel.thm list;
      (** Its computation law under each observation, at this instance. *)
  coinduct : Graded.Kernel.thm;  (** The coinduction principle, at this instance. *)
  state_ty : Graded.Kernel.simple_type;
  layer_ty : Graded.Kernel.simple_type;
      (** The corecursor's schematic state and layer types. *)
}

val declared : Graded.Theory.t -> Graded.Kernel.simple_type -> t option
(** The registered declaration of the codata type that names a type, at its
    declared parameters, whatever that type's arguments. *)

val find : Graded.Theory.t -> Graded.Kernel.simple_type -> t option
(** The registered codata type at an exact instance. *)

val observation : Graded.Theory.t -> Graded.Kernel.term -> (t * observation) option
(** The codata instance and observation that a constant is, by its identity
    in the registry, at the constant's own type. *)

val observe : Graded.Theory.t -> Graded.Kernel.term ->
  (t * observation * Graded.Kernel.term * Graded.Kernel.term list) option
(** An observation applied to exactly its value and indices: the instance,
    the observation, the observed value and the index arguments. A partial
    application, or one with further arguments, is not an observation call;
    the further arguments apply to a saturated call within it. *)

val mapping : Graded.Theory.t -> Graded.Kernel.term -> Graded.Kernel.thm list option
(** The checked equations of the map that the codata package builds for a
    nested observation's layer, or for one of its components, such as a lazy
    list's layer map, when a constant is that map: one equation for each
    constructor of the layer, at the constant's own type. They present the
    map as an ordinary function by cases on the layer. *)
