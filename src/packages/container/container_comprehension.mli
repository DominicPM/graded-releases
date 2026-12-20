(** Comprehension containers: a comprehension of a certified container's
    value type, closed under the container's map, is itself a container.

    The comprehension [T β = {v : H β | P v}] of a host container [H] in the
    live parameter [β] keeps the host's positions and stored values, read
    through the representation. Its shapes are the comprehension at the
    unit type: the shape of [v] is the unique [u : T unit] whose
    representation is [map (λx. unit) (rep v)], the host value with every
    stored value erased. That is the only honest choice: a host shape that
    no member of the comprehension has cannot be realised, so the shapes
    are cut down exactly as the values are.

    Everything rests on one obligation, the invariance of the predicate
    under the host's map, [⊢ ∀f v. P (map f v) = P v]: a host value whose
    erasure lies in the comprehension lies in it itself, so every admissible
    graph is realised by a member of the comprehension, by the host's
    realisation and the comprehension's unique elements. No element of any
    type is invented. The certificate's grade joins the invariance proof's
    with the host certificate's. *)

open Kernel

type t = private {
  container : Container.t;
      (** The comprehension's certificate, in the host's live parameter. *)
  host : Container.t;
  host_map : Container_map.t;
  subtype : Subtype.t;
  erased_subtype : Subtype.t;  (** The comprehension at the unit type, its shapes. *)
  erasing : term;  (** [map (λx. unit)], erasing a host value's stored values. *)
  erasing_shape : thm;  (** [⊢ ∀value. shape (erasing value) = shape value]. *)
  shape_law : thm;
      (** [⊢ ∀value. rep (shape value) = map (λx. unit) (rep value)], the
          specification of the shape constant, with [rep] the
          comprehension's at the unit type. *)
  erase : thm;
      (** [⊢ ∀value other. shape value = shape other ⇒ map (λx. unit) value
          = other], for a host value and a host value at the unit type:
          erasing the stored values leaves only the shape. *)
}

val invariance : Subtype.t -> map:term -> term
(** [invariance subtype ~map] states the obligation of {!make} for a map
    [(β → γ) → H β → H γ] of the host, beta-normal:
    [∀f value. P (map f value) = P value], with [P] the comprehension's
    predicate at each type as {!Subtype.range_at} states it. *)

val make :
  Environment.t -> name:Ident.t -> unit:term -> unit_unique:thm -> host:Container.t -> host_map:Container_map.t ->
  Subtype.t -> invariance:thm -> t
(** [make environment ~name ~unit ~unit_unique ~host ~host_map subtype
    ~invariance] certifies the comprehension [subtype] of the host's value
    type as a container in the host's parameter. [unit] is the unit type's
    element and [unit_unique] its law [⊢ ∀x. x = unit]; [invariance] is
    [⊢ ∀f value. P (map f value) = P value] for the host's map, up to beta
    conversion, at the map's target type. The shape constant is declared
    as [name]; failure rolls back. *)

val map_computation : t -> mapping:term -> law:thm -> thm
(** [map_computation c ~mapping ~law] proves the computation law of
    {!Container_map.certify} for an operation [mapping] on the
    comprehension, from [law : ⊢ ∀f value. rep (mapping f value) = map f
    (rep value)], with [mapping]'s target type the host map's. *)

val related_preserves : t -> thm
(** [⊢ ∀R left right. Container.related host R (rep left) (rep right) ⇒
    Container.related c R left right]: related representations relate their
    elements of the comprehension. *)
