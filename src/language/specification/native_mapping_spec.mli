(** Typed source requests; no representation authority exists until checked. *)
type request = {backend : string; containers : int list; origin : Source.range option}
(** A backend's storage request: the containers it may use, in strictly
    ascending order of bits. The request names candidates only; the chosen
    container and its narrowing follow from the logical width. *)

type width =
  | Bits of int
      (** A ground view's static logical width. *)
  | Term of Kernel.term
      (** A family's width, a natural number term over its class dictionaries. *)

type unsigned = {
  name : Ident.t;
  source_type : Kernel.simple_type;
  dictionaries : Kernel.term list;
      (** The class dictionaries of the source type's parameters, from a
          class context [C α ⇒ τ]; empty for a ground view. *)
  width : width;
  encode : Kernel.term;
  decode : Kernel.term;
  model : Ident.t;
  model_source : Source.range;
  evaluation : (Ident.t * Source.range) option;
      (** The fact giving finite evaluation of addition under the model, when
          declared. *)
  certificate : Ident.t;
  certificate_source : Source.range;
  requests : request list;
}
(** An unsigned bit-vector view: its maps, arithmetic model and certificate. *)

type datatype = {
  name : Ident.t;
  source_type : Kernel.simple_type;
  presentation : Native_datatype_spec.presentation;
      (** The constructors and laws as written, at the declared source type. *)
  laws : (Native_datatype_spec.operation * Ident.t * Source.range) list;
      (** A Boolean's connectives, or a list's scans, with the fact written
          for each, in declaration order. *)
  presentation_source : Source.range;
  targets : Native_datatype_spec.target list;
}
(** A datatype presented as a target's own type: the target's Boolean, option
    or tuple. The constructor correspondence is checked against the actual
    datatype declaration when the command is processed. *)

type natural = {
  name : Ident.t;
  source_type : Kernel.simple_type;
  laws : (Native_natural_spec.role * Ident.t * Source.range) list;
      (** Each role with the fact written for it, in declaration order. *)
  presentation_source : Source.range;
  targets : Native_datatype_spec.target list;
}
(** The natural numbers presented as a target's arbitrary-precision naturals,
    with the law facts that bind the operations implemented natively. *)

type recursion = {
  name : Ident.t;
  source_type : Kernel.simple_type;
  relation : Kernel.term;  (** The evaluation relation, at its declared scheme. *)
  laws : (Native_recursion_spec.role * Ident.t * Source.range) list;
      (** Each role with the fact written for it, in declaration order. *)
  presentation_source : Source.range;
}
(** The finite evaluation model of selected recursive definitions, stated over
    its computation datatype. The constructors and list type are read from the
    datatype declarations when the command is processed. *)

type array = {
  name : Ident.t;
  source_type : Kernel.simple_type;
  wrap : Kernel.term;  (** The array constructor wrapping a list, at its declared scheme. *)
  laws : (Native_array_spec.role * Ident.t * Source.range) list;
      (** Each role with the fact written for it, in declaration order. *)
  presentation_source : Source.range;
  targets : Native_datatype_spec.target list;
}
(** A single-constructor datatype over a list presented as a target's own
    growable array, with the law facts that bind the operations implemented
    natively. *)

type t = Unsigned of unsigned | Datatype of datatype | Natural of natural | Recursion of recursion | Array of array
(** A [native_mapping] declaration, chosen by its first clause. *)

val name : t -> Ident.t
