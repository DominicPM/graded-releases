(** Selectors and updates of the named fields of a datatype.

    A field of a constructor may be named, as [(left : α)] in
    [data interval α = Interval (left : α) (right : α)]. A named field must
    occur exactly once in every constructor, with one type, though at any
    position: selectors are total, so a field some constructor lacks is
    refused, and a partial accessor is a case expression instead. No
    element of any type is invented, so a field of an empty type is as good
    as any other.

    For a named field [x] of type [τ] at position [kᵢ] of constructor [Cᵢ]
    of the datatype [T], the selector [x : T → τ] and the update
    [with_x : τ → T → T], declared beside [T], are term definitions through
    the datatype's eliminator:
    [x t = T.case (λargs₁. a_k₁) … (λargsₙ. a_kₙ) t] and
    [with_x e t = T.case (λargs₁. C₁ args₁[k₁ := e]) … t]. Their equations
    at the constructors, [x (Cᵢ args) = a_kᵢ] and
    [with_x e (Cᵢ args) = Cᵢ args[kᵢ := e]], are derived from the
    eliminator's own by beta-reduction, at its grade, and join the
    simplifier.

    A selector of an update, [x_j (with_x_i e t)], an update of a field by
    its own selection, [with_x (x t) t], and an update of an update of the
    same field, [with_x e' (with_x e t)], are computed by simplification
    procedures where the simplifier meets one: the laws for each pair of
    fields are proved the first time they are needed rather than stored, as
    there would be the square of the fields of them. A structure's are
    derived from its eta law and its laws at the constructor, at the cost of
    a walk of the construction; another datatype's by cases on [t]. *)

open Kernel

(** A named field and its theorems. *)
type field = private {
  name : Ident.t;
  ty : simple_type;
  positions : int list;  (** Its position in each constructor, in declared order. *)
  select : term;  (** [x : T → τ]. *)
  update : term;  (** [with_x : τ → T → T]. *)
  simps : thm list;  (** [⊢ ∀args. x (Cᵢ args) = a_kᵢ], one for each constructor. *)
  update_simps : thm list;
      (** [⊢ ∀e args. with_x e (Cᵢ args) = Cᵢ args[kᵢ := e]], one for each
          constructor. *)
}

(** The named fields of a datatype, in order of first occurrence, with the
    eta law of a datatype of one constructor whose every field is named,
    [⊢ ∀t. C (x₁ t) … (xₙ t) = t], and every selector law in field order. *)
type t = private { fields : field list; eta : thm option; selectors : thm list }

val define : Environment.t -> scope:Namespace.t -> name:Ident.t -> Datatype.t -> names:Ident.t option list list -> t option
(** [define environment ~scope ~name datatype ~names] declares the selectors and
    updates of the named fields of the datatype [name], given the name of
    each argument of each constructor, registers them with the datatype
    and their equations and procedures with the simplifier, and returns
    them; [None] when no field is named. It fails, naming the field and
    the constructor, when a named field is missing from a constructor,
    named twice in one, or of two different types, which it shows in
    [scope]. A failure leaves the builder as it was. *)

val procedure :
  Environment.t -> datatype:Ident.t -> Environment.selection list -> eta:thm option -> field:int -> overwrite:bool ->
  Simp.simpset -> Conversion.conversion
(** The procedure {!define} registers for the field at the index of the
    named fields of the datatype registered under the name: a selector of an
    update, or with [overwrite] an update of that field by its own selection
    or of an update of that field, with the datatype's eta law if it has one
    ({!Environment.Field_selection}). Its laws are derived when it is first
    applied. *)
