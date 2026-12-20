(** Structures, derived by conservative extension.

    This is the record construction of {!Type_class}, which bundles the
    operations of a class into one dictionary. The [structure] command of a
    theory declares a record through {!Datatype} instead, with the same
    comprehension of the fields' tuple and the same published laws, so that
    a record has a datatype's case analysis, selectors and derivations.

    A structure bundles several values into one, with a named selector for each
    field.  It is built as the comprehension type of its fields' product
    under the predicate [⊤], so the representation map is a bijection and the
    structure is a genuine new type, distinct from its product and from any
    other structure with the same fields.  The constructor is then introduced by
    unique specification, exactly as {!Product_representation} introduces
    pairing, and the selectors and updates are term definitions.

    The constructor also has a checked single-constructor matching
    interface, derived from the selectors and reconstruction law.  Its
    generated [case_<name>] eliminator supports nested constructor patterns
    and case expressions, with a result type independent of the fields.

    Nothing is added to the kernel, and nothing here calls a kernel
    declaration principle: a structure is a comprehension, a unique
    specification and some definitions, so it is a conservative extension at
    the joined support of its field types — grade [I] for constructive
    fields, whether or not any field type is empty.  A structure over an empty
    field type is itself empty, and no inhabitance is assumed anywhere.

    Two deliberate omissions.  A structure is **not recursive**: a field may not
    mention the structure being declared, and {!Datatype} remains the way to tie
    a knot.  And there is no structure *extension* in Isabelle's sense, so no
    trailing parameter and no polymorphism over an extension; a structure
    that must contain another simply gives it a field.

    No update notation is generated, and that is forced rather than chosen.
    The literals of a mixfix declaration are excluded from the class of
    ordinary names, so writing a field's name into notation would make that
    name unusable as a variable in every theory.  Updates are therefore the
    plain constants below, and a user who wants bracket syntax for one
    particular structure can declare it by hand and pay that price knowingly. *)

open Kernel

(** {1 Structures} *)

(** A declared field: its canonical name, the type of its contents, its
    selector and, when the structure has updates, its update function. *)
type field = private { name : Ident.t; ty : simple_type; select : term; update : term option }

(** A structure and its theorems.  The structure is private so that its metadata
    and theorems cannot be assembled inconsistently by callers. *)
type t = private {
  name : Ident.t;
  ty : simple_type;  (** The type, applied to its parameters. *)
  rep : term;  (** The representation map into the fields' product. *)
  construct : term;  (** The constructor, taking the fields in declared order. *)
  fields : field list;  (** The fields, in declared order. *)
  simps : thm list;
      (** [⊢ ∀fields. select_i (construct fields) = field_i], one per field. *)
  eta : thm;  (** [⊢ ∀p. construct (select_1 p) ... (select_k p) = p]. *)
  injective : thm;
      (** [⊢ ∀fields fields'. (construct fields = construct fields')
          = (field_1 = field_1' ∧ ...)]. *)
  cases : thm;  (** [⊢ ∀p. ∃fields. p = construct fields]. *)
}

val restore_field : name:Ident.t -> ty:simple_type -> select:term -> update:term option -> field
(** The field with exactly these parts, as a theory image recorded one. *)

val restore : name:Ident.t -> ty:simple_type -> rep:term -> construct:term -> fields:field list -> simps:thm list ->
  eta:thm -> injective:thm -> cases:thm -> t
(** The structure with exactly these parts, as a theory image recorded one
    the package declared. *)

val procedure :
  construct:term -> Environment.selection list -> field:int -> overwrite:bool -> Simp.simpset -> Conversion.conversion
(** The procedure a structure built by [construct] registers for the field
    at the index: a selector of an update, or with [overwrite] an update of
    an update of that field, from each field's law at the construction and
    its update's definition ({!Environment.Structure_selection}). *)

(** The selector of a named field. *)
val select : t -> Ident.t -> term

(** {1 Declaration} *)

(** A structure package specialised to the tuples of an explicitly
    constructed product theory.  Declarations are transactional: a failure restores the kernel
    signature, and every generated name is checked before the first
    declaration is made.

    A selector of an update, [select_j (update_i e p)], is computed by a
    simplification procedure for each selector, which derives [e] when [i]
    and [j] agree and [select_j p] otherwise where the simplifier meets
    one, as Isabelle's record package does; stored, those laws would number
    the square of the fields.  With [~updates:false] no update is declared,
    and so no [with_] constant and no procedure: what a structure built
    only to bundle values, such as a class's operations, never uses. *)
module type Package = sig
  val define_structure : Environment.t -> ?updates:bool -> Structure_spec.t -> t
end

module Make (_ : Tuple.S) : Package
