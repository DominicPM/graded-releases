(** Working with comprehension types: the laws returned by the kernel's type
    definition principle, specialised to particular elements. *)

open Kernel

(** A comprehension type: the new type, its representation map, and its
    injectivity and range laws. *)
type t = private { ty : simple_type; rep : term; injective : thm; range : thm }

(** Declare a comprehension from a structured presentation. The kernel checks
    the predicate's closure and type; parameter order is retained exactly.
    Phantom parameters are realised conservatively using proved universal-truth
    guards, which are removed from the returned range theorem. No parameter
    inhabitance premise or new axiom is introduced. *)
val define : signature -> Subtype_spec.t -> signature * t

(** The same comprehension at an instance of its parameters, given as
    [(replacement, variable)] pairs.  The laws returned by the kernel speak
    at the declared parameters, and {!specialise} does not instantiate types, so
    an element at a particular type — an instance of a class, a record of
    fixed fields — needs the laws moved first.  The support of the
    replacements is joined, as everywhere. *)
val instantiate : (simple_type * type_variable) list -> t -> t

(** The comprehension a type constructor names in the signature, at its
    declared parameters, with the laws the kernel recorded. These are the laws
    {!define} returned, except that a phantom parameter's universal-truth
    guards remain in the range law. [None] for a constructor that is not a
    comprehension, or whose name the signature gives another identity. Every
    package built on comprehensions, such as datatypes and structures, also
    answers here; telling them apart is the caller's concern. *)
val declared : signature -> type_constructor symbol -> t option

(** {!declared} at the arguments of an applied type constructor. *)
val of_type : signature -> simple_type -> t option

(** [⊢ P c = (∃s. rep s = c)], with [P c] beta-reduced when the predicate
    is an abstraction and left as an application otherwise. *)
val range_at : t -> term -> thm

(** [⊢ ∀x y. rep x = c ∧ rep y = c ⇒ x = y]. *)
val unique_rep : t -> term -> thm

(** From a membership proof [⊢ P c] derive [⊢ ∃!s. rep s = c]. *)
val unique_element : t -> term -> thm -> thm

(** [⊢ P (rep x)] for a variable [x] of the comprehension type. *)
val member_rep : t -> term -> thm

(** [⊢ ∀a b. (rep a = rep b) = (a = b)]. *)
val rep_inj_eq : t -> thm

val restore : ty:simple_type -> rep:term -> injective:thm -> range:thm -> t
(** The comprehension with exactly these parts, as a theory image recorded
    one {!define} made. *)
