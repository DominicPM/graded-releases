(** A type-class presentation, before any logical declaration. Constructing
    this value declares nothing and proves nothing. *)

(** A superclass: its name, and the type [B α] its dictionary has at this
    class's parameter. The caller resolves that type, since only it knows
    which classes are in scope. *)
type superclass = { name : Ident.t; ty : Kernel.simple_type }

(** An operation of the class: its canonical name and the type it has at the
    class's parameter, before any dictionary argument is added. A method
    declared [le : α → α → prop] appears here with exactly that type; the
    constant the package declares is [C α → α → α → prop]. *)
type method_ = { name : Ident.t; ty : Kernel.simple_type }

(** A law, stated of the class's operations. *)
type law = { name : Ident.t; statement : Kernel.term }

type t = {
  name : Ident.t;
  parameter : string;
  superclasses : superclass list;
  methods : method_ list;
  laws : law list;
}
(** A class has one type parameter, named in [parameter]. It must declare at
    least one method or superclass, since a class with no operations has no
    bundle to carve. Names must be distinct, and so must the basenames under
    which the laws refer to them. An operation's type may mention no type
    variable other than the parameter: the operations record is declared over
    the parameter alone, and a second variable would silently make the class
    binary. The laws may be empty, in which case the class is the type of all
    bundles. *)

val operations : t -> (Ident.t * Kernel.simple_type) list
(** The class's operations, superclasses first: one field of the operations
    record for each, in this order. *)

val variables : t -> Kernel.term list
(** One variable per operation, named by that operation's basename. The laws
    are stated over exactly these: a method constant cannot exist until the
    class type does, and the class type is carved out by the laws, so the
    reader binds the names as variables and the package abstracts them again.
    A law's free variables must be among these. *)

val coherence_law : int -> Ident.t
(** The name of the [n]th coherence law the class package generates,
    counting from one: [coherence_n]. These names are reserved, so a
    generated law never clashes with one the class states. *)

val reserved : Ident.t -> bool
(** Whether a law name has the form the package reserves for the
    coherence laws it generates, [coherence_] followed by digits. *)

val check : t -> unit
(** Validate the presentation, refusing it with {!Refusal.Refused} and a legible message. The
    package calls this before declaring anything, so that a malformed class
    is reported in its own terms rather than through the record or
    comprehension principle that would otherwise reject it. *)
