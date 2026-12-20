(** The initial theory of the kernel, rendered as Graded source for the drift test.

    [Logic/Graded/Declarations/Initial] transcribes by hand the declarations that
    [Kernel.Signature.initial] builds. This module reads the kernel's own tables, through its
    public interface only, and renders each declaration of the initial theory as the text of the
    corresponding constructor of [Logic.Graded.Declarations.Basic.declaration], with terms and
    types in raw constructors (no combinators or notation), so that a theory stating the
    equalities can be checked against the transcription by the Graded prover.

    Numbers are derived from the kernel, never fixed here: the constants, in the order in which
    the kernel declared them (the order of their stamps), and the type constructors other than
    [fun] and [prop], are numbered from [0] in two separate sequences; the foundation axioms are
    numbered in the order of {!axiom_names}. Kernel variable names are mapped to the numbers of
    [Logic.Graded.Declarations.Initial.Variables] by {!variable_numbers}. The rendering is
    deterministic. *)

open Graded

(** What a declaration of the initial theory claims about its grade. *)
type grade_claim =
  | Constructive  (** The declaration's support is the intuitionistic world, which [source] leaves implicit. *)
  | Stated  (** [source] states the theorem's grade, which the transcription must match. *)

(** A declaration of the initial theory. *)
type entry = {
  label : string;  (** A short name, such as ["axiom kreisel_putnam"], for diagnostics. *)
  source : string;  (** The Graded text of the declaration, a term of type [declaration world ε]. *)
  grade : World.t;  (** The grade the kernel records: the support of a symbol or an axiom's grade. *)
  claim : grade_claim;  (** What [source] asserts about {!grade}. *)
}

(** The foundation axioms in the order of the formalisation, which is the order of the kernel's
    declarations; the names of the kernel's axioms must be exactly these. *)
val axiom_names : string list

(** The numbers that Graded gives to the kernel's variable names: [p q r x y f n t step] are
    [0] to [8] and [zero one meet join complement filter u z] are [9] to [16]. *)
val variable_numbers : (string * int) list

(** The numbering of the symbols of a kernel signature: its constants and its type constructors other
    than [fun] and [prop], each in the order in which the kernel declared them, from [0]. *)
type naming

(** The numbering of a signature. *)
val naming : Kernel.signature -> naming

(** The number of a type constructor, by name. Fails if the signature has none. *)
val type_number : naming -> string -> int

(** The number of a constant, by name. Fails if the signature has none. *)
val constant_number : naming -> string -> int

(** The number Graded gives to a kernel type variable: [α] is [0] and [β] is [1]. *)
val type_variable_number : string -> int

(** A type as Graded constructor text: [Prop], [Function], [TypeVariable] (the kernel's [α] and [β] are [0]
    and [1]) and spines of [Apply] on [Constructor]. *)
val render_type : naming -> Kernel.simple_type -> string

(** A closed or open term as Graded constructor text ([app], [abstraction], [var], [declared]). Variable
    names are numbered by [variables], which defaults to {!variable_numbers}; the terms of one rendering must
    not give two names of one type the same number. *)
val render_term : ?variables:(string * int) list -> naming -> Kernel.term -> string

(** A world as Graded constructor text. *)
val render_world : World.t -> string

(** The declarations of [Kernel.Signature.initial], oldest first: the primitive equality, the
    nine definitions interleaved with the primitive type [nat] and its constants in the order of
    the kernel's declarations, and the thirteen foundation axioms. Fails, naming the problem,
    if the kernel's tables hold something the rendering has no form for (a variable name
    without a number, an axiom not in {!axiom_names}, a type constructor applied to the wrong
    number of arguments). *)
val entries : unit -> entry list

(** [theory_text ~name entries] is a Graded theory [name] that imports the initial theory's
    sources and states, for each entry [i], a lemma [drift_i_<label>] that the [i]th
    declaration of [initial_declarations] is the entry's source, and a lemma that the list has
    exactly as many declarations as there are entries. A failure of the prover to check a lemma
    therefore names the declaration that differs. *)
val theory_text : name:string -> entry list -> string
