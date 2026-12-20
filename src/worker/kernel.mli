(** Typed references to objects in the kernel service. These types contain no
    OCaml kernel representation, even for theorems. Forging a client-side value
    cannot bypass the service's reference and inference checks. *)

(** A type held by the service, named by a reference. *)
type simple_type

(** A term held by the service, named by a reference. *)
type term

(** A theorem held by the service, named by a reference. *)
type thm

(** The reference the service knows a type by. *)
val type_reference : simple_type -> Graded.Kernel_request.reference

(** The reference the service knows a term by. *)
val term_reference : term -> Graded.Kernel_request.reference

(** The reference the service knows a theorem by. *)
val theorem_reference : thm -> Graded.Kernel_request.reference

(** {1 Imports}

    Imports perform a remote kind check and are used for context
    antiquotations; a reference of another kind raises {!Connection.Error}. *)

(** The type a reference names. *)
val import_type : Connection.t -> Graded.Kernel_request.reference -> simple_type

(** The term a reference names. *)
val import_term : Connection.t -> Graded.Kernel_request.reference -> term

(** The theorem a reference names. *)
val import_theorem : Connection.t -> Graded.Kernel_request.reference -> thm

(** {1 Syntax}

    Each call is one round trip, checked by the service as the kernel checks
    the corresponding constructor; a refusal raises {!Connection.Error}. *)

(** A type variable. *)
val make_type_variable : Connection.t -> string -> simple_type

(** A declared type constructor applied to its arguments. *)
val make_type : Connection.t -> Graded.Ident.t -> simple_type list -> simple_type

(** A variable of the given name and type. *)
val make_variable : Connection.t -> string -> simple_type -> term

(** A declared constant at the instance of its generic type given by a
    substitution for its type variables. *)
val make_constant : Connection.t -> Graded.Kernel_request.constant_name -> (simple_type * simple_type) list -> term

(** An application of a function to an argument of its domain type. *)
val make_application : Connection.t -> term -> term -> term

(** [make_abstraction connection x body] abstracts the variable [x] in
    [body]. *)
val make_abstraction : Connection.t -> term -> term -> term

(** {1 Primitive rules}

    The kernel's primitive rules, applied by the service, with the arguments
    and results of {!Graded.Kernel}'s rules of the same names. A rule the
    kernel refuses raises {!Connection.Error}. *)

(** [reflexivity connection ctx t] is [ctx; ⊢ t = t]. *)
val reflexivity : Connection.t -> term list -> term -> thm

(** From [l = m] and [m = r] derive [l = r]. *)
val transitivity : Connection.t -> thm -> thm -> thm

(** From [f = g] and [x = y] derive [f x = g y]. *)
val application_congruence : Connection.t -> thm -> thm -> thm

(** [abstraction_congruence connection x th]: from [l = r] derive
    [(λx. l) = (λx. r)], removing [x] from the context. *)
val abstraction_congruence : Connection.t -> term -> thm -> thm

(** [beta connection ctx ((λx. b) x)] is [ctx; ⊢ (λx. b) x = b]. *)
val beta : Connection.t -> term list -> term -> thm

(** [assume connection ctx p] is [ctx; {p} ⊢ p]. *)
val assume : Connection.t -> term list -> term -> thm

(** From [l = r] and [l] derive [r]. *)
val equality_modus_ponens : Connection.t -> thm -> thm -> thm

(** From [Γ₁ ⊢ p] and [Γ₂ ⊢ q] derive [(Γ₁ - q) ∪ (Γ₂ - p) ⊢ p = q]. *)
val deduction_antisymmetry : Connection.t -> thm -> thm -> thm

(** Instantiate type variables throughout a theorem. *)
val instantiate_type_variables : Connection.t -> (simple_type * simple_type) list -> thm -> thm

(** [instantiate_variables connection ctx theta th] substitutes terms over the
    new context [ctx] for variables of [th]. *)
val instantiate_variables : Connection.t -> term list -> (term * term) list -> thm -> thm

(** Raise a theorem's grade to one above it. *)
val lift : Connection.t -> Graded.World.t -> thm -> thm

(** {1 The current theory} *)

(** The theorems of a fact visible in the current theory. *)
val fact : Connection.t -> Graded.Ident.t -> thm list

(** The defining theorem of a constant. *)
val definition : Connection.t -> Graded.Kernel_request.constant_name -> thm

(** {1 Display}

    Text in the notation of the current theory, for messages. *)

(** A type as text. *)
val render_type : Connection.t -> simple_type -> string

(** A term as text. *)
val render_term : Connection.t -> term -> string

(** A theorem as text. *)
val render_theorem : Connection.t -> thm -> string

(** {1 Inspection}

    The immediate parts of an object, each by a new reference, in one round
    trip. Descriptions are read-only: they are never accepted back as proof
    objects. Inspecting an object of another kind raises {!Connection.Error}. *)

(** A declared type constructor or constant: its name, and an identity that
    distinguishes declarations of the same name. *)
type symbol = Graded.Kernel_service.symbol_view = { name : string; identity : int }

(** A type variable, or a type constructor applied to its arguments. *)
type type_view =
  | Type_variable_view of string
  | Type_application_view of symbol * simple_type list

(** A variable or constant with its type, an application of a function to an
    argument, or an abstraction of a variable over a body. *)
type term_view =
  | Variable_view of string * simple_type
  | Constant_view of symbol * simple_type
  | Application_view of term * term
  | Abstraction_view of term * term

(** A theorem's context, hypotheses, conclusion and grade. *)
type theorem_view = {
  context : term list;
  hypotheses : term list;
  conclusion : term;
  world : Graded.World.t;
}

(** The parts of a type. *)
val inspect_type : Connection.t -> simple_type -> type_view

(** The parts of a term. *)
val inspect_term : Connection.t -> term -> term_view

(** The parts of a theorem. *)
val inspect_theorem : Connection.t -> thm -> theorem_view

(** {1 Batches}

    Low-level batching keeps remote round trips out of proof-building loops.
    Each result is tagged by its request's checked result kind. *)

(** A result of any kind. *)
type value = Type of simple_type | Term of term | Theorem of thm

(** The results of the operations, one list for each, in one round trip. An
    operation may name a result of an earlier one. *)
val batch : Connection.t -> Graded.Kernel_request.operation list -> value list list

(** Import references of any kinds in one round trip, each as its kind. *)
val import : Connection.t -> Graded.Kernel_request.reference list -> value list

(** The type an imported value is; raises {!Connection.Error} otherwise. *)
val as_type : value -> simple_type

(** The term an imported value is; raises {!Connection.Error} otherwise. *)
val as_term : value -> term

(** The theorem an imported value is; raises {!Connection.Error} otherwise. *)
val as_theorem : value -> thm
