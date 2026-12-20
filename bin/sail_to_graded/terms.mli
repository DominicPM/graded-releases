(** Sail expressions as Graded terms.

    An expression that Sail's effect inference finds pure becomes a pure
    term; an effectful one becomes a computation of the [sail] monad of
    [Language.Sail], written with [let x ← m in …], [m ≫ …], [when], [pure]
    and the register and exception operations. Integers are naturals where
    Sail's constraints prove them non-negative, and integers otherwise.
    Sail's library operations on bit vectors become the operations and
    notation of [Data.Word]: [x[hi : lo]], [∥], [resize], [unsigned] and so
    on. Temporaries introduced by Sail's rewrites are removed or renamed
    after what they hold. UNKNOWN choices remain observable even when their
    results are overwritten. A test of a feature is the accessor of the
    implementation's features, [implements_tme features]. A digit of a
    record or register layout is a truth value. A register read only to
    write an update of it is [modify_register], and comparisons of a term
    with several constructors are a case analysis with alternatives. *)

open Libsail

(** Whether a checked pattern matches every value of its own Sail type. *)
val irrefutable_pattern : Type_check.tannot Ast.pat -> bool

(** Forget call, specialization and purity information from the previous model. *)
val reset_model : unit -> unit

(** Clear constant information before translating another model. *)
val reset_constants : unit -> unit

(** Record a top-level constant whose definition could not be translated. *)
val refuse_constant : string -> string -> unit

(** Record a nullary constructor constant of a type without decidable
    equality. A test of the constructor does not compare any payload. *)
val note_constant_constructor : Ast.id -> Ast.typ -> Graded.term -> unit

(** Record the checked singleton index and emitted number kind of a constant
    whose value may determine a word's width. *)
val note_constant_width : Type_check.Env.t -> Ast.id -> Context.kind -> unit

(** What a caller needs to know of a translated function: its Graded name,
    which of its Sail parameters it keeps (a parameter giving only the
    width of a word is read from the word's type instead), which of them
    have a type with a width variable, so that an argument whose width
    nothing else fixes needs an ascription, the kind of each integer
    parameter, the kind of its numeric result, whether it is a computation,
    whether its result has a
    width that no kept parameter's type fixes, as [X_read]'s, whose width
    is given by an integer parameter, so that each call has an
    ascription, and the Sail types of its parameters and result, after
    its change of variables: a call resizes a word to or from a width of
    the signature that is a sum or product of width variables when the
    caller's width is written otherwise. Each variable that the change of
    variables introduces stands for a width of the signature in its own
    variables ({!Types.change_width}). *)
type callee = {
  graded_name : string;
  kept : bool list;
  generic : bool list;
  kinds : Context.kind option list;
  result_kind : Context.kind;
  effectful : bool;
  open_result : bool;
  formals : Ast.typ list;
  formal_result : Ast.typ;
  changes : (Ast.kid * Ast.nexp) list;
  width_parameters : Ast.kid list;
  recursive_widths : Ast.kid list;
}

(** The functions translated so far, by Sail name. *)
val callees : (string, callee) Hashtbl.t

(** The type parameters for which translated callees require an equality
    dictionary. Callers supply these at the types instantiated by Sail. *)
val equality_requirements : (string, Ast.kid list) Hashtbl.t

(** Start recording the names of the model's functions and constants whose
    standing a translation consults: whether each is among {!callees},
    tests the implementation's features or has an instance at a width, and
    whether a constant was refused. A translation that consulted none of
    the names whose standing has since changed would be translated again
    the same. *)
val reset_consulted : unit -> unit

(** The names consulted since {!reset_consulted}. *)
val consulted_names : unit -> string list

(** The widths that a call of the translated function [sail] gives to the
    variables of that function's change of variables, written over the
    caller's width variables: ['N - 1] for a call at ['N] of a function
    whose ['N] is solved from ['M + 1]. *)
val changed_widths : Type_check.tannot Ast.exp -> string -> Ast.nexp list

(** The functions the model defines, by Sail name, whether or not their
    definitions are translated; any other function it calls is only
    declared. *)
val defined : (string, unit) Hashtbl.t

(** Checked source bodies available for conservative call-site inlining. *)
val inline_bodies : (string, Ast.id list * Type_check.tannot Ast.exp) Hashtbl.t

(** User-declared external names with no emitted model definition. *)
val unimplemented_externals : (string, unit) Hashtbl.t

(** Signature-checked Lem externals that choose a fixed-width word. *)
val word_choice_externals : (string, unit) Hashtbl.t

(** Source-backed Sail-library functions whose dropped arguments are checked. *)
val retained_library_functions : (string, unit) Hashtbl.t

(** Externals checked against the explicitly selected sequential Lem diagnostic contract. *)
val lem_diagnostic_externals : (string, unit) Hashtbl.t

(** Explicit value of the reviewed pure RISC-V platform setting, if selected. *)
val experimental_extensions : bool option ref

(** Select Sail's reviewed OCaml rational square-root correspondence. *)
val ocaml_rational_square_root : bool ref

(** Use the Lem machine-word definition of integer slices at signed offsets. *)
val lem_integer_slices : bool ref

(** Use the OCaml Sail runtime's unsigned hexadecimal input format. *)
val ocaml_hex_input : bool ref

(** Strip this absolute directory prefix from verified Sail source-file
    literals. It includes a trailing directory separator. *)
val source_root : string option ref

(** Use the verified handle table for a saved AST, or Sail's live file
    table for a freshly checked AST. *)
val source_files : (Sail_file.handle * string) list option -> unit

(** Functions of Sail's own library, outside every model, that the
    translator gives a meaning of its own, each only when the binding table
    reviews it ({!implements_external}): the string operations by their Lem
    bindings, and the integer divisions [ediv_int], [emod_int], [fdiv_int]
    and [fmod_int], whose rounding and zero divisor follow the library's
    convention, by their Lem bindings or Sail definitions. *)
val library_primitives : string list

(** Whether a reviewed external is implemented under the selected profile. *)
val implements_external : string -> bool

(** The operands that are emitted when a word expression is lowered
    without constructing its intermediate words. *)
val lowered_word_operands : Type_check.tannot Ast.exp -> Type_check.tannot Ast.exp list option

(** The numeric representation of components of a Graded product argument. *)
val product_storage : Type_check.Env.t -> Ast.typ -> Context.shape option

(** The emitted result's representation. Numbers use their proved kind,
    products use their components' declared carriers, and a computation
    returning a word uses the carrier of its declared result. *)
val result_shape : computation:bool -> Type_check.Env.t -> Ast.typ -> Context.shape option

(** How a function is called with words of widths bounded at run time
    ({!Types.bound_widths}): as it stands, by a translation taking the
    selected widths first, or refused with a reason. *)
type instance = Invariant | Instance of string | Refused of string

(** The representation chosen for the selected widths in a specialized call. *)
type instance_kind = Holding | Runtime_bitvector

type instance_key = string * instance_kind * string list

(** The calls made with words of runtime widths, by callee and the Sail
    names of the selected width variables in signature order. *)
val instance_requests : (instance_key, unit) Hashtbl.t

(** How each callee in {!instance_requests} is called, once found. *)
val instances : (instance_key, instance) Hashtbl.t

(** Name a specialized translation from the function's Graded name, signature
    width variables and selected width names, both in signature order. *)
val instance_name : instance_kind -> string -> Ast.kid list -> string list -> string

(** Encode the bounded instance key among the names a translation consults. *)
val instance_key : instance_key -> string

(** An existential width bound by [let 'w = if c then 64 else 32]: the
    variable, its type variables, and the alternatives with their
    conditions; the translation has one branch for each. *)
val existential :
  Type_check.tannot Ast.pat ->
  Type_check.tannot Ast.exp ->
  (string * Ast.kid list * (Type_check.tannot Ast.exp * Nat_big_num.num) list * Nat_big_num.num) option

(** The register lenses, by Sail register name. *)
val registers : (string, string) Hashtbl.t

(** The state theory that owns each generated register lens, by its Graded name. *)
val register_owners : (string, string) Hashtbl.t

(** Import the register lenses and machine type referred to by an emitted term. *)
val use_state_references : Graded.term -> unit

(** [conform wanted exp term] is the word [term], translated from [exp], at
    the Sail type [wanted], which Sail's checker found equal to the type of
    [exp] by arithmetic on their widths: resized, which changes no digit,
    when the two widths are written otherwise, as [2 * 'n] and ['n + 'n]
    are, and unchanged when they are written alike or [term]'s width is
    fixed only by its context. *)
val conform : Ast.typ -> Type_check.tannot Ast.exp -> Graded.term -> Graded.term

(** A finished term, with the owners of the library declarations it uses
    noted. *)
val finished : Graded.term -> Graded.term

(** A pure expression. *)
val value : Context.context -> Type_check.tannot Ast.exp -> Graded.term

(** [value_at ctx wanted exp] is the pure expression [exp] where it is used
    at the type [wanted]: a number is of the kind of [wanted], natural or
    integer, whatever kind its own type has. *)
val value_at : Context.context -> Ast.typ -> Type_check.tannot Ast.exp -> Graded.term

(** Whether an expression returns early from its function, by a call of
    [early_return] that the rewrites leave for a [return] that does not end
    the body. *)
val returns_early : Type_check.tannot Ast.exp -> bool

(** A pure body that returns early, as the function boundary of a value of a
    sum: [Inl x] once the body has returned [x], and [Inr y] when it goes on
    with [y]. *)
val early_body : Context.context -> Type_check.tannot Ast.exp -> Graded.term

(** A computation that returns early, as the function boundary of a body
    whose abrupt endings are returns or exceptions: each part that does not
    return is lifted into the body with its exceptions, and each return is
    an abrupt ending of the body. *)
val escaping_body : Context.context -> Type_check.tannot Ast.exp -> Graded.term

(** Promote a computation with unbounded control flow to the partial carrier. *)
val partial_body : Graded.term -> Graded.term

(** Source functions that contain or call an unbounded loop, as determined
    from the dependency graph before translating the current selection. *)
val partial_functions : (string, unit) Hashtbl.t
val partial_function : string -> bool

(** An effectful expression, as a computation. *)
val computation : Context.context -> Type_check.tannot Ast.exp -> Graded.term

(** Evaluate an explicit initializer and store its result through the
    register's lens, with the same representation as a source assignment. *)
val register_initialization : Context.context -> Ast.id -> Ast.typ ->
  Type_check.tannot Ast.exp -> Graded.term

(** Whether an expression has an effect: Sail's effect inference finds it
    effectful, and the effect is not only a test of the architecture's
    features, which Sail reads from a register and the translation from the
    implementation's features. *)
val effectful : Type_check.tannot Ast.exp -> bool

(** Whether Sail's effect inference finds a function pure, as read from the
    model's side-effect information. *)
val sail_pure : (Ast.id -> bool) ref

(** Infer which of the given functions, by Sail name with their bodies, are
    pure; call once before computing signatures. *)
val infer_purity : (string * Type_check.tannot Ast.exp) list -> unit

(** The outcomes of Sail's concurrency interface, by Sail name, that the
    model reports as events: a call is [signal] of the event. *)
val events : (string, Ast.typ) Hashtbl.t

(** The selected platform operations that request a Boolean answer. *)
val boolean_queries : string list ref

(** Instantiated outcomes whose non-unit results cannot be represented as events. *)
val unsupported_events : (string, string) Hashtbl.t

(** Instantiated memory outcomes, handled by the memory interface. *)
val memory_outcomes : (string, unit) Hashtbl.t

(** Whether the recognised memory outcomes use the version 2 protocol. *)
val memory_v2 : bool ref

(** Instantiated memory-named outcomes with unrecognised source or signatures. *)
val unsupported_memory_outcomes : (string, unit) Hashtbl.t

(** Externals explicitly approved by the binding table. *)
val approved_externals : (string, unit) Hashtbl.t

(** A translated definition body over its parameters, with every local
    named: its own name unless a use of a definition or library declaration
    of that name lies in its scope, and otherwise that name followed by
    [_value]. A local whose two names are both used in its scope is
    refused. Returns the parameters' names and the body. *)
val resolve_definition : string list -> Graded.term -> string list * Graded.term

(** Start translating a definition. *)
val begin_definition : unit -> unit

(** A body whose chains of tests of one word against all of its values,
    ending in an UNKNOWN value as the rewrites leave an exhaustive match,
    have the last test's branch as their otherwise branch. *)
val complete_tests : Libsail.Type_check.tannot Libsail.Ast.exp -> Libsail.Type_check.tannot Libsail.Ast.exp
