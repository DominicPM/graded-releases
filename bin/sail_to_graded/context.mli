(** The context in which the translation of terms ({!Terms}) translates
    one function body: its variables in scope with the terms that stand
    for them, the numeric kinds of its numbers, the sizes of its width
    variables and the planned names of its variables. The constructs that
    the translation of terms delegates, such as loops and early returns
    ({!Control_flow}), share it. *)

open Libsail

(** A construct the translator cannot yet express idiomatically, with a
    description of it. The function containing it is left out and
    reported, never emitted in a mechanical encoding. *)
exception Unsupported of string

(** Raise {!Unsupported} with a formatted description. *)
val unsupported : ('a, unit, string, 'b) format4 -> 'a

(** Natural numbers or integers. *)
type kind = Natural | Integer

(** The representations of stored or returned values. [Word_carrier] is
    a nominal word type, and [Components] gives the shapes of a product's
    components where their representation matters. *)
type shape = Number of kind | Word_carrier of string | Components of shape option list

(** The kind of a Sail integer type in an environment: natural when Sail
    proves it non-negative. *)
val kind_of_typ : Type_check.Env.t -> Ast.typ -> kind

(** Whether every value of a Sail numeric type satisfies a constraint, using
    the type's own refinements and the ambient environment. *)
val proves_numeric_type : Type_check.Env.t -> Ast.typ -> (Ast.nexp -> Ast.n_constraint) -> bool

(** Whether a Sail type is numeric. *)
val is_integer : Type_check.Env.t -> Ast.typ -> bool

(** [coerce wanted (term, kind)] is the number [term] of kind [kind] as one
    of kind [wanted]: a natural is an integer by [of_nat], and an integer a
    natural by its magnitude. *)
val coerce : kind -> Graded.term * kind -> Graded.term

(** The suffix that marks a local's name while a definition, accessor or
    lens of that name is in scope. *)
val marker : string

(** A local variable's name, marked when a definition, accessor or lens
    has it, so that its uses are told apart from that definition's until
    {!Terms.resolve_definition} names it. *)
val mark : string -> string

(** A name without its mark. *)
val unmarked : string -> string

(** Whether a binder of the given name hides a local of a term: a binder
    of a marked name hides only that name, one of a plain name also the
    marked one, which may print as it. *)
val hides : string -> Graded.term -> bool

(** A variable in scope: the term that stands for it, its kind when it is
    an integer, the numeric storage of a product argument when known,
    whether it is bound by a binder of its own rather than
    standing for another variable's term, and whether it is known to be
    non-negative. *)
type local = { term : Graded.term; kind : kind option; storage : shape option; binder : bool; nonnegative : bool }

(** The translation context of one function body: the variables in scope,
    by Sail name, each with the term that stands for it; the value of each
    width variable, with its numeric kind; the width variables whose values
    only their types' universes give; the names chosen in advance for
    temporaries that a later [let] names; the registers whose values have
    been read into variables since the last write; the shape of the
    function's numeric result, which the values it returns are made; the
    vector entries in scope; by Sail name, the variables whose widths the
    sizes name; the Sail expressions in the scope of a test's temporaries,
    its own and its branches; the names of results whose temporaries in
    scope are named after their arguments; whether the body is a pure body
    that returns early ([early]) or a computation that does ([escaping]);
    and the shape that [returns] had at the function boundary, which those
    early returns keep within computations whose own results are not the
    function's. *)
type context = {
  locals : (string * local) list;
  sizes : (string * (unit -> Graded.term * kind)) list;
  universal : string list;
  renames : (string * string) list;
  read : (string * Graded.term) list;
  returns : shape option;
  entries : (Type_check.tannot Ast.exp * Graded.term) list;
  pinned : (string * string) list;
  following : Type_check.tannot Ast.exp list;
  by_argument : string list;
  early : bool;
  escaping : bool;
  returned : shape option;
}

(** The context of a function whose parameters have the given Sail names,
    Graded names and kinds (for integer parameters), and whose width
    variables have the given values and numeric kinds, each made where it
    is used, so that the theories it uses are imported only then;
    [universal] are the width variables whose values only their types'
    universes give, which a word variable of that width gives instead once
    it is bound; [returns] is the shape of its result when that is numeric,
    which the values it returns are made. [parameter_storage] records the
    numeric representation of components in product arguments. *)
val context :
  ?returns:shape ->
  ?universal:Ast.kid list ->
  ?parameter_storage:(string * shape) list ->
  parameters:(string * string * kind option) list ->
  sizes:(Ast.kid * (unit -> Graded.term * kind)) list ->
  unit ->
  context

(** The context of a computation whose result is not the function's. *)
val operand : context -> context

(** A Sail variable standing for a term, not bound by a binder of its
    own. *)
val bind_term : context -> string -> Graded.term -> kind option -> context

(** An additional Sail name for an existing parameter, with its kind. *)
val alias_parameter : context -> string -> string -> kind option -> context

(** [bind ctx sail name kind] binds the variable [sail] under the Graded
    name [name]. A register value read into a variable of that name is no
    longer known; a vector entry or a width named by another variable of
    that name would be hidden, which is refused. *)
val bind : ?storage:shape -> context -> string -> string -> kind option -> context

(** A variable's entry, refused when a later binder of another variable
    takes a name that its term uses, which would hide it. *)
val local_entry : context -> string -> local option

(** The context after a variable is bound by a pattern to the value of an
    expression that is a word whose width only the universe of its width
    type gives: that width is then the variable's, [width result]. *)
val sized_by : context -> Type_check.tannot Ast.pat -> Type_check.tannot Ast.exp -> context

(** The context after a computation that may write registers: no register
    value read before it is known. *)
val forget : context -> context

(** The context of a test [condition] of [arms]: the expressions in the
    scope of its temporaries. *)
val testing : context -> Type_check.tannot Ast.exp -> Type_check.tannot Ast.exp list -> context

(** [with_size ctx sail kid]: the variable [sail], whose value is the
    width [kid] bounded at run time, gives the size of that width. *)
val with_size : context -> string -> Ast.kid -> context

(** Whether a Sail name is a temporary of the rewrites, whose name
    contains a double underscore or a hash; temporaries are renamed or
    removed, never shown. *)
val is_temporary : string -> bool

(** Whether a Sail name is a temporary [__X] of Sail's own, as the
    system-register accessors name the fields they read, rather than one
    the rewrites make. *)
val named_temporary : string -> bool

(** The name of a variable of the function {!plan_variables} last planned:
    its own, or [x_field] for an upper-case [X] beside a variable [x] (the
    [N] field of an encoding beside [n = UInt(Rn)] is [n_field]); a
    temporary [__X] of Sail's own is named after [X]. Primes distinguish
    remaining normalisation collisions and occupied [_field] names. *)
val variable_name : string -> string

(** Forget the names planned for the last function's variables. *)
val forget_variables : unit -> unit

(** The Sail names of the variables that an expression's patterns,
    assignments and loops bind. *)
val bound_variables : Type_check.tannot Ast.exp -> string list

(** Plan distinct names for a function's variables from its parameters and
    body. Preserve a canonical spelling, use [_field] for a capitalised
    partner, and primes for remaining collisions, avoiding existing locals
    and global names. Allocation is deterministic. *)
val plan_variables : parameters:string list -> Type_check.tannot Ast.exp -> unit

(** The identifier a pattern binds, through its annotations. *)
val bound_id : Type_check.tannot Ast.pat -> Ast.id option

(** The type variable of the value a pattern binds, as [let 'i = ...]
    binds ['i]. *)
val bound_kid : Type_check.tannot Ast.pat -> Ast.kid option
