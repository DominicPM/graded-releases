(** Graded text for Sail types and type definitions.

    Bit vectors become words over the dimension class, Sail's integers and
    naturals become [ℤ] and [ℕ], enumerations and unions become data types,
    records become structures, and a bitfield becomes a word alias with one
    accessor definition per field. A field of a single digit, in a record or
    a register layout, is a truth value, as the architecture's control bits
    are read. *)

open Libsail

(** A type that the translator cannot yet express, with the Sail text of the
    type. *)
exception Unsupported of string

(** The owner of the machine state when it is emitted in separate theories. *)
val state_core : string option ref

(** Import the machine state owner when the state is emitted separately. *)
val use_state_core : unit -> unit

(** Forget rejected named types before translating a new model. *)
val reset_refused_types : unit -> unit

(** The diagnostic for a rejected named type in the current translation.
    An absent diagnostic does not by itself establish that a type was emitted. *)
val refusal_reason : string -> string option

(** Run a renderer and return the Sail names of the model-owned types it used. *)
val with_model_type_references : (unit -> 'a) -> 'a * string list

(** Recognise the library's version 2 memory-request schema in the checked
    environment. A model-owned declaration is never replaced. *)
val configure_memory_request_v2 : model_owned:bool -> Type_check.Env.t -> unit

(** Whether the named source record uses the reviewed version 2 representation. *)
val is_memory_request_v2 : string -> bool

(** The Graded selector corresponding to a field of the reviewed schema. *)
val memory_request_v2_field : string -> string

(** Whether a generated constructor belongs to an enumeration whose equality
    instance is emitted in the current model. Uses the generated name. *)
val constructor_has_equality : string -> bool

(** Record a named type deliberately omitted from the generated model. *)
val refuse_type : string -> string -> unit

(** Reject a reference to a named type that was omitted, unless the library
    supplies its representation. *)
val require_type : string -> unit

(** The type variable of the dimension class that stands for a Sail width
    variable within the current declaration, chosen in order of first
    appearance: [α], then [β], and so on. *)
val width_variable : Ast.kid -> string

(** Bind the universally quantified type parameters of a declaration, in
    source order. Their names are disjoint from its word-width variables.
    Reset together with widths before preparing the next declaration. *)
val bind_type_parameters : Ast.typquant -> string list

(** The Graded accessor of a field of a translated register layout, by the
    name of the getter [_get_T_F] that Sail generates for field [F] of
    type [T]. *)
val field_accessor : string -> string option

(** Forget information derived from a previous translated model. *)
val reset_model : unit -> unit

(** Whether a Sail type is a translated register layout, a word of its
    width, which Sail's [Mk_T] makes from a word. *)
val is_layout : string -> bool

(** The source-ordered highest and lowest positions of the slices that a Sail
    updater [_update_T_F] of a translated register layout replaces. *)
val field_updater : string -> (int * int) list option

(** Whether a Sail type is a single digit: [bit] or a one-bit vector. *)
val is_bit : Ast.typ -> bool

(** Whether field [field] of record [record], both by Sail name, holds a
    single digit, which its Graded structure holds as a truth value. *)
val boolean_field : record:string -> string -> bool

(** The unexpanded source type of a generated record field. Sail's checked
    accessor types have already expanded numeric refinements. *)
val record_field_type : record:string -> string -> Ast.typ option

(** Whether the printed type, following its generated aliases, is [ℕ].
    A non-negative refinement of [ℤ] is stored as [ℤ]. *)
val stored_as_natural : Ast.typ -> bool

(** The body of a written or indexed alias, instantiated without expanding
    its component aliases. *)
val alias_body : Ast.typ -> Ast.typ option

(** Whether the Graded accessor of a field of a register layout reads a
    single digit, as a truth value. *)
val boolean_accessor : string -> bool

(** Give a width variable a fixed text, such as the numeral [64] within a
    branch in which an existential width is known. *)
val bind_width : Ast.kid -> string -> unit

(** Whether the declaration being translated has written a width variable
    for a Sail type variable. *)
val names_width : Ast.kid -> bool

(** The Sail type variables for which the declaration being translated has
    written a width variable, rather than a numeral bound to it. *)
val width_variables_written : unit -> string list

(** [change_width kid value] gives a width variable of the current
    declaration that a width of its signature was solved for its value in
    the variable that stands for that width: ['N] is ['M + 1] where the
    signature's ['N - 1] is ['M]. Every width the declaration writes is
    then written in the new variable. *)
val change_width : Ast.kid -> Ast.nexp -> unit

(** [equate_widths pairs] makes each width of the current declaration's
    body in [pairs] the width of its signature beside it, which Sail proves
    equal to it wherever it occurs: ['esize * div('M, 'esize)] is ['M] in a
    body that asserts so, though the translation cannot write the
    quotient, and a word of that width is no longer one bounded at run
    time. *)
val equate_widths : (Ast.nexp * Ast.nexp) list -> unit

(** Whether a width is written as it stands: a numeral, a variable, or a
    sum or product of such widths. *)
val expressible : Ast.nexp -> bool

(** A width simplified by Sail, or in its {!normal} form when Sail's
    simplification is not {!expressible}, as [('M + 1) - 1] is ['M]. *)
val simplified : Ast.nexp -> Ast.nexp

(** A width as the signature width it is equated to ({!equate_widths}),
    with the current declaration's change of variables made, and
    {!simplified}. *)
val changed : Ast.nexp -> Ast.nexp

(** A width as a sum of multiples of variables and a constant: the nonzero
    coefficients of its variables, in order of first appearance, and the
    constant. *)
type linear = { terms : (Ast.kid * Nat_big_num.num) list; constant : Nat_big_num.num }

(** The linear form of a width made of numerals, variables, sums,
    differences, negations and multiples. *)
val linear : Ast.nexp -> linear option

(** The width of a linear form: its positive multiples and constant added,
    less its negative ones, as in ['M + 'lsb - 1]. *)
val of_linear : linear -> Ast.nexp

(** A width in normal form: a linear width as {!of_linear} writes it, and a
    quotient of one by a numeral that divides its coefficients and its
    constant as the quotient's linear form ([div(2 * 'M, 2)] is ['M]). *)
val normal : Ast.nexp -> Ast.nexp

(** [bound_widths holding] makes each type variable of [holding] a width
    of the current declaration bounded at run time: its value is known only
    when it runs, as ['len] of [let 'len = Min(len, N - shift)], and Sail
    proves each width that names it at most the width written beside it,
    and every variable of such a width is held at the same one. A word of
    such a width is a word of the width holding it whose digits from its
    own width up are clear, and is written with the operations that keep
    them so. *)
val bound_widths : (Ast.kid * string) list -> unit

(** Whether a type variable is a width bounded at run time
    ({!bound_widths}). *)
val bounded_kid : Ast.kid -> bool

(** Whether a width names a width bounded at run time ({!bound_widths}),
    once the change of variables is made. *)
val is_bounded : Ast.nexp -> bool

(** Use bitvectors with a numeric width for body-local words involving these
    indices. The indices do not describe word types in the signature. *)
val set_dynamic_widths : Ast.kid list -> unit

(** Whether this width belongs to a bitvector whose size is a value. *)
val is_dynamic : Ast.nexp -> bool

(** Whether this declaration contains bitvectors with value-level sizes. *)
val has_dynamic_widths : unit -> bool

(** Whether the current declaration has any runtime-bounded widths. *)
val has_runtime_widths : unit -> bool

(** Whether two checked widths are emitted with the same Graded carrier,
    without recording any imports. *)
val same_carrier : Ast.nexp -> Ast.nexp -> bool

(** Forget the type and width variables of the previous declaration, its
    change of variables, equated widths and widths bounded at run time. *)
val reset_widths : unit -> unit

(** A width with the model's numeric abbreviations, such as [MAX_VL],
    written out. *)
val expand : Ast.nexp -> Ast.nexp

(** The Graded text of a width of the current declaration: a numeral, a
    width variable, or the sum or product of widths, which names the sum or
    product of their types in the dimension class ([2 × α] for Sail's
    [2 * 'esize]). A variable that a branch fixes to a numeral stands for
    it, so a width computed from it is a numeral, and a width bounded at
    run time is that of the word holding it ({!bound_widths}). Differences,
    quotients and other widths are {!Unsupported}. *)
val width_text : Ast.nexp -> string

(** The number that a width is within the branch being translated, when the
    branch fixes every width variable that it names to a numeral
    ({!bind_width}), with the current declaration's change of variables made
    and the numeric abbreviations written out. *)
val branch_constant : Ast.nexp -> Nat_big_num.num option


(** The Graded text of a width in another declaration's signature, as
    {!width_text} writes it there, with its variables written by
    [variable]: at a call, the caller's widths that the call instantiates
    them at. *)
val formal_width : variable:(Ast.kid -> string) -> Ast.nexp -> string

(** The Graded text of a type, parenthesised when [atomic] is set and the
    text is an application or a product. A bit vector is a word of its
    width ({!width_text}). *)
val typ : ?atomic:bool -> Ast.typ -> string

(** Render register references as lenses into the generated machine state.
    Enable this when emitting functions, where [State.state] is in scope. *)
val with_register_references : (unit -> 'a) -> 'a

(** The word type of a numeral width, [word 1] for ["1"], with its owners
    imported. *)
val word_type : string -> string

(** A declaration of the library by its role in the binding table
    ({!Library}): its Graded name, with its owners imported. *)
val library : string -> string

(** The theories that own the types written since {!reset_imports}, in
    order: [Data.Word.Type] for words, [Sets.Finite.Dimension] for their
    numeral widths, and the owners of the integers, reals and lists. *)
val imports : unit -> string list

(** Forget the theories recorded by {!imports}. *)
val reset_imports : unit -> unit

(** Forget the theories that {!imports_here} lists, when the translation of
    a declaration starts or is begun again. *)
val restart_imports : unit -> unit

(** The theories that own the types written by the current declaration,
    since {!restart_imports}. *)
val imports_here : unit -> string list

(** The imports gathered so far: calling the result restores them, for a
    declaration that is left out after its translation recorded more. *)
val save_imports : unit -> unit -> unit

(** Check a payload for a monomorphic declaration. Model type names must
    satisfy [declared]. Clears the current declaration's width bindings. *)
val check_closed : declared:(string -> bool) -> Ast.typ -> unit

(** The binding roles whose owners give values of a Sail type the
    library's equality, or [None] when it has none: a library type's
    [T equal] role, a bound type's [sail type NAME equal], and nothing for
    a type of the model whose equality is derived. *)
val equality_roles : Ast.typ -> string list option

(** Require decidable equality of the given checked type, recording the
    dictionaries needed for bound type parameters and importing instances
    for its concrete components. *)
val require_equality : Ast.typ -> unit

(** The abstract dictionaries required since the last width reset. *)
val required_equalities : unit -> Ast.kid list

(** Render the equality constraint for a bound type parameter. *)
val equality_constraint : Ast.kid -> string

(** The roles of equality of the constructors of a union with the given
    payloads, as {!deriving_equality} takes them: a unit payload needs
    none, and a union none of whose constructors holds a value is compared
    as an enumeration. *)
val payload_equality_roles : Ast.typ list -> string list option list

(** [deriving_equality name held] is the clause [deriving eq] that ends the
    declaration of the model type [name] when each type it holds has the
    roles of equality in [held], whose owners it imports; it is empty when
    one has none. *)
val deriving_equality : string -> string list option list -> string

(** The enclosing constructors of a wide union member, from inside out. *)
val constructor_path : string -> string list

(** The generated index operation and constructors in declaration order for a
    translated enumeration. Library-bound types supply no such operation. *)
val enumeration_index : Ast.id -> (string * string list) option

(** Whether a translated union represents its integer indices as dimensions. *)
val is_indexed_union : Ast.id -> bool

(** The closed payload carrier of a constructor that packages an existential
    word beside the value of its effective width. *)
val constructor_carrier : Ast.id -> Ast.typ option

(** The Graded declarations for a type definition, each with its docstring,
    separated by blank lines; [None] for a definition that has no Graded
    counterpart, such as a numeric abbreviation. [layout] gives the fields
    of a type that Sail declared as a bitfield, with source-ordered slices,
    since such a type reaches the backend as a plain
    abbreviation of its word. [layout_error] identifies a field whose
    source range cannot be represented, so the complete layout is refused.
    An enumeration, a union or a record derives its equality when every
    type it holds has one, as the binding table's roles of equality say. *)
val type_def : env:Type_check.Env.t -> layout:(Ast.id -> (string * (int * int) list) list option) -> layout_error:(Ast.id -> string option) -> Ast.type_def_aux -> string option

(** The instantiated word carrier widths of a translated numeric record. *)
val record_widths : Ast.id -> Ast.typ_arg list -> Ast.nexp list option
