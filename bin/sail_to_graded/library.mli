(** The Graded library interface that the translation targets.

    The translator names no library declaration or theory in its own
    source: every operation, type and notation it emits from the library is
    a role, and the binding table ([library.tsv] beside the translator,
    passed with [--graded-library]) gives each role its Graded name and the
    theory that owns it. Reorganising the library therefore means editing
    the table, not the translator, and the table is the one place to review
    what the generated theories depend on. *)

(** Read the binding table: one role, its Graded name or notation and the
    theories that own it per line, separated by tabs, the theories comma
    separated and left empty for a declaration of the prelude. Prefix a
    theory with [qualified ] when only qualified names are used. A line
    starting with [#] is a comment.

    A role may instead be bound to a notation template, its text with [·]
    for each argument slot in order, as [|·|] for the absolute value: an
    application of the role is then printed as the template with its
    arguments in the slots ({!Graded}). A template must begin and end with
    a delimiter token, a run of symbol characters without spaces, letters,
    digits, underscores or primes, which does not recur between its slots,
    and adjacent slots must be separated by text; such a template encloses
    its arguments and is atomic. Any other template fails the load, naming
    the line and the role, since the translator does not guess the
    precedence of notation. *)
val load : string -> unit

(** Whether a binding table has been read. *)
val loaded : unit -> bool

(** The Graded name of a role. A role missing from the table is an error
    naming the role, so that the table is completed rather than the
    translator, and so is a role bound to a notation template, which has
    no name to write on its own. *)
val name : string -> string

(** The table's text for a role, its name or its notation template, for
    diagnostics and for comparing with the names of locals, which a
    template never equals. *)
val text : string -> string

(** The pieces of the notation template a role is bound to, between and
    around its argument slots, one more than the slots: [Some ["|"; "|"]]
    for [|·|]. [None] for a role bound to a name. *)
val template : string -> string list option

(** Whether the table binds a role; for the optional roles, such as the
    Sail library types that the Graded library provides. *)
val has : string -> bool

(** The theories that a use of a role imports: the owner of its
    declaration and of the instances it needs; none for the prelude. *)
val owners : string -> string list

(** Render the imports of an output theory in theory-name order. An open
    requirement subsumes a qualified requirement for the same theory. *)
val render_imports : string list -> string

(** Render an ordinary theory's imports and body. A supplied alias is used
    only for an imported owner with three or more qualified references,
    and only when that alias is free in the generated code. *)
val render_body : aliases:(string * string) list -> string list -> string -> string * string

(** The Graded names and notations of the table's roles, apart from the
    trusted Sail external correspondences and the notation templates. *)
val names : unit -> string list
