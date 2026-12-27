(** Immutable logical name scopes. Opening a namespace changes lookup only;
    it never copies, renames or redeclares kernel constants or types. *)
type t

val empty : t
(** The root scope. *)

val enter : Ident.t -> t -> t
(** Enter a namespace relative to the current namespace; its last component
    may be a type's lowercase namespace ({!Ident.block_namespace}). *)

val open_namespace : Ident.t -> t -> t
(** Open a namespace: an absolute path, whose first component may be an
    alias. Opening one already open changes nothing. Opening a theory also
    opens every theory it re-exports publicly, transitively along chains of
    public imports (see {!import}). *)

val expand : t -> Ident.t -> Ident.t
(** An absolute path with a leading alias replaced by its expansion. *)

val alias : string -> Ident.t -> t -> t
(** Bind a local uppercase namespace alias to an absolute path. *)

val qualify : t -> Ident.t -> Ident.t
(** Give a declaration its canonical name. Bare names are relative to the
    current namespace; qualified names are absolute, with aliases expanded. *)

(** What lookup finds for a name. *)
type resolution =
  | Absent  (** Nothing of that name is in scope. *)
  | Resolved of Ident.t  (** The canonical name it stands for. *)
  | Refused of string
      (** Why it cannot be read: it is ambiguous, or an inherited declaration
          it would be sought in is no namespace. *)

val lookup : t -> exists:(string -> bool) -> Ident.t -> resolution
(** Resolve against a signature. The current namespace and then its parents
    (with the namespaces enclosing a {!members} entry among them) take precedence over opened namespaces, and those over the prelude's
    (see {!pervade}). A simple name found in several opened namespaces, and in
    no enclosing one, is refused for naming them, as is one found in several
    of the prelude's and nowhere before. A qualified name names what it says
    absolutely when that exists, so a canonical name always names itself and
    no alias captures it, even one repeating the theory's first component.
    Otherwise, one whose first component is an alias is that alias's
    expansion, and any other is sought as a simple name is, relative to each
    enclosing, opened and prelude namespace in turn: after [open A], [N.x]
    names [A.N.x], whether [N] is a namespace or a locale. Unresolved
    qualified names never become implicit variables. *)

val resolve : t -> exists:(string -> bool) -> Ident.t -> Ident.t option
(** {!lookup} where a refused name is an error in what was written: refuses
    with {!Refusal.Refused} and the reason. *)

val resolves_to : t -> exists:(string -> bool) -> Ident.t -> Ident.t -> bool
(** Whether a spelling reads back as exactly the given canonical name. *)

val within_lookup_limits : ?poll:(unit -> unit) -> max_items:int -> max_bytes:int -> t -> bool
(** Bounded preflight for callers requiring a flat, small lookup context.
    Count paths, components, alias names and hidden names before lookup;
    inherited nested-member graphs conservatively return [false]. Public
    export graphs are not read by ordinary identifier lookup. Traversal
    stops at the supplied bounds without copying paths. Polling exceptions
    propagate. A refusal does not make the scope or its source invalid. *)

val resolve_namespace : t -> exists:(string -> bool) -> Ident.t -> Ident.t option
(** Resolve a module or namespace, including a bare alias for its complete path.
    Ordinary identifier lookup treats aliases as namespace prefixes instead.
    As in {!lookup}, a qualified path that exists absolutely names itself
    rather than its alias expansion. *)

val aliases : t -> (string * Ident.t) list
(** The current lexical namespace aliases, with fully expanded target paths. *)

val shorten : ?avoid:string list -> t -> exists:(string -> bool) -> Ident.t -> Ident.t
(** The shortest spelling that lookup resolves to the identical canonical
    name, avoiding spellings captured by the surrounding binders when [avoid]
    is supplied, or the canonical name when none does. *)

val display : ?avoid:string list -> t -> exists:(string -> bool) -> string -> string
(** {!shorten} for a kernel name, which stays as written when it is no dotted
    path, as the name of a symbolic constant such as [!] is not. *)

val hide : Ident.t -> t -> t
(** Hide a notation declaration, by canonical name, for the rest of this
    scope: lexically, as an open is. *)

val hidden : t -> string list
(** The notation declarations hidden in this scope. *)

val visible : t -> Ident.t -> bool
(** Whether a namespace encloses the current scope, is explicitly opened, or
    belongs to the pervasive prelude. Namespace aliases alone do not make its
    syntax visible. *)

val visible_within : Ident.t -> t -> Ident.t list
(** The namespaces strictly inside an absolute path that are {!visible},
    each once: those inside it among whose members {!lookup} seeks a name,
    as an [open] inside a locale makes it seek among the members of one of
    the locale's interpretations. *)

val may_resolve : t -> exists:(string -> bool) -> ((string -> unit) -> unit) -> Ident.t -> bool
(** [may_resolve scope ~exists names] is a test, cheap on each name once
    [names] has been read, of whether {!resolve} under [~exists] may answer
    it. [names] visits every name [exists] admits. Where the test is false,
    {!resolve} gives [None]; where it is true, {!resolve} decides. One pass
    over the names thus spares a lookup among every open namespace for each
    of many spellings that few of the names end in. *)

val prelude : Theory_name.t
(** [Prelude.Prelude], the directory theory of the [Prelude] namespace, which
    re-exports the prelude: the library material that built-in features rely
    on, and the only library names the prover itself may use. *)

val in_prelude : Theory_name.t -> bool
(** Whether a theory lies in the prelude's namespace. *)

val pervade : Theory_name.t -> t -> t
(** Open the prelude pervasively in the scope of the named theory, when the
    scope's exports know {!prelude} and the theory is not itself part of it:
    the prelude's namespaces are opened beneath every explicit open, so an
    explicitly opened or enclosing name always shadows a prelude name, and
    its notation is visible everywhere. *)

val needs_prelude : Theory_name.t -> t -> bool
(** Whether a theory of this name must import {!prelude} for {!pervade} to
    open it: the theory is not itself part of the prelude, and no theory of
    the scope's exports re-exports the prelude, since a theory exports none
    of its private imports. A theory the loader checks from source imports
    the prelude without naming it, so a scope assembled outside the loader
    is the one that asks. *)

val explicit : t -> t
(** The scope without the pervasive prelude: what the theory itself opens,
    encloses or aliases. *)

val members : Ident.t -> t -> t
(** Enter the members of an already canonical declaration name. Unlike a
    source namespace, a generated declaration scope can have a lowercase name.
    Existing opens and aliases are retained, and so are the enclosing
    namespaces: a bare name is sought in the declaration's members, then in
    the namespaces enclosing the point of entry that do not also enclose the
    declaration, then in the declaration's parents. A locale reopened in
    another theory thus sees that theory's own declarations and notation. *)

val inherit_members : Ident.t -> t -> t
(** See the members of an already canonical declaration name as members of
    the current declaration, after its own and before the namespaces
    enclosing it, as a locale sees those of a parent it names without a
    label. A name several such declarations have, and the current one does
    not, is ambiguous. Their nested declarations ({!nest_members}) follow
    them, level by level. {!members} forgets them. *)

val nest_members : Ident.t -> Ident.t -> t -> t
(** [nest_members path inner scope] records that the members of the
    declaration [inner] are also members of [path], both canonical: the copy
    of a locale's unlabelled parent inside the copy of the locale. Inheritance
    is transitive: a locale sees as its own what its parents see as theirs,
    after them, and a qualified name may omit the qualifier of any such
    declaration, so that [P.x] names [P.Q.x] when [P.x] is not a name. A
    member at a nearer level hides one at a farther. The record is of
    canonical names, so no lexical scope forgets it. *)

val keep_nested : from:t -> t -> t
(** The scope with everything [from] records by {!nest_members} too. *)

val import : opened:bool -> public:bool -> ?alias:string -> Ident.t -> t -> t
(** Bring an absolute imported theory into scope. The path is canonical and
    never expanded through an existing alias, even when that alias is rebound.
    A [public] import is recorded as re-exported by the current namespace,
    which at theory scope, where imports belong, is the importing theory:
    whoever later opens that theory opens the imported one too. Aliases stay
    private to the scope that binds them and are never re-exported. *)

val exports : t -> (Theory_name.t * Theory_name.t list) list
(** Every known theory's public imports, by theory name, in canonical order. *)

val inherit_exports : t list -> t -> t
(** Add the public imports recorded in the given scopes, those of imported
    theories, so that opening an imported theory follows its re-exports, and
    the nested declarations they record ({!nest_members}). Nothing else of
    those scopes, such as their opens or aliases, is taken. A scope keeps
    each theory's public imports, and each declaration's nested
    declarations, in increasing order without repetition, so that these
    unions merge them in one pass. *)

val write : Image_codec.writer -> t -> unit
(** Record a scope in a theory image. *)

val read : Image_codec.reader -> t
(** The scope {!write} recorded. A list of public imports or nested
    declarations out of increasing order is refused as malformed. *)

val write_since : previous:t option -> Image_codec.writer -> t -> unit
(** Record a scope in a theory image, each of its parts only where it is not
    physically [previous]'s. *)

val read_since : previous:t option -> Image_codec.reader -> t
(** The scope {!write_since} recorded after [previous]. *)
