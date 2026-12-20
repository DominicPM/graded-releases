(** Mathematical syntax is parsed by the shared Earley engine into located
    {!Math_syntax} trees. Elaboration infers types by unification over preterms,
    and the result is then built by the
    kernel's checked constructors, so the parser is not trusted.

    {v
    Types:  α   'a   a   prop   nat   c ty ... ty   ty × ty   ty → ty
    Terms:  x   c   f x   λx. t   ∀x y. t   ∃x. t   ∃!x. t   ¬t   ⊤   ⊥
            t ∧ t   t ∨ t   t ⇒ t   t ⇔ t   t = t   t ≠ t   (t : ty)   (∧)
            {x | t}
    v}

    Only names, application, [λ] (or [\]), parentheses, ascription and the
    explicit forms below are built in. Everything else is notation, the
    logic's own declared by {!Logical_syntax} with the ASCII spellings
    [! ? ?! ~ /\ \/ ==> <=> -> T F], and [s ≠ t] abbreviates [¬(s = t)]. The
    logical symbols denote the kernel's own constants in every scope; the
    word spellings [T] and [F], like any word literal of notation in scope,
    are not names.  Binder variables may be typed, as
    [∀x:ty. t] or [∀(x:ty) (y:ty). t].  An identifier is a bound variable if
    bound, else a declared constant, else a free variable, and free
    variables of the same name share a type. Qualified names, such as
    [List.map], are resolved through an explicit {!Namespace.t}. Unknown
    qualified names and ambiguous opens are errors. The default scope is the
    root. Namespace components start with uppercase letters.

    List notation [[x; y]] and [[]] is installed by the standard list theory;
    [++] is its append operator. Both retain their canonical meaning under
    namespace opens.

    A class method's dictionary is not written: an occurrence of one carries
    a constraint, which is discharged after inference into an ordinary term
    argument, so nothing about it survives into the pretype language. At a
    type constructor the instance declared for it is used; at a type
    variable, a dictionary already in scope, reached through superclass
    coercions where it is one of a subclass. A type variable whose class is
    not otherwise determined, with exactly one dictionary of that class in
    scope, takes that one's type: this is how a class's own laws read, being
    written of the operations they are about. A constraint with no instance,
    one at a type inference did not settle, and one that two dictionaries in
    scope could meet are each reported at the method's own range.

    A constraint may also be written. Within a term it is a {e sort} on a
    type variable, [∀(x : α : {order, monoid}). …], and a lemma may instead
    fix the same sort, [fixes α : {order, monoid}]; either binds a dictionary
    for each class of the sort that no other class of it reaches, named after
    the class and the variable in ASCII, as [order_a]. A statement quantifies
    these like any other free variable, so a class-generic theorem has one
    extra parameter and no hypotheses. Where a declaration has a signature to
    hang it on — a class, an instance, a definition — the constraint is a
    {e context} before a fat arrow instead, as [eq α ⇒ …]. Multiple
    constraints require parentheses, as [(eq α, order β) ⇒ …]. Sorts belong to
    terms, not to the parameters of [data], [record] or [type].

    The explicit form [@c("name", ty)] is never given a dictionary, and so
    says exactly what it says.

    A type constructor is written before its arguments, as [List.list α] and
    [Product.product α β], and binds tighter than the arrow, so a compound argument is
    parenthesised, as in [list (α → β)].  A type constructor may also have
    infix notation, as [Product.product] has [×]; it binds tighter than the arrow and
    looser than application, and associates to the right.  A lowercase Greek letter other
    than [λ] is a type variable, and so is any type identifier that is not a declared type constructor.  Type variables
    that inference leaves unconstrained are named [α], [β], [γ], and so on,
    in order of first appearance, skipping the names the input already
    uses. Beyond the Greek alphabet, fresh names carry subscripts, as [α₁],
    [β₁], and so on (see {!Notation.type_variable}).
    Candidate readings use isolated inference states. Ill-typed alternatives
    are discarded; distinct well-typed readings are an ambiguity error, never
    selected by grammar registration order, unless exactly one of their
    meanings is read through a notation declared [preferred] among those not
    every meaning reads through, which is then taken. Each call owns its inference state.
    Located readers return structured diagnostics in the original source;
    an exception that is no refusal of the input, such as a caller's
    [Invalid_argument] or {!Internal_error.Violated}, propagates. Exceptions
    raised by caller-supplied callbacks also propagate with their backtraces;
    they are never reported as errors in the source being read.
    String readers refuse with {!Refusal.Refused} and a rendered diagnostic. Unification
    errors display the conflicting types.

    Lossless output from {!Printer} uses explicit constructors:
    [@v("name", ty)], [@c("name", ty)], [@abs(v, body)],
    [@tv("name")] and [@ty("name", args...)]. Quoted names use OCaml
    string escapes. These forms distinguish variables from constants and
    preserve arbitrary names and all type instances.

    The operators, their spellings, precedences and associativity come from
    the {!Notation} declarations in scope, which a theory extends as the
    logic does; the logic's, loosest first, are binders, [⇔], [⇒], [∨], [∧],
    [¬], then [=] and [≠], and application, all associating to the right. *)

open Kernel

include module type of struct include Parse_types end


(** Parse a type. *)
val parse_type : Syntax_context.t -> ?scope:Namespace.t -> string -> simple_type

(** [parse_type_in pending s] parses a type in which type constructors that
    are still being declared may occur.  An entry [(c, params, ty)] of
    [pending] lets [c] be written applied to types that unify with [params],
    and it then denotes [ty]. *)
val parse_type_in : Syntax_context.t -> ?scope:Namespace.t -> (string * simple_type list * simple_type) list -> string -> simple_type

(** [parse_types_in pending s] parses a sequence of type atoms, as in the
    arguments of a datatype's constructor, with the pending declarations of
    {!parse_type_in}.  A compound type must be parenthesised: [(list A)] is one argument,
    and [A (list B)] is two. Constructors use prefix notation. *)
val parse_types_in : Syntax_context.t -> ?scope:Namespace.t -> (string * simple_type list * simple_type) list -> string -> simple_type list

(** Parse a term, inferring its types. [fixed] supplies distinct, certified
    local variables whose names and types take precedence over constants and
    implicit variables. [abbreviations] maps [?name] (or [...] for the key
    ["..."]) to certified terms. Expansion avoids capture by source binders
    and cannot declare constants or prove propositions. An abbreviation is
    read at each use at the type that use gives it in the type variables
    that nothing fixes; the types of [fixed], of the propositions in
    [assumptions] (those of the enclosing proof) and of the claim being
    proved are fixed. *)
val parse_term : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> ?assumptions:term list -> ?abbreviations:(string * term) list -> ?expected:simple_type -> string -> term
(** [expected] constrains inference before resolving notation and dictionaries.
    Explicit type annotations and fixed parameters remain rigid. *)

(** Parse a proposition, constraining its inferred type to [prop] before
    assigning names to remaining type variables. Thus [p] and [P x] are
    accepted without annotations. *)
val parse_prop : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> ?assumptions:term list -> ?abbreviations:(string * term) list -> string -> term

(** Parse [data list α = Nil | Cons α (list α)] into a presentation.
    A field that stores the declared type inside another type, as
    [list (rose α)] does, is a nested argument whose body has a fresh hole
    for each occurrence; an occurrence to the left of an arrow is refused.
    Types declared together follow, each after [and] and with exactly the
    first type's parameters, as in
    [data tree α = Node α (forest α) and forest α = Nil | Cons (tree α) (forest α)];
    a constructor may mention a type declared after it.
    This performs no declarations. Names are qualified by [scope]. *)
val parse_datatype : Syntax_context.t -> ?scope:Namespace.t -> string -> Datatype_spec.t

(** Parse [codata T α where o₁ : τ₁, …] into the observations the codata
    package declares. As a command of a theory, codata observed only by one
    layer of a datatype, in which the codata stands only directly as a
    field, is refused: it is written with constructors,
    [codata T α = C₁ … | C₂ …], which declares that layer itself. *)
val parse_codata : Syntax_context.t -> ?scope:Namespace.t -> string -> Codata_spec.t

val parse_cofun : Syntax_context.t -> ?scope:Namespace.t -> string -> Corec_spec.t

(** Parse [fun reverse : list α → list α where
    reverse Nil = Nil | reverse (Cons x xs) = reverse xs ++ [x]].
    The signature is mandatory and constrains every equation. Clauses are
    separated by [|]; their pattern variables are implicitly quantified.
    A context before a fat arrow, as [fun member : eq α ⇒ α → list α → bool
    where …], makes the dictionaries leading arguments that a later use
    supplies for itself; the recursive occurrence receives the very ones the
    definition took. Parsing does not declare the function.

    A leading [def] reads the same shape but admits only a simple equation,
    whose arguments are variables, and rejects a constructor pattern; [fun]
    requires one. Which keyword was written is therefore recoverable from the
    presentation, and the caller chooses the simpset behaviour to match. *)
val parse_definition : Syntax_context.t -> ?scope:Namespace.t -> string -> Definition_spec.t

(** Parse [class preorder α ⇒ order α where top : α satisfying
    greatest: le x top]. [where] is required; the context and [satisfying] are
    optional, in that order, and a class needs at least one
    superclass or method. A superclass is written as a constraint on the
    class's own parameter, which is what it is. Methods are separated by
    commas, as a structure's fields are, and so are laws: a comma inside a
    law's formula separates only where the next law's name and colon
    follow it. A law is written of the class's own operations,
    which are bound as variables named by their basenames — a superclass
    under the name of the class it is — because the constants that project
    them cannot exist until the type these laws carve out does. A law's other
    free variables are universally quantified. Parsing declares nothing. *)
val parse_class : Syntax_context.t -> ?scope:Namespace.t -> string -> Type_class_spec.t

(** Read [open List] and return a new scope; the input scope is unchanged. *)
val parse_open : Syntax_context.t -> Namespace.t -> string -> Namespace.t

(** Parse one language command without executing it: a declaration by
    [data], [record], [class], [type], [def], [fun], [inductive],
    [coinductive]; a [notation] or [syntax]
    declaration; a [declare] registration or an [include]; or one of
    [open List], [hide notation n], [namespace Demo where], [import List as L] and
    [end]. A comprehension uses [type restricted α = {x : α | P x} via rep],
    with a closed predicate. Declarations are resolved in the supplied scope. *)
val parse_command : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> string -> Command.t

(** Read a closed theorem statement: free variables are implicitly universally
    quantified, in order of first occurrence, with inferred types. Ordinary
    {!parse_prop} leaves free variables free. For an existing proof context,
    use [Statement.make ~fixed] on its already elaborated proposition. *)
val parse_statement : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> string -> Statement.t

(** Read a lemma as it is presented: [fixes α : {order} and x : α assumes
    first : le x y shows le y x]. A fixed term variable's type may be
    omitted, as in [fixes m n], and is then inferred from the statement's
    clauses. A fixed type variable is written with a sort, and what is
    fixed in its place is the dictionary that constraint becomes. An assumption may be named, and an unnamed one is [assms], or
    [assms_1], [assms_2], … where there are several; the name [assms] itself
    is reserved for the bundle of every assumption, which the proof receives
    in order whatever their names (see {!Lemma_presentation.assumption_facts}). Both clauses may be
    omitted, and then the reading is that of {!parse_statement}.
    [obtains x : ty where P x] replaces [shows] with a checked continuation
    statement. Alternatives separated by [|] may have parenthesised labels;
    where notation in scope also spells [|], a bar separates only where the
    grammar allows, as {!Alternatives} describes;
    missing types are inferred in the shared statement inference context.
    The fresh result parameter and named continuation premises are presented
    to the proof, with [that] naming a single unlabeled alternative. *)
val parse_lemma : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> string -> Lemma_presentation.t

(** Parse [inductive tc (r:α→α→prop) : α→α→prop where
    r x y ⇒ tc x y | tc x y ∧ tc y z ⇒ tc x z].
    Also accepts [coinductive]. Header parameters are explicit; free variables
    within each rule are implicitly universally quantified. Relations defined
    together follow the first, [inductive even : ℕ → prop and odd : ℕ → prop
    where …], sharing the parameters and context written after the first
    name. *)
val parse_relation : Syntax_context.t -> ?scope:Namespace.t -> string -> Relation_spec.t








(** {1 Located document readers}

    These entry points preserve the supplied source snapshot and ranges in
    lexical, grammatical and elaboration diagnostics. They do not publish
    declarations or establish theorems. Cancellation raises {!Control_exception.Cancelled}
    and is never reported as a type error. *)

val parse_type_range : Syntax_context.t -> ?scope:Namespace.t -> ?cancelled:(unit -> bool) -> ?on_occurrences:(occurrence list -> unit) -> Source.range ->
  (simple_type, Diagnostic.t) result

val parse_term_range : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> ?assumptions:term list -> ?abbreviations:(string * term) list -> ?expected:simple_type -> ?cancelled:(unit -> bool) -> ?on_occurrences:(occurrence list -> unit) -> Source.range ->
  (term, Diagnostic.t) result

val symbols : Syntax_context.t -> scope:Namespace.t -> Lexer.symbols
(** The symbols mathematical text is lexed with in [scope], the spellings of
    the notation in scope among them. *)

val reads_as_term : ?cancelled:(unit -> bool) -> Syntax_context.t -> ?scope:Namespace.t -> Source.range -> bool
(** Whether the range reads as a term in the grammar of the notation in
    scope: syntax only, without elaboration. Splitters use it to tell a bar
    that separates alternatives from one that notation spells. *)

val parse_prop_range : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> ?assumptions:term list -> ?abbreviations:(string * term) list -> ?cancelled:(unit -> bool) -> ?on_occurrences:(occurrence list -> unit) -> Source.range ->
  (term, Diagnostic.t) result

val parse_statement_range : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> ?assumptions:term list -> ?abbreviations:(string * term) list -> ?cancelled:(unit -> bool) -> ?on_occurrences:(occurrence list -> unit) -> Source.range ->
  (Statement.t, Diagnostic.t) result

val parse_lemma_range : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> ?cancelled:(unit -> bool) -> ?on_occurrences:(occurrence list -> unit) -> ?on_assumptions:(Source.range list -> unit) -> ?on_obtains:(obtained_case list -> unit) -> Source.range ->
  (Lemma_presentation.t, Diagnostic.t) result
(** On successful parsing, [on_obtains] receives alternatives in source order,
    with their witness groups and facts in source order. *)

val parse_command_range : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> ?termination:bool -> ?cancelled:(unit -> bool) -> ?on_occurrences:(occurrence list -> unit) ->
  ?on_members:(member list -> unit) -> ?registered:(Ident.t -> Ident.t option) -> Source.range ->
  (Command.t, Diagnostic.t) result
(** [termination] allows a single variable-only [fun] equation and the
    proof-bearing command's grade header. It changes parsing only: callers
    must pass the presentation to the checked well-founded definition package.
    [fixed] abstracts definition equations over the given context parameters,
    including recursive occurrences, before passing them to the definition
    package. Other declarations do not use this argument. A datatype's
    constructors, a record's fields and a class's methods and laws may each
    be documented, by documentation before the member or before the
    separator that introduces it, and may each carry {!Pragma}s, written
    there too, among or beside its documentation lines; [on_members]
    receives every member, including undocumented members, in source order.
    Other documentation within a declaration is an error, and so is a
    pragma no member follows; elsewhere a [#] is the term's own. [registered] names the
    theory fact a [declare] registers, if it registers one rather than a
    local fact, so that it is recorded where it is written. *)

val parse_specification_range : Syntax_context.t -> ?scope:Namespace.t -> ?cancelled:(unit -> bool) -> ?on_occurrences:(occurrence list -> unit) ->
  ?on_defaults:(Ident.t * Type_default.default list -> unit) -> Source.range ->
  (Specification_spec.t, Diagnostic.t) result
(** Read [specification chosen : τ where P chosen]. Other free term variables
    are universally quantified inside the predicate. Parsing does not discharge
    the unique-existence obligation or declare the constant. Defaults the
    header gives the constant's type variables, [default γ = …] after the
    type, are reported to [on_defaults], to be registered once the constant
    is declared. *)



val parse_instance_header_range : Syntax_context.t -> ?scope:Namespace.t ->
  ?cancelled:(unit -> bool) -> ?on_occurrences:(occurrence list -> unit) -> Source.range ->
  (instance_header, Diagnostic.t) result
(** Read an instance header without [where], definitions, or its proof. *)

val parse_quotient_range : Syntax_context.t -> ?scope:Namespace.t -> ?cancelled:(unit -> bool) -> ?on_occurrences:(occurrence list -> unit) -> Source.range ->
  (Quotient_spec.t, Diagnostic.t) result
(** Read [quotient (at grade I) Q α = τ / R via q], without its proof. The
    host type [τ] runs to the first [/] and the relation, read at type
    [τ → τ → prop], to [via]. The grade clause is consumed and discarded, as
    for an instance. Parsing neither checks that the relation is closed nor
    declares anything: the package does both. *)

val parse_sorts_range : Syntax_context.t -> ?scope:Namespace.t -> ?cancelled:(unit -> bool) ->
  ?on_occurrences:(occurrence list -> unit) -> Source.range -> (term list, Diagnostic.t) result
(** Parse class constraints [α β : {c, d} and γ : {e}], as [fixes] writes
    them, into the dictionary variables they become, under the names a sort
    always introduces. *)

val parse_context_range : Syntax_context.t -> ?scope:Namespace.t -> ?cancelled:(unit -> bool) ->
  ?on_occurrences:(occurrence list -> unit) -> ?parameters:term list -> Source.range ->
  (Lemma_presentation.t, Diagnostic.t) result
(** Parse locale [fixes] and [assumes] clauses with an implicit truth conclusion.
    A parameter fixed without a type has the type those clauses give it,
    generalised where they leave it open, or, given [parameters] that
    {!parse_context_parameters_range} read from the same clauses, the type
    it has there. The fixed variables are the locale's parameters, and
    nothing else is: a name an assumption uses that is neither fixed nor a
    constant or abbreviation in scope is refused as
    [elaboration.unknown] where it is first written, rather than becoming
    a parameter of its own.
    The presentation is hypothetical and contains no proof or declaration. *)

val parse_context_parameters_range : Syntax_context.t -> ?scope:Namespace.t -> ?cancelled:(unit -> bool) ->
  Source.range -> (term list * bool, Diagnostic.t) result
(** The parameters locale [fixes] and [assumes] clauses fix, and whether
    the clauses assume anything, so need reading again; typed as
    {!parse_context_range} types them, before the names the locale's
    parents provide are in scope: a name neither fixed nor in scope
    constrains nothing here. Where the assumptions cannot be read at all
    without the parents, as one naming a labelled parent's member cannot,
    the fixes clause alone types them. Reports nothing to an editor: the
    reading in the parents' context does. *)

val parse_local_range : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> ?assumptions:term list -> ?thesis:term -> ?abbreviations:(string * term) list ->
  ?cancelled:(unit -> bool) -> ?on_occurrences:(occurrence list -> unit) -> ?name:string -> Source.range ->
  (Statement.local, Diagnostic.t) result
(** Elaborate a local statement bundle and its [if]/[for] clauses in one shared
    inference session. Parameters are in scope before reading propositions, so
    they can shadow constants while preserving the original source ranges. *)

val parse_local_claim : Syntax_context.t -> ?scope:Namespace.t -> ?fixed:term list -> ?assumptions:term list -> ?thesis:term -> ?abbreviations:(string * term) list ->
  ?cancelled:(unit -> bool) -> ?on_occurrences:(occurrence list -> unit) -> Proof_statement.t -> Source.range ->
  (Statement.local, Diagnostic.t) result
(** Elaborate an already located claim, as {!parse_local_range} does, in one
    shared inference session. Commands that locate their own parameters, such
    as [obtain x y where P x and Q y], use this so that every clause constrains
    the parameters' types together. [range] locates diagnostics that belong to
    no single fragment. *)

val parse_function : Syntax_context.t -> ?scope:Namespace.t -> string -> Match_spec.t
(** Read a rich function presentation; parsing declares nothing. A Boolean
    guard uses the case declaration at its inferred nominal type. If several
    Boolean datatypes could supply an undetermined test's type, an annotation
    is required rather than choosing one by declaration order. *)
