(** Persistent theory contexts. Only checked kernel theorems enter the fact
    environment; syntax, declarations and package registrations are isolated
    from every other theory and document version. *)
type t

type workspace = {
  constants : Theory_name.t -> string -> (Ident.t * Theory_name.t * Kernel.simple_type) list;
  (** [constants asking written]: the constants of the workspace's other
      theories whose canonical name is the written name or a qualification
      of it, each with its theory and its type as a text writes it
      ({!constant_interface}). *)
  types : Theory_name.t -> string -> (Ident.t * Theory_name.t) list;
  (** [types asking written]: likewise the types, each with its theory. *)
  notations : Theory_name.t -> string -> (Mixfix.t * Theory_name.t) list;
  (** [notations asking word]: the notations of the workspace's other
      theories that have a literal spelt [word], each with its theory. *)
  containers : Theory_name.t -> string -> Theory_name.t list;
  (** [containers asking name]: the workspace's other theories that
      themselves register a container interface for the type constructor of
      qualified name [name] ({!registered_containers}). *)
}
(** What the workspace's other theories declare, which a theory's own ancestry
    may not contain at all, by the name of the theory asking and a written
    name. A diagnostic can then tell the author that a theory was never
    imported although nothing loaded it. See {!import}. *)

val no_workspace : workspace
(** A workspace that declares nothing. *)

type fact = private {
  name : Ident.t;
  theorems : Kernel.thm list;
  values : Fact_value.t list;
  (** Annotated members, in exactly the same order as [theorems]. *)
  origins : Source.range list;
  written : Source.range option;
  (** The declaration signature exactly as its author wrote it, without its
      proof. Generated and transported facts have no written signature. *)
}

module Presentation : sig
  type theory = t
  type t
  (** The read-only scope of a checked theory for printing declarations.
      It shares the exact syntax, nominal signature and visible fact cells,
      including deferred interpretation copies. It does not retain the
      checking environment, the joined theory or its import ancestry. *)

  val of_theory : theory -> t
  (** Capture the theory's current printing and declaration scope. *)

  val only_facts : (Ident.t -> bool) -> t -> t
  (** The scope with only the visible facts whose names satisfy the
      predicate. Whatever else it holds is unchanged. A fact table is most of
      what a scope keeps alive, so a scope that will print only some facts
      need not hold the rest. *)

  val with_facts_of : t -> t -> t
  (** [with_facts_of scope other] is [scope] holding the facts of [other]
      too, those of [scope] where both hold a name. Both must be scopes of
      one theory, narrowed by {!only_facts}: everything but the facts is
      taken from [scope]. *)

  val name : t -> Theory_name.t
  val signature : t -> Kernel.Signature.t
  val syntax : t -> Syntax_context.t
  val scope : t -> Namespace.t
  val find_fact : t -> Ident.t -> fact option
  (** Look up a canonical name and derive its values when first requested. *)

  val keyword : t -> Documentation.entity -> string option
  val documentation : t -> Documentation.entity -> Documentation.t option
  (** An interpretation copy shares its source fact's documentation. *)

  val bundle_notations : t -> Mixfix.t list
  val is_rule_set_name : t -> Ident.t -> bool
  val rule_sets : t -> fact list
end

type declaration =
  | Scope
  | Datatype of Datatype.group
  | Class of Type_class.t
  | Instance of Type_class.instance
  | Subtype of Subtype.t
  | Quotient of Quotient.t
  | Definition of Kernel.thm
  | Relation of Inductive.group

val create : ?codata:(module Codata.Package) -> ?nesting:(unit -> (module Datatype.Nesting)) -> datatype:(module Datatype.Package) ->
  type_class:(module Type_class.Package) -> tuple:(module Tuple.S) -> Environment.snapshot -> name:Theory_name.t -> t
(** [nesting] makes a fresh resolution of nested arguments for each theory
    as it starts, this one and each that imports it, so that each theory
    certifies its own container layers ([Datatype_nesting.Make.scoped]). *)

val deriving_obligation : t -> Derivation_spec.request -> Kernel.term
(** The invariance a [deriving] request at a comprehension type proves
    after [by] ({!Deriving.obligation}), its host's public map resolved in
    a scratch copy of the environment. *)

val name : t -> Theory_name.t

val signature : t -> Kernel.Signature.t

val environment : t -> Environment.snapshot
(** Immutable package and automation context for proof elaboration. *)

val forget_caches : t list -> unit
(** Drop what proof search has cached in these theories' states
    ({!Environment.forget_caches}), and so in every snapshot sharing those
    caches, visiting a state that consecutive theories share once. Nothing
    checked changes: later proofs rebuild them. *)

val scope : t -> Namespace.t

val with_scope : t -> Namespace.t -> t

val run : t -> (Environment.t -> 'a) -> t * 'a
(** Construct an extension with a fresh local builder. No state is installed
    globally, and failure cannot change the input theory. A recursive call
    the extension's definition passes through an operation that no visible
    container interface registers ({!Recursive_expression.Unregistered_map})
    is refused with the import it needs, naming the {!hidden} theories that
    register one. *)

val syntax : t -> Syntax_context.t
(** Include the parameterised definitions visible in the current locale and
    its interpreted views. Outside the locale, original constants take their
    explicit parameters; interpreted names expand to the instantiated terms.
    Asked again of a theory with the same state, bundles, definition views,
    locales and open locale, the calling domain returns the same value. *)

val quotients : t -> Quotient.t list
(** Quotient declarations visible in this theory, with their original
    projection, relation and kernel-checked laws. This inventory does not
    select representatives or provide an executable quotient representation. *)

val facts : ?distinctness:bool -> t -> fact list
(** Every fact, with its theorems. The theorems of a fact an interpretation
    transported are derived when first asked for, here as in {!fact}, so a
    caller that needs only names asks for {!fact_index}. A fact whose
    theorems cannot be derived is refused with {!Refusal.Refused}, saying
    which fact it is and where it was carried from. With
    [~distinctness:false] the distinctness rules a datatype derives from
    its index where they are first cited are left out, and none of them is
    derived: a reader that looks for what a constant computes, whose
    equations each have that constant at the head of their left sides, has
    no use for rules that only say two constructions differ. *)

val is_rule_set_name : t -> Ident.t -> bool
(** Whether a canonical name is that of a rule set this theory sees. *)

val rule_sets : t -> fact list
(** The rule sets this theory sees, each read as the fact of its members in
    the order of their first registration, as a citation reads it. *)

val fact_index : t -> (Ident.t * Source.range list) list
(** The canonical name and origins of every fact, in the order of {!facts},
    deriving no theorem. *)

val map_origins : (Source.range -> Source.range) -> t -> t
(** Relocate provenance after a source edit: the origins of facts, bundles,
    interpretations, documentation and notation, bundled notation included,
    and the complete scripts and captured declaration contexts of macros.
    Logical objects, signatures, namespace resolution and automation
    registrations are unchanged. One partial application preserves sharing
    of theory snapshots, metadata-map subtrees and syntax tables across all
    versions it relocates. Its scoped memo must be released after the batch;
    maps retain no links to replaced versions. *)

type macro = private {
  macro_name : Ident.t;  (** The canonical name. *)
  macro_script : Proof_script.t;
  macro_definition : t;
  (** The theory the script is read in: this one as it stood before the
      declaration, so that the script names what the declaring theory named,
      and cannot name itself or anything declared after it. *)
  macro_origin : Source.range option;
}
(** A proof method that is a script of other methods. *)

val define_macro : ?origin:Source.range -> t -> Ident.t -> Proof_script.t -> t
(** Declare a proof method that runs a script, in the current namespace, as
    a fact or a constant is declared: a call resolves the name as it resolves
    theirs.  Fails for a name already declared as a method macro.  Whether the
    script's methods and facts exist is for the proof layer to check, before
    the declaration is made. *)

val find_macro : t -> Ident.t -> macro option
(** A macro by its canonical name, without applying aliases. *)

val macro_names : t -> Ident.t list
(** The canonical names of the theory's macros, imported ones included. *)

val record_entity : t -> Documentation.entity -> t
(** Note a declaration made outside this module, such as an embedded OCaml
    module or proof method. Declarations made here are noted as they are made:
    facts as they are published (but not as interpretations transport them),
    constants and types as the signature grows, and classes, notation,
    bundles, locales and interpretations as they are defined. *)

val declared_since : t -> t -> Documentation.entity list
(** [declared_since before after]: what [after] declared that [before] had
    not, in declaration order. [after] must descend from [before] without an
    intervening import. *)

val declared : t -> Documentation.entity list
(** What the theory declared itself, in declaration order: not what it
    imported, nor the declarations its imports joined. *)

val newly_held : t -> Documentation.entity list
(** The facts, defined constants and bundles the theory holds beyond what
    its imports export: those it declares, and the copies it transports
    that no import holds, as when a fact declared in a locale crosses an
    interpretation an import made. *)

val declared_by : t -> Documentation.entity -> string -> t
(** Structure the command keyword that declared an entity, such as [theorem]. *)

val keyword : t -> Documentation.entity -> string option

val document : t -> Documentation.entity -> Documentation.t -> t

val documentation : t -> Documentation.entity -> Documentation.t option
(** A fact an interpretation transported shares its source's documentation. *)

val hidden_documentation : t -> Documentation.entity -> Documentation.t option
(** The documentation of a class, type or constant by the nearest {!hidden}
    theory that documents it: one reached only through a private import
    still resolves, and its documentation is its declaring theory's. The
    theories are found by the entity's name, not by reading each. [None]
    for any other kind. *)

val transported : t -> Documentation.entity -> bool
(** A fact in an interpretation's namespace, which it transported. *)

val resolve_entities : t -> Documentation.kind option -> Ident.t -> Documentation.entity list
(** The declarations a name denotes in the theory's scope, of the given kind
    or of every kind. A class shadows the type of the same name. *)

val find_fact : t -> Ident.t -> fact option
(** Look up a canonical fact name without applying aliases or lexical opens. *)

val resolve_fact : t -> Ident.t -> fact option
(** Resolve a fact or declaration member in the current namespace, or else a
    rule set ({!resolve_rule_set}), read as the fact of its members in the
    order of their first registration. In an open locale, a spelling under
    which an imported fact is declared reads that fact, not the instance of
    another fact that the locale has along sublocale edges no import makes
    visible: such an edge lends the locale only the names no imported fact
    has ({!label_aliases}). The instance is cited by the chain of its
    locale's parents. *)

val cite : t -> bound:World.t -> Ident.t -> (fact * Kernel.thm list) option
(** Resolve a fact as {!resolve_fact} does, for a citation in a proof at
    the grade [bound]: a rule set's members above it are left out, as the
    reasoner leaves out its rules above a goal's grade, and returned second,
    for a failure to name. A fact named on its own is cited whole, and its
    grade is checked at its use. *)

val declaration_origins : t -> Ident.t -> Source.range list
(** Where the declaration of a constant or type of this name was written:
    the origins of the first of its facts [def], [spec], [simps], [cases] and
    [range] that the name resolves to, as {!resolve_fact} resolves it, or
    none. *)

val resolve_rule_set : t -> Ident.t -> Ident.t option
(** Resolve, as {!resolve_fact} resolves a fact, the name of a rule set
    declared here or in a theory whose environment this one joins: its
    canonical name. *)

val resolve_attributes : t -> Attribute.t list -> Attribute.t list
(** The attributes with each rule set named as written resolved
    ({!resolve_rule_set}) to its canonical name; an unknown one is refused. *)

val resolve_procedure : t -> Ident.t -> string option
(** Resolve, as {!resolve_fact} resolves a fact, a name that a proof cites
    for a simplification procedure ({!Simp.cite_proc}), such as an
    enumeration's [T.distinct]: the procedure's name. *)

val unknown_fact : t -> Ident.t -> string
(** The refusal of a name where a fact's theorems are wanted and it resolves
    to none: that it names a simplification procedure, which only a
    simplifier section can cite ({!resolve_procedure}), or that it is
    unknown, naming the facts an open locale's parents provide by it when
    they differ ({!label_aliases}), and the theory that declares it when
    the loaded ancestry has it but no import makes it visible
    ({!hidden_note}). *)

val fact : t -> Ident.t -> fact
(** {!resolve_fact}, failing with {!unknown_fact} for a name that resolves
    to no fact. *)

(** {1 What the automation computes with}

    The arithmetic methods, the evaluator and the packages that decide
    closed comparisons all work from the same view of a theory: its
    operations, its [[algebra]] laws, its simpset and the dictionaries
    class inference gives. *)

val reflections : t -> Reflection_registry.t
(** Explicit checked reflection interfaces visible here. Reading the registry
    does not change the theory, register laws or install request state. *)

val dictionaries : t -> Dictionary_matching.dictionaries
(** The reasoner's class operations, coercions and instance equations, with
    a dictionary a rule leaves open settled by class inference, as the
    elaborator would insert it, and a coercion of an instance grounded by the
    instance's own superclass equations wherever its theory is in the
    ancestry ({!Dictionary_matching.with_unfoldings}). *)

val fact_simplifier : t -> Simp.simpset
(** The theory's own simpset, whose dictionaries settle a dictionary by
    class inference and ground a coercion of an instance by the instance's
    own superclass equations, as {!dictionaries} does: the simpset with
    which facts are transformed, as by [OF] and [simplified], and goals are
    closed up to their dictionaries. A fact a structured proof supplies by
    [OF] is thus settled as one a method's argument supplies, through an
    instance with a context where no superclass route reaches its class. *)

val algebra : ?support:bool -> t -> control:Search_control.t -> show:(Kernel.term -> string) -> Algebra_laws.environment
(** What the arithmetic methods compute with: the theory's operations,
    laws, simpset and {!dictionaries}, under [control], refusals printing
    terms by [show]. With [support], the laws, the simpset, the instances
    and the dictionaries' equations are joined with those of the {!hidden}
    theories, as {!support} joins their rules: what a package may
    use for its own closed side conditions, such as the premises a literal's
    law of injectivity puts on the literal, which the theory declaring the
    law could prove from its own imports. Without [support], that wider
    environment is the result's [ancestry], with which the numeral
    evaluator certifies closed arithmetic ({!Algebra_laws.with_ancestry}). *)

val simplifier : t -> control:Search_control.t -> Simp.simpset
(** The theory's simpset with the procedures that decide a comparison or an
    equality test of closed arithmetic over literals, and evaluate such
    arithmetic, before the numeral equations write it in successors:
    {!Evaluation.literal_comparison} and {!Evaluation.literal_arithmetic},
    tried early and citable by name, as in [simp only: literal_comparison];
    {!Evaluation.numeral_successor}, [numeral_successor], tried after the
    rules, by which a numeral meets the [Zero] and [Suc] patterns of a
    function's own equations; {!Bounded_expansion.procedure},
    [bounded_quantifiers], offered only, so that it applies where a proof
    cites it, which expands a quantifier bounded by a closed natural into its
    instances; and {!Literal_test.procedure}, [literal_equality], deciding an equation
    between closed literals of a type with an equality test, such as the
    premise ["x5" ≠ "x0"] of a default equation by literal patterns; and
    {!Literal_test.test_procedure}, [literal_test], deciding the equality
    test between closed literals, as a case by literals is evaluated at a
    literal. A rule leaving a dictionary open settles it by class inference. *)

val constant_equations : t -> string -> Kernel.thm list
(** A constant's own equations by their canonical name, such as [f.simps],
    declared in the theory's ancestry whether or not imported, and its code
    equations as [f.code] ({!Computation.equation_suffixes}), or [[]]: the
    [definitions] of {!computation}. *)

val computation : t -> simplifier:Simp.simpset -> Algebra_laws.environment -> Computation.environment
(** What [compute] evaluates with: the equations the imports make visible,
    found by name and remembered across the environments made from one
    partial application, the note naming the import that would make a
    hidden constant's equations visible, and [simplifier]. *)

val hidden : t -> (Theory_name.t * t) list
(** The theories of the loaded ancestry whose own declarations no import
    makes visible here, nearest first, each with those declarations as an
    importer keeps them in its ancestry: their facts, journal, rules,
    notation, documentation and definition views, but not their locales'
    facts and registrations, proof methods, bundles, instance reductions or
    command keywords, which only an import join reads. A diagnostic reads
    them to name the import that something needs. *)

val support : t -> Environment.snapshot * Kernel.thm Seq.t
(** What a structural method such as [cases] may consult for its own side
    conditions: the theory's {!environment} joined with the simplification
    and reasoning rules and the class instances of the {!hidden} theories,
    and the theorems of every fact of the loaded ancestry that can be
    derived, the theory's own first, by name, then the hidden theories' in
    the order of the theories' names and each theory's facts by name,
    however the imports reach them; each fact, the theory's own as well as a
    hidden theory's, is derived only when the sequence reaches it, so a
    search that stops early, or never reads the sequence, derives no more.
    Only the method's
    internal support widens: a name the user writes still resolves under
    the imports alone, and automation the user invokes sees only what they
    make visible. *)

val support_concluding : t -> Environment.snapshot * (Kernel.term -> Kernel.thm Seq.t)
(** {!support}'s environment, and for a closed term [d] the theorems of its
    sequence whose conclusion, beneath its quantifiers and premises, applies
    a term that is [d] up to bound names, as [⊢ ∀x. p x ⇒ d u] does: the
    same theorems in the same order, found by an index of each theory's
    facts by the constant leading that term rather than by reading every
    theorem. The visible facts are derived and indexed all together when
    the sequence is first read, and a hidden theory's when the sequence
    first reaches that theory, so a search that never reads it derives
    none; each index is kept for the next search, a hidden theory's built
    uncharged. *)

val hidden_facts : t -> Ident.t -> (Ident.t * Theory_name.t) list
(** Facts of {!hidden} theories that a name could mean, with the theory
    declaring each: the name itself, or any qualification of it. *)

val hidden_note : t -> Ident.t -> string
(** For a name of {!hidden_facts}, a clause naming where it is declared and
    the import that would make it visible, beginning ["; "]; otherwise the
    empty string. *)

val hidden_constants_note : t -> Kernel.term list -> string
(** A clause, beginning ["; "], naming each constant of the terms that a
    {!hidden} theory declares and that theory, with the import that would
    make it visible; the empty string when there is none. An instance's
    equations name the instances behind its superclasses, and imports are
    not transitive, so a term can reach a constant whose laws are not
    visible here while displaying exactly as a visible one does. *)

val hidden_constants : t -> string -> (Ident.t * Theory_name.t) list
(** Constants of {!hidden} theories that a written name could mean, with
    the theory declaring each: those whose canonical name is a qualification
    of the name that spells at least the constant's name within its theory,
    so that importing and opening the theory would make the name reach it.
    A member of a declaration, such as an enumeration's [bool.index], is one
    only for a name that spells the member's path, never for [index] alone.
    Elaboration reads such a name as a variable, since no import makes the
    constant visible. A constant a package generates only to build a
    declaration ({!Generated_name.is_internal}), such as a datatype's
    recursion graph, is never one. The constants are gathered once for each
    loaded ancestry. *)

val constant_interface : t -> Ident.t -> Kernel.simple_type
(** The type of a constant of the theory as a text writes it: with the
    arguments of its automatic dictionaries omitted. *)

val hidden_constant_hint : ?ty:Kernel.simple_type -> ?flexible:Kernel.simple_type list ->
  ?observed:Kernel.simple_type * Kernel.simple_type list -> ?misread:bool -> t -> string -> string option
(** For a name of at least three letters that elaboration bound as a
    variable and that names {!hidden_constants}, a sentence saying so and
    naming the theories that declare the constant, to import; failing
    those, for a constant of an imported theory that is not opened, which
    the name alone does not reach and which no package generated only to
    build a declaration, a sentence naming the theory to open and
    the qualified spelling that reaches the constant; failing those, for a
    word literal of a notation a {!hidden} theory declares, as [notb] is of
    the Booleans' negation, a sentence naming the theory, to import; failing
    those, for a compound name, written with an underscore, that a theory of
    the workspace outside the ancestry declares as a constant (see
    {!import}'s [workspace]) whose type the [observed] type of the variable,
    with its [flexible] inference variables, could specialise to, a sentence
    naming that theory, to import; without [observed] no such constant is
    named, since the type alone tells a forgotten import from a variable
    that shares a constant's name; [None] otherwise. When [ty] is supplied, only constants compatible with that
    completed inferred type are named. Its [flexible] inference variables
    may specialise; written and fixed type variables remain rigid. A [ty]
    that is a bare type variable, flexible or not, is compatible only with
    a constant whose type is itself a bare type variable: a use at no type
    in particular is no evidence of a constant of a more particular type.
    The constant's automatic dictionary arguments are omitted for this
    comparison. [misread] says that the use rules a variable out, as a
    termination relation, which may mention only the fixed parameters,
    does: a name of any length is then sought, and the workspace's constants
    are sought for a single word as for a compound name. *)

val registered_containers : t -> string list
(** The qualified names of the type constructors for which the theory itself
    registers a container interface, as [Data.List.Container] does for
    lists: not those its imports register. A workspace indexes them, so that
    a nested datatype refused for want of a container can name the theory
    to import ({!workspace}). *)

val hidden_type_hint : t -> string -> string option
(** For a lowercase Latin name that elaboration bound as a type variable,
    when a theory of the loaded ancestry that no import makes visible
    declares a type of that name, a sentence naming it, to import; failing
    that, when an imported theory that is not opened declares one, a
    sentence naming the theory to open and the qualified spelling that
    reaches the type; failing those, when a compound name, written with an
    underscore, is the name of a type that a theory of the workspace outside
    the ancestry declares (see {!import}'s [workspace]), a sentence naming that
    theory, to import; [None] otherwise. *)

val locale_name_hint : t -> string -> string option
(** For a name that elaboration bound as a variable and that names a locale
    in scope, a sentence saying that a locale is not a term, so that a
    statement cannot assume its instance, and how one is stated: in the
    locale's context, or in a locale composed of the instances as named
    parents; [None] otherwise. *)

val hidden_constant_note : ?locales:bool -> t -> string -> string
(** For source text that failed to elaborate, clauses of
    {!locale_name_hint}, unless [locales] is false (default true), as where
    the text is a locale's declaration, reopening or interpretation, which
    name locales where they are meant, and failing that of
    {!hidden_constant_hint}, for its words that resolve to no constant here;
    and, for a word that resolves to the selector of a named field of a
    datatype or structure, a clause saying that it is that function and
    not a variable, which a [fixes] declaration would make it. Each begins
    ["; "]; empty when there are none. *)

val notation_note : ?found:string -> ?near:string -> t -> string -> string
(** For source text that failed to elaborate or to parse, a clause naming a
    notation that is not in scope here although the text writes every literal
    of it, one of them a word, as [if x == 0 then 0 else x] writes [if],
    [then] and [else], or one of them a symbol of several characters that no
    notation in scope writes, as [x <? y] writes [<?], which is then read as
    [<] and [?]: the namespace to open, or the theory to import openly
    when it is one of {!hidden} or, failing those, when a theory of the
    workspace outside the ancestry declares it (see {!import}'s
    [workspace]) by a word literal, as [Function.Basic] declares [let x = a
    in b]; it begins ["; "], and is empty when there is none. [found], the
    token at which a parse failed, further restricts the clause to a
    notation that has a literal spelt so, as [let y = x in y]
    fails at [=] where only a binding [let y ← p in q] is in scope, or one
    that writes a symbol so split, which may fail anywhere after it. [near],
    the lines at which elaboration failed, restricts it to a notation that
    has a literal written there, the text then being the whole command,
    which writes the rest on other lines, as an [if] does whose [else]
    follows on the next. *)

val missing_notation : ?found:string -> ?near:string -> t -> string -> (string list * string) option
(** The notation {!notation_note} names, if it names one: the spellings of
    the literal it opens with, none when it opens with an argument, and the
    clause. *)

val publish : ?origin:Source.range -> t -> Ident.t -> Kernel.thm list -> t
(** Publish an already checked, closed fact bundle. Reject duplicates, empty
    bundles, foreign signatures, hypotheses and escaping term variables.
    Lemma commands additionally validate their target through {!Proof_state}. *)

val publish_values : ?origin:Source.range -> ?written:Source.range -> t -> Ident.t -> Fact_value.t list -> t
(** Publish checked facts with case metadata; applies the same closure and
    signature checks as [publish]. Interpretations transport each annotation
    alongside its theorem. [written] records the checked declaration signature
    for user-facing presentation; generated and transported facts omit it.
    The namespace below an interpretation prefix is
    reserved for the facts it transports, so a name inside it is rejected
    here rather than conflicting with a later transported fact.
    Two facts of one name are the same fact when their theorems have
    alpha-equivalent statements and the same grades and their case metadata
    agree ({!Locale.equivalent_theorems}); binder names and proofs are not
    compared. Facts reached along several interpretation routes, and facts
    joined by an import, must be the same in this sense. *)

(** The tuples the theory's packages represent several values with. *)
val tuple : t -> (module Tuple.S)

val containers : t -> Environment.t -> name:Ident.t ->
  (hole:Kernel.simple_type -> Kernel.simple_type -> Datatype_registry.nesting) option
(** [containers theory environment ~name]: the certification of a container
    type in its parameter [hole], as a datatype's nested argument is
    certified, its declarations under [name]'s internal namespace in
    [environment]; [None] where the theory resolves no containers. Well-founded
    recursion reads the calls of a function a registered map applies
    through it ({!Well_founded_definition.analyse}). *)

val type_class : t -> Ident.t -> Type_class.t
(** A declared class, by its canonical name. The class package's own value
    cannot travel in {!Syntax_context.t}, which a parse sees, without closing
    a dependency cycle, so the theory keeps it beside its facts. *)

val find_type_class : t -> Ident.t -> Type_class.t option
(** {!type_class}, with [None] for a name that declares no class here. *)

type instance_reduction = private {
  instance_name : Ident.t;
  instance_constant : Kernel.term;
  operation_constants : Kernel.term list;
  computation_equations : Kernel.thm list;
  declaration_origin : Source.range option;
}
val instance_reductions : t -> instance_reduction list
(** Actual declared instances and their canonical method/superclass computation
    equations, in name order. These are the package's original unfoldings,
    without the implementation-body equations appended to the published fact
    group. Private imports are not re-exported. The metadata grants no proof or
    execution authority: consumers must check actual identities, closure,
    signature admission and their selected world against the checked equations. *)

val obligation : t -> Instance_spec.t -> Kernel.term
(** What an instance must prove: its class's laws at the operations it
    supplies. An instance states nothing of its own, so this is computed from
    the declaration rather than quoted from the source. *)

val apply : ?origin:Source.range -> ?bundled:bool -> t -> Command.t -> t * declaration
(** Execute a parsed command. [bundled] says the command is a member of a
    bundle being checked, the only place a notation of slots alone
    ({!Mixfix.juxtaposition}) may be declared. *)

val apply_specification : ?origin:Source.range -> ?defaults:Ident.t * Type_default.default list ->
  t -> Specification_spec.t -> Kernel.thm -> t * Kernel.thm
(** {!apply} of a {!Command.Specification}, with [defaults] as a
    {!Command.Defaulted} around it would give them, returning the theorem
    that specification command always defines. *)

val register_type_defaults : t -> Ident.t -> Type_default.default list -> t
(** Record the defaults a declaration gives its constant's type variables,
    once the constant is declared, as {!apply} does for a
    {!Command.Defaulted} declaration. *)

val execute : t -> string -> t * declaration
(** Parse a command against this immutable theory, then execute it. *)

val parse_term : t -> string -> Kernel.term

val parse_statement : t -> string -> Statement.t

val allowance : World.t
(** The default source proof bound: [I]. Stronger bounds must be written
    explicitly. *)

val execute_source : t -> Source.t -> (t * declaration, Diagnostic.t) result
(** Parse and execute one command, retaining source identity in diagnostics. *)

val import : ?control:Search_control.t -> ?workspace:workspace ->
  name:Theory_name.t -> t -> t list -> t
(** Start a named theory from an explicit base and checked imports. The base
    is joined whole; of each import, what it exports: its own declarations
    and, along its public imports, transitively, theirs. A theory built by
    {!create} rather than [import] exports all it has. A
    private import of an import is invisible: none of its facts, instances,
    automation rules, notation, locales, bundles, proof methods, definition
    views, interpretations or documentation is joined. The kernel signature
    alone, with the datatype and class registries that describe its types,
    comes whole from every import, as the theorems joined mention its
    constants. The join is commutative and idempotent: import order grants
    no lookup or automation priority. It is not associative: a theory that
    joins two imports exports only what it declares and re-exports, so
    importing it is not importing them. Shared
    ancestors coalesce; independently declared same-spelling symbols conflict.
    A theory reached more than once must be one check of it: each check
    declares its symbols afresh, so two checks of one theory, as when its
    source changed between them, are rejected by name: where an import
    reaches several theories so, the least of their names, whatever the
    order of the imports.
    Facts, classes, locales, bundles, definition views and interpretations
    agree when they are equivalent in the sense of {!publish_values}.
    Sublocale interpretations joined from different theories must not form a
    cycle; one that does is rejected with the interpretations along it.
    A sublocale belongs to the locale it interprets into, so declarations
    also cross the sublocale interpretations of the ancestry that no import
    makes visible: a definition or fact of a locale joined here reaches each
    instance of it in a locale joined here, along a path of sublocales that
    theories outside the imports declared. Global interpretations of the
    ancestry stay invisible.
    What an import carried across an interpretation and exports is joined,
    not recomputed. What it carried across for itself, as when it imports
    the interpretation privately, it does not export, and that is carried
    across again here. The join carries nothing along a sublocale of the
    ancestry that leads to no locale joined here. [control] is polled
    throughout.
    Imported open/alias directives do not escape their original scopes; only
    the imports' public re-exports (see {!Namespace.import}) are joined. When
    the prelude is among the ancestors, a theory outside it opens the prelude
    pervasively ({!Namespace.pervade}).

    [workspace] says which constants, types and notations the workspace's
    other theories declare, which the ancestry may not contain at all. It
    lets a diagnostic ({!hidden_constant_hint}, {!hidden_type_hint},
    {!notation_note}) tell the author that a theory was never imported,
    although nothing loaded it. It
    defaults to the base's, and a base built by {!create} knows none. *)

val for_importers : t -> t
(** What {!import} and {!join} read of a checked theory, and nothing else:
    its name, scope, interpretations, locale specifications and ancestry,
    and what it exports with their join, computed now from the whole theory
    and kept with the view. Importing the view joins exactly what importing
    the theory would. The environment is the theory's own, as its exports
    have it; its facts, documentation and the other tables its imports
    joined are gone, so that a loader keeping a theory only for its
    importers keeps a fraction of it. The view is no context to check or
    elaborate in. *)

val join : ?control:Search_control.t -> t -> t list -> t
(** Join further checked imports into a theory in progress, as {!import} joins
    them, keeping its name, lexical scope, open namespaces and what it has
    declared since its own imports ({!declared_since} still relates it to its
    ancestors). The imports' public re-exports are added to its scope; nothing
    is opened but the pervasive prelude, which {!import} would open too; other
    opens are the business of the [import] command that follows. What the
    theory had before counts as joined: it no longer exports it.
    Rejected inside an open locale context, whose saved outer environment
    would not see the imports. *)

val define_locale : t -> Ident.t -> Locale.t -> t
(** Register a hypothetical context without adding constants or axioms. *)

val resolve_locale : t -> Ident.t -> (Ident.t * Locale.t) option
(** Resolve a locale and return its canonical name and specification. *)

val locale : t -> Ident.t -> Ident.t * Locale.t
(** {!resolve_locale}, failing with [unknown locale] for a name that
    resolves to no locale. *)

val locale_names : t -> Ident.t list
(** Canonical names of the declared locales, in name order. *)

val target : t -> (Ident.t * Locale.t) option
(** The currently opened locale context, if any. *)

val enter_locale : t -> Ident.t -> t
(** Open or reopen a locale namespace and its hypothetical proof context.
    Definitions declared there abstract all parameters into conservative global
    constants. Their local views and equations propagate with interpretations;
    leaving the locale retains the constants but restores the outer environment.
    Theorem attributes and [declare] registrations are retained in the locale
    and reactivated with their actual hypotheses whenever it is reopened. *)

val local_facts : t -> (string * Kernel.thm list) list
(** Specialise the target's exported templates in its hypothetical context.
    Each template appears once, under its name relative to the locale; it
    was localised when it was added, not on every call. *)

val restrict_local_facts : t -> citing:string -> t
(** In an open locale, restrict the facts {!local_facts}, {!local_values} and
    {!prepare_local_facts} localise to those the text [citing] can cite, so
    that checking a command does not derive the thousands of facts a locale
    with many ancestors has, of which a proof cites a few. A fact is cited by
    its label, which ends in the name it has in its locale, or by its
    statement in quotation marks; a text with one of those can cite any, and
    nothing is restricted. A method, as in Isabelle, reads only its goal's
    premises and the facts chained into it, so a fact that is not cited by
    name is never read. A theory outside a locale is unchanged. The
    restriction is that of one command: {!unrestrict_local_facts} lifts it
    from the theory the command produces. *)

val local_fact_count : t -> int
(** The facts the open locale holds, whether or not {!restrict_local_facts}
    leaves them to be localised; none outside a locale. *)

val unrestrict_local_facts : t -> t
(** The theory with every fact of its open locale again to be localised. *)

val profile_local_values : now:(unit -> float) -> phase:(string -> float -> unit) ->
  count:(string -> int -> unit) -> (unit -> 'a) -> 'a
(** Observe the local value work of the command running on this domain.
    Stage timings exclude nested stages. Also report attempted deferred
    computations, published outcomes and computations that lost a race.
    No values, source text or theorem identities are retained by the profile. *)

val prepare_local_facts : t -> (string * string) list * (unit -> (string * Kernel.thm list) list)
(** Compute the open locale's label aliases and return a reader for the local
    facts of the same theory snapshot. The reader reuses those aliases and
    forces the local forms only when called. *)

val local_values : t -> (string * Fact_value.t list) list
(** Localised templates retaining their surviving case metadata. A template
    of an unlabelled parent, or under a namespace of the locale that the
    scope opens, appears under its shorter name too ({!label_aliases}). *)

val label_aliases : t -> (string * string) list
(** In an open locale, the other names its facts and assumptions are known
    by, each with the label it stands for.

    Its parents lend some. A parent's members include those of its own
    unlabelled parents, through any depth: the label [P.Q.rest] of a fact
    two unlabelled parents down is also known as [rest], [P.rest] and
    [Q.rest], and as [L.rest] and [L.Q.rest] for a parent labelled [L]. A
    name is not given when the locale has its own, nor when several parents
    at the same depth provide different facts by it; the nearest parent
    otherwise provides it, and a fact reached along several routes is one
    fact. So are facts whose statements differ only in the routes of class
    coercions to one instance, as a vector space's and an inner product
    space's semimodule structure reach the semiring of the reals: they
    agree once each route is the canonical one the coherence laws lead to,
    and the name stands for one stated at the canonical routes.

    Its own namespaces shorten others, as they shorten the names of terms:
    where the scope opens the namespace of an interpretation [P] of the
    locale, possibly nested, or is inside it, the label [P.rest] is also
    known as [rest], when the scope reads [rest] as that fact
    ({!Namespace.lookup}) and the locale and its parents give no other fact
    that name. A name the scope reads as an enclosing namespace's fact, or
    finds in several opened namespaces, is not given, and the citation
    resolves it as any other. A name qualified by the locale itself is never
    one of these: [L.fact] in the context of [L] names the exported theorem,
    quantified over the locale's parameters. *)

val locale_labels : t -> string list
(** The labels by which the open locale lends a proof its assumptions and
    facts: its assumptions' labels, its facts' names relative to it and the
    other names of {!label_aliases}, each once. As in Isabelle, a label
    of the proof's own, whether a premise of the declaration or a fact the
    proof binds, shadows one, as it would a theory's fact: the locale's
    fact or assumption is still cited by its statement, [‹p›], and the
    exported fact by its qualified name. *)

val copy_note : t -> Ident.t -> fact -> (string * Ident.t) option
(** In an open locale, for a citation written as the name that resolved to
    [fact], a fact an ancestor locale declares, which keeps that locale's
    assumptions as premises: a clause naming the open locale's own copy of
    it, whose assumptions the context discharges, with the shortest spelling
    that cites the copy, its label or one of {!label_aliases}. A method that
    fails with the generic fact names the copy ([Proof_method]). [None]
    outside a locale, for a fact of the open locale, and for a fact of which
    the locale holds no copy. *)

val interpret : ?origin:Source.range -> t -> prefix:Ident.t -> source:Ident.t ->
  arguments:Kernel.term list -> goal:Tactics.goal -> Kernel.thm -> t
(** Certify an interpretation and transport existing and future locale facts,
    dormant bundles and theorem registrations, including import joins.
    Inside a locale, export under that target's assumptions and parameters.
    Unindexable instances of simplifier and reasoner rules are ignored; malformed
    congruence or calculation instances reject the operation transactionally.
    Reject cycles in the sublocale propagation graph. The prefix is relative
    to the current namespace, whatever its number of components: inside a
    locale, [PA.PL] names the member [PA.PL] of that locale. Every component
    must start with an uppercase letter. The locale's existing templates
    cross only the new interpretation; earlier interpretations of the same
    locale are not traversed again. *)

val registration_theorems : t -> Ident.t -> Kernel.thm list
(** Resolve a declaration's fact in the current context, specialising locale
    templates and retaining the hypotheses of locale assumptions. Global facts
    remain unchanged. This does not register or publish anything. *)

val registered_fact : t -> Ident.t -> Ident.t option
(** The canonical name of the theory fact a declaration's name resolves to,
    as {!registration_theorems} resolves it; [None] for a fact local to the
    open locale or a name that resolves to nothing. *)

type registration_refusal = Registration_limit | Registration_context_changed | Registration_ancestry_changed

val iter_registration_changes : ?max_items:int -> ?poll:(unit -> unit) -> origin:t -> t ->
  (Attribute.t -> Kernel.thm -> unit) -> (unit, registration_refusal) result
(** Observe new global theorem registrations, newest first, stopping at the
    physically shared [origin] prefix. Unchanged inherited entries cost O(1),
    never a scan of the imported registry. Locales must be the unchanged map;
    other ancestry/context changes refuse. At most [max_items] new entries
    (default 4096) are exposed, with cancellation polling before each.
    Callback exceptions propagate. This is an ephemeral declaration-ledger
    view, not proof authority or complete package/runtime-index equivalence;
    callers must not retain theorem graphs for persistent metadata. *)

val registration_environment_unchanged : origin:t -> t -> bool
(** Constant-time identity check of underlying persistent registration,
    package, syntax, namespace, lexical and ancestry roots. This avoids the
    fresh wrappers constructed by {!environment} and automatically covers
    every field of the persistent environment snapshot. Facts, declaration
    journal, documentation, keywords and the recomputable export cache are
    excluded and must be checked separately. Rebuilt but equivalent roots
    conservatively return [false]; this is not semantic equality. *)

val include_bundles : ?local:bool -> t -> Ident.t list -> t
(** Activate captured declarations transactionally. By default, theorem
    registrations become persistent in the current theory or locale; notation
    remains lexical. Inside a [namespace ... end] block, inclusion is lexical
    as it is in a proof: registrations and notation are active in
    {!environment} and {!syntax} until the matching [end] and are never
    registered persistently. [local:true] activates both only in the returned snapshot,
    as required inside proofs. Locale bundles require their owning context or
    a checked interpreted instance. Proof-local bundles cannot be included into
    a persistent theory context. *)

val define_bundle : ?origin:Source.range -> ?local:bool -> ?resolve:(Ident.t -> Kernel.thm list option) -> t -> Ident.t -> Command.t list -> t
(** Capture resolved fact registrations and notation in a reusable declaration
    bundle. Included bundles are expanded at definition time. Validation uses
    a private environment; definition does not activate the declarations.
    Locale bundles are closed templates propagated through checked interpretations,
    including later declarations and import joins. Rigid notation templates keep
    their canonical identity; captured parameters and term views are substituted
    by the certified interpretation and receive instance-specific notation names.
    Captures must be closed globally or use only the owning locale's parameters.
    Notation activates only on inclusion and remains lexical. A notation
    keeps the declaration it was located at, if any, and is otherwise
    located at the bundle's [origin].
    With [local:true], [resolve] may supply proof-local facts, retaining their
    hypotheses and variable context. Such bundles cannot be exported or imported.
    Names are scoped and imported bundles must agree. *)

type bundle_scope = Global_bundle | Locale_bundle of Ident.t | Proof_bundle
type bundle_info = private {
  bundle_name : Ident.t;
  bundle_scope : bundle_scope;
  registrations : (Attribute.t list * Kernel.thm list) list;
  notations : Ident.t list;
  notation_declarations : Mixfix.t list;
  bundle_origins : Source.range list;
}
(** Read-only bundle descriptions. Within the owning locale, theorems retain
    their actual local hypotheses; elsewhere they remain closed templates.
    [notation_declarations] retains each notation's checked source origin and
    expansion; [notations] is its convenient list of names. Origins refer to
    the defining bundle, including for interpreted copies. *)

val bundle_names : t -> Ident.t list
(** Canonical names of bundles usable in this context, in sorted order. *)

val bundle_notations : t -> Mixfix.t list
(** The notation declared in every bundle the theory has, whatever context
    using the bundle requires: a locale's bundles as well as global ones,
    interpreted copies included, each with the origin of the notation it
    copies. *)

val find_bundle : t -> Ident.t -> bundle_info option
(** Resolve a bundle without activating it. This also describes bundles that
    require another locale; callers can explain the required scope to users. *)

type locale_parent = {
  prefix : Ident.t;
  labelled : bool;
  source : Ident.t;
  type_arguments : (string * Kernel.simple_type) list;
  arguments : Kernel.term list;
  origin : Source.range option;
}

val locale_arguments : t -> fixed:Kernel.term list -> name:Ident.t -> type_arguments:(string * Kernel.simple_type) list -> Locale.t -> Kernel.term list -> Kernel.term list
(** The complete arguments of an instantiation of the named locale from its
    term arguments, one per parameter that is not a class dictionary. Each
    dictionary of a [fixes α : {c}] is implicit: it is resolved at the type
    the term arguments or explicit named [type_arguments] give its class,
    from the declared instances and the dictionaries of [fixed] and of the
    arguments' own variables. Named caller types remain rigid and participate
    in the same simultaneous constraints as the term argument types. *)

val check_locale_parent : t -> parameters:Kernel.term list -> locale_parent -> Ident.t * Locale.instance
(** Resolve and instantiate one parent of a composition, checking its prefix
    and that its arguments use only the given parameters. Callers holding the
    parent's source range use this to locate its errors there. *)

val obligation_explanation : t -> fixed:Kernel.term list -> Locale.instance -> string
(** The instantiated assumptions an interpretation must prove, one per line
    with its label, for a diagnostic about a failed interpretation proof.
    They print as the goals of that proof do, whose context is [fixed]. *)

val compose_locale : ?opening:bool -> t -> Ident.t -> parameters:Kernel.term list ->
  assumptions:(string * Kernel.term) list -> locale_parent list -> t
(** Define a locale whose context includes each parent's instantiated assumptions
    under its prefix, followed by the new assumptions. Parameters must explicitly
    cover every free argument variable. Parent facts and later extensions are
    transported through checked interpretations, preserving proof dependencies.
    [opening] leaves the new context open; otherwise the caller's scope is restored.
    Composition is hypothetical and adds no signature declarations or axioms.
    Opened with no [assumptions] of its own, the composition is the context
    in which a header's assumptions are read, as the body's statements are:
    the parents' definitions at the given arguments, their notation and the
    labelled parents' prefixes are in scope there. *)

val recursion_fact : t -> string -> Kernel.thm
(** The one theorem of a fact a recursion package cites by its qualified
    name, failing if the name is not a single theorem. *)

val finish_recursion : ?origin:Source.range -> ?control:Search_control.t -> ?simp:bool -> ?literals:bool -> t ->
  Definition_spec.t -> bound:World.t -> Well_founded_definition.prepared -> Kernel.thm -> t * Kernel.thm
(** Finish a prepared well-founded definition, its termination proved within
    the grade [bound] the declaration requests, and publish its checked equations,
    computation rules, induction principle, and uniqueness certificate.  With
    [simp] false, as [fun f [simp del]] asks, the equations do not join the
    simplifier. With [literals], for a definition by literal patterns, its
    equations are stated by their literals, as a structural one's are. *)

val finish_mutual_recursion : ?origin:Source.range -> ?control:Search_control.t -> ?simp:bool -> t ->
  Definition_spec.t list -> bound:World.t -> Mutual_definition.analysis -> Well_founded_definition.prepared -> Kernel.thm ->
  t * Kernel.thm
(** Finish functions defined together along the order of a [termination]
    clause, the tupled function's analysis prepared at that order and its
    obligation proved within [bound], and publish each one's equations, induction and
    case rules and the first one's joint induction rule. *)

(** {1 Theory images} *)

val write_image : Image_codec.writer -> t -> unit
(** Record what a checked theory has beyond the theory its imports joined:
    its final scope, the registrations its environment logged, and its new
    or changed facts, definition views, registrations, bundles, instance
    reductions, type classes, quotient types, locales and their templates,
    interpretations and the registrations they carried, proof methods (each
    with the theory it was defined in, recorded alike, and its script by its
    source range), journal, documentation and keywords.  Raises
    {!Image_codec.Unsupported} for a theory that ends inside a namespace or
    locale, has withdrawn an entry its imports had, or made a registration the
    environment cannot replay. *)

val read_image : Image_codec.reader -> t -> t
(** The theory {!write_image} recorded, over the theory its imports joined,
    which must be the join the theory was checked from, leaving the reader
    after it.  The reader's
    signature makes the image's declarations; the environment replays the
    logged registrations, computing each described procedure again from
    what its description names. *)

val export_join : ?workspace:workspace -> name:Theory_name.t -> t -> t list -> t
(** [export_join ~name base theories] is what {!export_view} gives of the
    join {!import} makes of [theories] over [base], made without joining
    their facts and registrations or transporting anything: what stays
    whole of the snapshots, the classes and quotients, the interpretations,
    the sublocale edges, the locales with their specifications alone, what
    each theory exports and the ancestry. A theory's image read over it
    gives the theory's own declarations, as over {!export_view} of its
    join, without the imports' facts having been joined. *)

val view_alike : t -> t -> (unit, string) result
(** Whether an {!export_join} holds what {!export_view} of the
    corresponding join holds, compared by name and in order, theorems
    structurally, or else what differs. *)

val join_alike : t -> t -> (unit, string) result
(** Whether two joins of the same imports hold alike what {!Environment.difference}
    keeps whole, registrations, facts, definitions, proof methods, bundles,
    classes, quotients, interpretations, sublocale edges, locales with
    their templates, documentation, imports and ancestry, each by name and
    in order, or else what differs: {!import} over theories whose own
    declarations were read over an {!export_join} against {!import} over
    the theories installed. *)

val export_view : t -> t
(** What a theory's own declarations are read over, in place of the
    theory its imports joined, to read its image without its imports: the
    join with none of its facts, registrations, bundles, proof methods,
    instance reductions, documentation or keywords, and its locales with
    their specifications alone, keeping what {!Environment.difference}
    keeps whole, the classes, the quotients, the interpretations and the
    sublocale edges. *)

val exported_alike : t -> view:t -> t -> (unit, string) result
(** [exported_alike theory ~view rebuilt] is whether [rebuilt], the
    theory's image read over [view] ({!export_view} of the join it was
    checked from), declares what the theory declares itself ({!own}), alike
    and in the same order, or else names what differs. *)
