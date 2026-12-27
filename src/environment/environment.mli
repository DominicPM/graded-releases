(** Explicit, locally owned declaration construction. Immutable snapshots are
    safe to share; builders are confined to one construction at a time. *)

(** A named field of a datatype or structure, by its selector and update
    and their laws. *)
type selection = {
  select : Kernel.term;  (** [x : T → τ]. *)
  update : Kernel.term;  (** [with_x : τ → T → T]. *)
  select_laws : Kernel.thm list;
      (** A datatype's [⊢ ∀args. x (Cᵢ args) = a_kᵢ] at each constructor; a
          structure's one law at its construction. *)
  update_laws : Kernel.thm list;
      (** A datatype's [⊢ ∀e args. with_x e (Cᵢ args) = Cᵢ args[kᵢ := e]] at
          each constructor; a structure's update definition. *)
}

type citation = Citable | Uncitable
(** Whether a proof may name a simplification procedure, as it names a fact. *)

type unusable_rules = Refuse_unusable | Ignore_unusable
(** What registration does with a simplifier or reasoner rule that automation
    cannot use: report it and change nothing, or leave it out. Written
    declarations refuse; certified morphisms of them may specialise a rule to
    one with no search pattern and leave it out. *)

(** A simplification procedure described by what it is computed from, so
    that a replay can compute it again. *)
type procedure =
  | Distinctness of Ident.t
      (** The distinctness procedure of the datatype registered under the
          name, which derives it from an index: an enumeration, or a
          datatype indexed by its eliminator. *)
  | Field_selection of { datatype : Ident.t; fields : selection list; eta : Kernel.thm option; field : int; overwrite : bool }
      (** The procedure computing a selector of an update of the named
          fields of the datatype registered under the name, or with
          [overwrite] an update of an update, for the field at that index,
          with the datatype's eta law if it has one. *)
  | Structure_selection of { construct : Kernel.term; fields : selection list; field : int; overwrite : bool }
      (** The same procedures of a structure, built by [construct]. *)
  | Enumeration_equality of { constructors : Kernel.term list; equations : Kernel.thm }
      (** The procedure evaluating a derived equality test between two of an
          enumeration's constructors, by the simplifier of the environment
          it is registered in, from the test's equations
          [⊢ ∀x. test C x = …] at its first argument. *)

(** A registration, as a builder performs and records it.  Each is applied
    exactly as the function of the same purpose below applies it. *)
type operation =
  | Code of Code_registry.entry
  | Reflection of Reflection_registry.entry
  | Target_mapping of Target_mapping_package.t
  | Container_interface of Container_interface_registry.entry
  | Derivation of Derivation_registry.registration
  | Derived of Derivation_registry.result
  | Mixfixes of { activate : bool; mixfixes : Mixfix.t list }
  | Datatype of Ident.t * Datatype_registry.t
  | Fields of Ident.t * Datatype_registry.fields
  | Subterm of Ident.t * Datatype_registry.subterm
  | Codata of Ident.t * Codata_registry.t
  | View of Codata_view.t
  | Class of Class_registry.t
  | Instance of Class_registry.instance
  | Dictionaries of Ident.t * Ident.t list
  | Simps of Kernel.thm list
  | Opened_simps of Kernel.term list * Kernel.thm list
  | Procedure of { citation : citation; name : string; key : string option; operand : string option;
                   procedure : procedure option; conversion : Simp.simpset -> Conversion.conversion }
      (** A procedure with a description is computed again from it in a
          replay; one without cannot be replayed from a record. *)
  | Congruences of Kernel.thm list
  | Rules of { kind : Attribute.t; theorems : Kernel.thm list }
  | Rule_set of Ident.t
      (** The declaration of a rule set, by its canonical name, which has
          no members until facts are registered in it ({!declare_rule_set}). *)
  | Registered of { unusable : unusable_rules; attributes : Attribute.t list; theorems : Kernel.thm list }
  | Pattern of Pattern_alias.entry
  | Type_defaults of Ident.t * Type_default.default list
  | Type_alias of Type_alias.entry
  | Retained of { name : Ident.t; dictionaries : Ident.t list; code : Code_registry.entry option; simp : Kernel.thm option }
      (** What a locale definition keeps outside the locale ({!retain}). *)

type checked
(** A snapshot whose registries have been checked against its signature. *)

type unchecked
(** A snapshot with a registry or signature that has not been so checked. *)

type reconstruction = ..
(** What a package rebuilt from registered metadata by declaring and proving
    it again, kept so that one theory does not rebuild it twice: each
    package that keeps one adds its own constructor. *)

type 'validity state = private {
  syntax : Syntax_context.t;
      (** The signature, notation, datatypes, classes and derivations. *)
  simplifier : Simp.simpset;  (** The default simpset. *)
  reasoner : Rules.ruleset;  (** The classical reasoner's rules. *)
  calculation : Calculation_rules.t;
      (** Transitivity and symmetry rules for calculations. *)
  algebra : Kernel.thm list;
      (** The laws registered [[algebra]], for the arithmetic methods. *)
  recursion : Kernel.thm list;
      (** The laws registered [[recursion]], for recursive definitions: the
          naturality and membership laws of operations over containers. *)
  rule_sets : (Ident.t * Kernel.thm list) list;
      (** The rule sets declared, by canonical name, each with the facts
          registered in it in the order of first registration. *)
  specs : Wp_rules.t;  (** Contracts used under separating frames. *)
  wp : Wp_rules.t;  (** Backward program-assertion rules. *)
  separation : Sep_rules.t;
      (** The rules registered [[sep]], for the separation entailment method. *)
  container_interfaces : Container_interface_registry.state;
      (** Immutable public datatype operation hints, rechecked at reuse. *)
  target_mappings : Target_mapping_registry.t;
      (** Checked source representation packages, separate from executable equations. *)
  code : Code_registry.t;
      (** Executable declarations, retained independently of automation. *)
  reflections : Reflection_registry.t;
      (** Explicit checked reflection interfaces, immutable and import-scoped. *)
  established : Algebra_laws.cache;
      (** The laws the arithmetic methods have established from [algebra]:
          a cache belongs to one list of laws, and a state that registers
          more, or joins imports, starts a new one. *)
  reconstructions : reconstruction list;
      (** What packages have rebuilt in this theory, newest first. Its
          declarations are this theory's own, so a join of imports, or
          what one theory registers beyond another, starts with none; a
          transaction that fails forgets what it rebuilt. *)
  log : operation list;
      (** The registrations made since the snapshot was joined ({!merge}),
          newest first.  Kernel declarations are the signature's own and are
          not logged. *)
}

type snapshot = checked state
(** A snapshot its registries agree with. Only {!initial}, a builder and
    {!merge}, which keep the agreement, and {!validated}, which checks it,
    give one; {!with_registries} and {!with_signature} give an unchecked one. *)

(** A builder: a snapshot under construction, owned by the domain that
    created it.  Any other domain's operation on it fails. *)
type t

(** A builder supplied to a functor, such as a built-in representation. *)
module type S = sig val environment : t end

(** The logical syntax alone, with the basic simpset and nothing registered. *)
val initial : snapshot

(** Check an unchecked snapshot's registries against its signature; fails
    with what does not agree. *)
val validated : unchecked state -> snapshot

(** Change the parts of a snapshot that no registry is checked against:
    this keeps a checked snapshot checked. *)
val refine :
  ?aliases:Term_alias.t -> ?classes:Class_registry.state -> ?simplifier:Simp.simpset -> ?reasoner:Rules.ruleset ->
  ?established:Algebra_laws.cache ->
  'validity state -> 'validity state

(** Replace the notation, patterns and type aliases, which no registry is
    checked against, so that a checked snapshot stays checked. *)
val relocate_syntax :
  notation:Notation.t -> patterns:Pattern_alias.t -> type_aliases:Type_alias.t ->
  'validity state -> 'validity state

(** Replace registries that are checked against the signature. *)
val with_registries :
  ?target_mappings:Target_mapping_registry.t -> ?reflections:Reflection_registry.t ->
  ?container_interfaces:Container_interface_registry.state ->
  'validity state -> unchecked state

(** Replace the signature the registries are checked against. *)
val with_signature : Kernel.signature -> 'validity state -> unchecked state

(** A builder from a snapshot, owned by the calling domain. [supporting]
    are container interfaces registered by theories of the ancestry that no
    import makes visible ({!with_supporting_interfaces}); by default none. *)
val create : ?supporting:Container_interface_registry.entry list Lazy.t -> snapshot -> t

(** The builder's current state. *)
val snapshot : t -> snapshot

(** The builder's current syntax. *)
val syntax : t -> Syntax_context.t

(** The builder's current kernel signature. *)
val signature : t -> Kernel.signature

val register_code : t -> Code_registry.entry -> unit
(** Register a presentation after its package has constructed the equations.
    Participates in builder transactions and immutable import joins. *)

val reflections : t -> Reflection_registry.t
val register_reflection : t -> Reflection_registry.entry -> unit
(** Register an explicit checked reflection interface after rechecking its
    receiving signature. Participates in transactions and import differences. *)

val register_target_mapping : t -> Target_mapping_package.t -> unit
(** Register an already checked package after rechecking its nominal evidence.
    Participates in transactions, import joins and private import subtraction. *)

val container_interfaces : t -> Container_interface_registry.state

val with_supporting_interfaces : t -> (unit -> 'a) -> 'a
(** [with_supporting_interfaces environment f] runs [f] with the builder's
    supporting interfaces ({!create}) registered beside its own, for the
    call alone. A registered interface is reconstructed so, from the
    interfaces of its fields' types that its own theory saw: its certificate
    then never depends on what an importer happens to import. An
    interface [f] registers is not kept. *)

val reconstructed : t -> (reconstruction -> 'a option) -> 'a option
(** The first of the reconstructions, newest first, that [find] recognises. *)

val record_reconstruction : t -> reconstruction -> unit
(** Keep a reconstruction for later {!reconstructed}. *)

val register_container_interface : t -> Container_interface_registry.entry -> unit
(** Publish checked public operation hints in this builder's immutable state.
    Registration participates in transactions, import joins and differences. *)

val separation_rules : t -> Sep_rules.t
(** The rules registered [[sep]], each checked to conclude an entailment of a
    visible separation logic when it was registered. *)

val recursion_laws : t -> Kernel.thm list
(** The laws registered [[recursion]], in the order of first registration.
    Each is a naturality law, [⊢ ∀⋯. op ⋯ G ⋯ (map f v) ⋯ = op ⋯ E ⋯ v ⋯],
    of a constant [op] at a registered container's map, whose right side
    differs from its left only in [v] for the image and in [E], mentioning
    [G] and [f], for the variable [G]; or a membership law, [⊢ ∀⋯. member y
    w ⇒ member a v ∧ ⋯], between memberships of registered containers,
    whose conclusion may be a disjunction of such conjunctions, as
    [⊢ x ∈ xs ++ ys ⇒ x ∈ xs ∨ x ∈ ys]. *)

val derivations : t -> Derivation_registry.state

val register_derivation : t -> Derivation_registry.registration -> unit
(** Record a checked derivation registration. Registration participates in
    transactions, import joins and differences. *)

val record_derivation : t -> Derivation_registry.result -> unit
(** Record that a derivation was made at a datatype. *)

val declare : t -> (Kernel.signature -> Kernel.signature * 'a) -> 'a
(** Publish an immutable kernel extension into this builder. *)

val add_mixfixes : ?activate:bool -> t -> Mixfix.t list -> unit
(** Add notations to the builder's notation, active at once with
    [activate], as {!Notation.activate_mixfixes} adds them. *)

(** The datatypes declared so far. *)
val datatypes : t -> Datatype_registry.state

(** Record a datatype declared under the given name. *)
val register_datatype : t -> Ident.t -> Datatype_registry.t -> unit

(** Record the named fields of a datatype registered before. *)
val register_fields : t -> Ident.t -> Datatype_registry.fields -> unit

(** Record a registered datatype's subterm relation, as
    {!Datatype_registry.record_subterm} does. *)
val record_subterm : t -> Ident.t -> Datatype_registry.subterm -> unit

val register_codata : t -> Ident.t -> Codata_registry.t -> unit

val register_view : t -> Codata_view.t -> unit
(** Register the constructor view of a codata type, so that its constructors
    are matched like a datatype's. *)

(** The classes and instances declared so far. *)
val classes : t -> Class_registry.state

(** Record a declared class. *)
val register_class : t -> Class_registry.t -> unit

(** Record a declared instance. *)
val register_instance : t -> Class_registry.instance -> unit

val register_dictionaries : t -> Ident.t -> Ident.t list -> unit
(** Record that a constant takes the given classes' dictionaries as its
    leading arguments, so that the elaborator supplies them and the printer
    suppresses them again.  The constant is also a class operation to the
    simplifier and the reasoner: a rewrite of it at an instance's
    dictionary lets a class-generic rule match at that instance.  A
    superclass coercion of a class already registered is recorded as one,
    so that its class's coherence laws let matching pass between routes. *)

val add_simps : t -> Kernel.thm list -> unit
(** Add rewrite rules to the builder's simplifier, leaving out any that it
    cannot use. *)

val add_opened_simps : t -> Kernel.term list -> Kernel.thm list -> unit
(** [add_opened_simps environment variables theorems] adds the rewrite
    rules of each [∀variables. th] from its specialised [th], as
    {!Simp.addsimps_opened} does. *)

(** [add_proc environment name key conversion] adds a simplification
    procedure to the builder's simplifier, standing for rewrite rules: tried
    on the terms whose head constant is [key], and dropped with the rules by
    [simp only]. When {!Citable}, a proof may name it, as it names a fact, in
    a simplifier section ({!Simp.cite_proc}); by default it is {!Uncitable}.
    With [operand], it is tried only on the terms whose head's first
    argument has a type of that type constructor ({!Simp.add_proc}).
    With [procedure], the
    conversion is the one {!replay}'s resolution computes from it. *)
val add_proc :
  ?citation:citation -> ?operand:string -> ?procedure:procedure -> t -> string -> string option ->
  (Simp.simpset -> Conversion.conversion) -> unit

(** Add congruence rules to the builder's simplifier. *)
val add_congs : t -> Kernel.thm list -> unit

val declare_rule_set : t -> Ident.t -> unit
(** Declare a rule set by its canonical name, with no members; one already
    declared is refused. A fact joins it by its {!Attribute.Set}
    registration, which is refused for a set not declared. *)

val rule_set : 'validity state -> Ident.t -> Kernel.thm list option
(** The members of the rule set of the canonical name, in the order of first
    registration, if one is declared. *)

val add_rules : t -> Attribute.t -> Kernel.thm list -> unit
(** Add reasoner rules of the kind [Intro], [Elim], [Dest] or [Split], as
    {!Rules.add_intros} and its siblings add them. *)

val transaction : t -> (unit -> 'a) -> 'a
(** On failure discard this builder's unpublished changes. Escaped immutable
    kernel objects still retain their nominal dependencies; another signature
    cannot admit them by reusing their names. *)

val merge : ?whole:snapshot list -> snapshot list -> snapshot
(** Join imported signatures and registrations, rejecting conflicting names:
    every registry joins all the snapshots in one pass. What {!difference}
    keeps whole, the signature, datatypes, codata, views, type defaults,
    code, classes, known instances and dictionary-taking constants, is
    joined from [whole] alone, by default every snapshot. The caller
    guarantees that each of those of every snapshot is contained in the join
    of [whole]'s, as an import's own contribution's are contained in those
    of the import that re-exports it, so that the join is the one of every
    snapshot, at the cost of fewer. A conflict is refused with {!Refusal.Refused}, as
    joining every snapshot whole refuses it. *)

val forget_caches : snapshot -> unit
(** Drop what proof search has cached in the snapshot, and so in every
    snapshot sharing those caches: the laws the arithmetic methods
    established ({!Algebra_laws.forget}) and the simpset's rule indexes
    ({!Simp.forget_indexes}). Later proofs rebuild them; no registration
    changes. *)

val difference : snapshot -> snapshot -> snapshot
(** [difference state joined] is what [state] registers beyond the snapshot
    [joined] it extends: its notation, instances, term abbreviations and
    automation rules absent from [joined]. The signature, the datatype
    registry and the classes stay whole, as kernel declarations are global
    and a class is the type of its dictionaries. Joining the result with
    {!merge} gives an importer exactly those registrations. *)

val same_registrations : snapshot -> snapshot -> bool
(** Whether two snapshots register what {!difference} keeps alike: the same
    notation, instances, abbreviations, derivations and automation rules, in
    the same order, theorems compared structurally ({!Syntax.compare_thm}),
    terms up to alpha-equivalence and procedures by name. What
    {!difference} keeps whole is not compared. *)

val whole_difference : snapshot -> snapshot -> string option
(** What two snapshots hold differently of what {!difference} keeps whole,
    if anything: their declarations, datatypes, codata, views, classes,
    type aliases and defaults, each by name, how many executable entries,
    and the class dictionary types and operations of the simplifier and the
    reasoner, by name. *)

val register : ?unusable:unusable_rules -> t -> Attribute.t list -> Kernel.thm list -> unit
(** Register an already checked bundle for automation or calculations. A
    registration refused by any of the tables it enters changes none of
    them; use a transaction when several registrations must roll back
    together.
    By default an unusable simplifier or reasoner rule is refused; with
    {!Ignore_unusable}, one that cannot be indexed is left out.
    This supports certified morphisms of previously validated declarations:
    specialisation can, for example, turn a rewrite into a reflexive equation.
    Congruence and calculation rules must still have their required shape. *)

val register_pattern : t -> Pattern_alias.entry -> unit

val register_type_defaults : t -> Ident.t -> Type_default.default list -> unit
(** Record the defaults a constant's declaration gives its type variables,
    checked against its declared type. *)

val register_type_alias : t -> Type_alias.entry -> unit
(** Register a transparent, checked type abbreviation. *)

val log : snapshot -> operation list
(** The registrations of a snapshot since it was joined, oldest first. *)

val replay :
  resolve:(t -> procedure -> Simp.simpset -> Conversion.conversion) -> t -> operation list -> unit
(** Perform recorded registrations again, in order, and record them; a
    described procedure's conversion is [resolve]'s. Should one be refused,
    the builder is left as it was before the first.  Replaying a snapshot's
    {!log} on the snapshot it was joined from, with its declarations made,
    gives its registrations. *)

val retain :
  snapshot -> signature:Kernel.signature -> name:Ident.t -> dictionaries:Ident.t list ->
  code:Code_registry.entry option -> simp:Kernel.thm option -> snapshot
(** The snapshot an open locale saved, with what one of its definitions
    keeps outside it: the extended signature, the dictionaries the
    definition takes, its executable presentation and its rewrite rule.
    Recorded in the snapshot's log. *)
