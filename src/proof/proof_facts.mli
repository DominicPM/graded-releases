(** Shared fact elaboration for structured commands and method arguments. *)

exception Rejected of Diagnostic.t
(** A transformation failed. The diagnostic, coded
    [proof.fact_transformation], lies at the failing transformation inside
    its brackets and names it: [of: the 2nd term has a type ...]. *)

val shorter_citation : Theory.t -> bound:World.t -> local:(string -> bool) -> written:Ident.t -> Source.range ->
  Theory.fact -> string option
(** [shorter_citation theory ~bound ~local ~written site fact], for a proof's
    citation of the theory fact [fact] by the name [written] at [site]: the
    shortest spelling the theory's scope resolves to [fact]'s name
    ({!Namespace.shorten}), where it is shorter than the name as written,
    the citation resolves it, at the grade [bound], to the same fact
    ({!Theory.cite}), it names no simplification procedure, which a rule
    section would read instead ({!Theory.resolve_procedure}), and no fact
    local to the proof ([local]) takes it; [None] otherwise, and where the
    text at [site] is not [written]. The [name.shorter] hint asks for it
    ({!Parser.Fact_name}). *)

val ordinal : int -> string
(** [ordinal 2] is ["2nd"], as a diagnostic counts supplied facts. *)

val premise_of : Kernel.thm -> Kernel.term option
(** The first premise of a theorem under its outer universals, if it has one. *)

val missing_instance : ?scope:Namespace.t -> Syntax_context.t -> Kernel.thm -> Kernel.term -> Kernel.term -> string
(** [missing_instance syntax theorem part target], for a [target] that does
    not meet [part] of the theorem, its first premise or its conclusion: a
    clause saying why a class instance the theorem needs at the types
    [target] gives it, or one of its superclasses' there, does not resolve
    here, naming the theory that declares it when no import makes it
    visible, beginning [": "]; or [""] when every such instance resolves.
    Types are shown as in [scope]. *)

val evaluate : ?syntax:Syntax_context.t -> ?scope:Namespace.t -> ?elaboration_failure:(exn -> bool) -> ?calculation:Calculation_rules.t -> ?fixed:Kernel.term list ->
  ?coherence:Kernel.thm list -> ?stated:(Kernel.term -> Kernel.thm option) -> ?unknown:(Ident.t -> string) -> control:Search_control.t ->
  resolve:(Fact_expression.t -> Kernel.thm list option) ->
  term:(?expected:Kernel.simple_type -> Source.range -> Kernel.term) ->
  simplifier:Simp.simpset -> Fact_expression.t list -> Kernel.thm list
(** Every transformation constructs kernel theorems. Named instantiation only
    targets explicit universal parameters, never rigid context variables.
    A parameter is named by the name its fact was written with: however an
    earlier transformation in the same brackets ([OF], [of], [where],
    [simplified], [symmetric]) named it apart from the proof's variables or
    from another fact's, it is still found by that name (see
    {!Fact_value.transform}).
    Types are unified, so an unannotated instantiation term takes the
    parameter's type. A type variable is rigid where the fact's hypotheses or
    context use it, or where one of the [fixed] variables' types does; an
    instantiation that would change a rigid type is rejected. The terms of
    [of] and [where] are elaborated jointly, each at its parameter's type
    once the terms already elaborated determine it, so [0] in
    [trichotomy[of b 0]] is read at [b]'s type; [term] elaborates a range,
    at the [expected] type when one is given. An [of] or [where] that fixes
    a class dictionary at a closed type whose instance the ancestry declares
    but no import makes visible is rejected there, naming the theory to
    import, rather than leaving the dictionary quantified.
    [elaboration_failure] identifies ordinary refusals the callback may retry
    at another type; it defaults to {!Refusal.Refused}. Control exceptions and internal
    invariant faults always propagate.
    A literal
    [‹p›] denotes the fact [stated] finds for the proposition [p]; [resolve]
    is asked only for references by name. *)

val specialise : ?syntax:Syntax_context.t -> ?fixed:Kernel.term list -> Kernel.term list -> Kernel.thm -> Kernel.thm
(** Instantiate leading universal parameters, unifying their types with the
    terms' simultaneously. A later argument cannot retype an earlier one, and
    rigid types, as for {!evaluate}, are never instantiated. Failures are
    ordinary refusals ({!Refusal.Refused}) naming the offending term. With [syntax], positional
    arguments skip class dictionaries. Once types are inferred, canonical
    instances and dictionaries from [fixed] discharge the available constraints;
    unresolved constraints remain universally quantified. *)

val resolve_dictionaries : syntax:Syntax_context.t -> fixed:Kernel.term list -> dictionaries:Dictionary_matching.dictionaries ->
  Kernel.thm -> Kernel.thm
(** A class law chained into a proof, at the dictionaries of the proof's
    [fixed] variables: each universally quantified dictionary that class
    inference resolves among them is instantiated, and every route of
    coercions is then the canonical one, so the fact states what the goal
    would write. Other parameters stay quantified, and a fact with no
    resolvable dictionary is returned unchanged.

    A law's type variable is taken for the proof's only by its name, so the
    law resolved may yet be wanted at another type, as [filter_at_top] at
    [α] chained into a goal at [α] about a filter on ℕ is: resolved with
    {!Fact_value.specialise}, a fact keeps the law as stated for that
    reading. *)

val coherence_facts : Syntax_context.t -> Kernel.term list -> Kernel.thm list -> Kernel.thm list
(** The coherence premises of the sorts of the given variables among the
    facts: those stating an equation {!Dictionary.coherence} gives. *)

val discharge_coherence : syntax:Syntax_context.t -> fixed:Kernel.term list -> dictionaries:Dictionary_matching.dictionaries ->
  Kernel.thm -> Kernel.thm
(** A fact stated over a sort, such as [{linear_ordered_field,
    decidable_order}], carries its statement's coherence premises, each an
    equation between two routes to one dictionary. At the dictionaries of
    the [fixed] variables ({!resolve_dictionaries}) they say what the
    context's own coherence premises and the classes' coherence laws do:
    each leading such premise that [dictionaries], with the context's
    coherence premises among their equations, proves is discharged, so
    that the fact states what the context means by it. A fact whose first
    premise is no such equation, or none of whose premises is proved, is
    returned unchanged. *)

val evaluate_values : ?syntax:Syntax_context.t -> ?scope:Namespace.t -> ?elaboration_failure:(exn -> bool) -> ?calculation:Calculation_rules.t -> ?fixed:Kernel.term list ->
  ?coherence:Kernel.thm list -> ?stated:(Kernel.term -> Fact_value.t option) -> ?unknown:(Ident.t -> string) ->
  ?mismatch:(premise:Kernel.term -> Kernel.term -> string option) -> control:Search_control.t ->
  resolve:(Fact_expression.t -> Fact_value.t list option) ->
  term:(?expected:Kernel.simple_type -> Source.range -> Kernel.term) ->
  simplifier:Simp.simpset -> Fact_expression.t list -> Fact_value.t list
(** Elaborate annotated facts. Selection, instantiation and premise application
    retain surviving case names; symmetry and simplification discard them.
    A name that resolves to no fact is reported as [unknown name], such as
    {!Theory.unknown_fact}; types in diagnostics are shown as in [scope]. A
    fact [OF] does not match with the premise it is supplied for is explained
    by [mismatch ~premise fact], where it says more than the missing
    instance does, such as {!Proof_report.premise_mismatch}. A fact [OF]
    meets only once its coherence premises are discharged, or that meets a
    fact's premise only once that fact's are, is supplied so, by
    {!discharge_coherence} with the context's [coherence] premises. *)
