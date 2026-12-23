(** Checked document commands and their persistent theory snapshots. *)
type observations
(** The observations of the proof of a command, as a client reads them with
    {!snapshots}. A command checked without [observe] may keep the means to
    observe its proof again instead of the observations themselves. *)

val snapshots : ?control:Search_control.t -> observations -> Proof_check.snapshot list
(** The observations, in order. For a proof not observed when it was checked,
    a call checks the proof again in its original lexical context, under
    [control] (a fresh default allowance when absent), and keeps its
    successful or failed proof observations among the {!retained_replays}
    most recently asked for, process-wide; a proof whose replay has since been
    dropped is replayed again. Concurrent requests share one replay; waiting
    callers sleep with a reduced nursery and poll their own cancellation.
    Exhaustion and replay failures without proof observations propagate and
    leave the observations pending. Cancellation and all resource exceptions
    propagate without caching a partial or empty observation. Calls may come
    from any domain. Saved observations retain no caller cancellation or
    trace callback. *)

val retained_replays : int
(** How many proofs' replayed observations {!snapshots} keeps at once: 32.
    They are kept apart from the checked entries that share the proofs, so
    that no cached theory pins the executable states of its replayed proofs. *)

val pending : observations -> bool
(** Whether {!snapshots} would execute the command again: its proof was not
    observed when it was checked, and its replayed observations, if any, are
    no longer kept. *)

val observed_snapshots : Proof_check.snapshot list -> observations
(** Observations already in hand. *)

val no_observations : observations

type timing = {
  seconds : float;  (** Wall-clock seconds the command took to check, from its start to its result. *)
  calls : Proof_method.timed_calls;  (** The method calls its proofs made, with the slowest three. *)
}
(** What checking a command cost, measured as it ran. *)

type result = {
  theory : Theory.t;
  source_checked : bool;
  (** Whether the authored source proof was executed/validated, independently
      of logical theorem checking and nominal reusability. Any accepted
      optional Method leaf makes the entire command false, even an unused
      local claim. Programmatic finalisation never upgrades this provenance. *)
  theorem : Kernel.thm option;
  proof : observations;
  occurrences : Parser.occurrence list;
  (** Each source occurrence the command read, once, apart from the
      applications it wrote with a constant's name ({!Parser.Application})
      and the lambdas it wrote ({!Parser.Lambda}), which become its
      [notation.available] hints instead, and the fragments it wrote with
      grouping parentheses ({!Parser.Parentheses}), which become its
      [syntax.redundant_parentheses] hints. Kinds made only of
      names, and variables without an inferred type, are physically shared
      with every equal kind any checked command retains. *)
  declared : Documentation.entity list;
  (** What the command declared, apart from facts an interpretation
      transported, in declaration order. *)
  documented : (Documentation.entity list * Documentation.t) list;
  (** Each block of documentation the command carried, with what it
      documents: its members' own, then the rest of what it declared (nothing,
      for a heading). *)
  allowed : (Documentation.entity * Pragma.t) list;
  (** Each member a pragma before it allows to go undocumented, with the
      pragma ({!undocumented}). *)
  locales : Documentation.entity list;
  (** For a [context] command, what the locale name it reopens resolves to
      in the theory it was read in; nothing for any other command. *)
  warnings : Diagnostic.t list;
  (** Warnings, which never prevent checking: references in that
      documentation that name nothing, type variables whose Latin names are
      near misses of types in scope ([type.resembles_name], with the type's
      spelling as a suggested fix), free variables whose names are near
      misses of constants in scope with compatible inferred types
      ([term.resembles_constant], likewise), variables bound only
      implicitly whose names theories of the loaded ancestry that no import
      makes visible, or compound names that other theories of the workspace
      declare, declare as constants of types compatible with the inferred
      ones ([term.hidden_constant], naming those theories, as an elaboration
      failure's message does too; {!hidden_constant_warnings}), variables
      bound only implicitly whose names are those of locales in scope
      ([term.locale_name], likewise),
      a grade bound above the least one the declaration admits, the grade
      the kernel recorded for its proof joined with the support of its
      statement and of whatever else it holds to its bound, such as an
      interpretation's arguments ([statement.excess_grade], with that grade
      as the suggested bound, or the bound's removal where it is [I]),
      whether the proof was checked from source or admitted from a theory
      image, an explicit bound of the default grade [I]
      ([statement.redundant_grade], with the bound's removal as the
      suggested fix), the host's warnings about the
      command, such as the OCaml compiler's, the slower routes its
      proofs' automation took ([proof.fallback], at the method), and its
      proofs' claims that conclude a proposition variable they generalise
      ([proof.variable_conclusion], at the claim; {!collect_proof_warnings}).
      Besides warnings, it has information: a
      [notation.available] hint for each application the command writes with
      a constant's name where notation in scope would display it, and for
      each lambda it writes that the display would write as an operator
      section ({!Notation_availability.hints}), and a
      [syntax.redundant_parentheses] hint for each pair of grouping
      parentheses its mathematics reads the same without, with their
      removal as the suggested fix ({!Redundant_parentheses.hints}). *)
  timing : timing option;
  (** What the command cost when it was checked here, whose ranges are
      those of the current text; [None] for a command installed from a
      theory image or a stored presentation, which no check ran. A command
      of a reused prefix keeps the timing of the check that ran it. *)
}

type proved_obligation = {
  command : Theory_syntax.command;
  ordinal : int;
      (** The source command's proof-obligation position, starting at zero. *)
  language : Theory.t;
      (** The actual lexical theory in which this obligation was proved. *)
  goal : Tactics.goal;
  source_proof : Proof_text.t;
  certificate : Kernel.thm;
  proof_occurrences : Parser.occurrence list;
  (** What the proof reported of the names it reads, once each in the order
      it reported them: those a page links, but no written fragment that
      only a hint reads.  An image's proof reports those it recorded. *)
  source_checked : bool;
  (** False when the theorem came from a theory image rather than the
      authored proof. *)
}
(** A completed proof obligation. Its theorem has passed the ordinary proof
    engine, or certified the obligation as a theory image's stored theorem.
    Observing it never substitutes a theorem for source proof execution or
    permits publishing a theorem. *)

type stored_proof = {
  stored_theorem : Kernel.thm;
  stored_occurrences : Parser.occurrence list;
  (** The occurrences the stored proof reported when it ran, as
      {!proved_obligation.proof_occurrences}. *)
}
(** A theorem stored for a proof obligation, with what its proof reported. *)

type image = {
  image_theorem : Theory_syntax.command -> int -> Kernel.signature -> stored_proof option;
  (** [image_theorem command ordinal signature]: the proof stored for the
      command's proof obligation of that ordinal, from zero, its theorem
      admitted into the signature of the lexical theory proving it, and
      its occurrences read in that signature; or [None]. *)
  image_outcome : Theory_syntax.command -> int -> bool -> unit;
  (** Whether the theorem [image_theorem] gave certified the freshly
      elaborated obligation. *)
}
(** Stored theorems for a document's proof obligations, offered to every proof
    obligation of a native command without host or extensions: lemmas,
    instances, specifications, quotients, interpretations, derivations and
    recursive definitions alike. A stored theorem replaces the authored proof
    only once {!Proof_state.try_certify} accepts it for the goal the current
    source has just elaborated, in the current signature, with its own context,
    hypotheses and grade; otherwise the authored proof executes as usual. A
    replaced proof's command has [source_checked = false], and reports the
    occurrences the stored proof recorded, so that a page links what the
    proof names as if the proof had run. Every other stage of
    the command, elaboration, packages, registration, documentation and
    finalisation, executes from source. *)

type host = {
  declaration : Theory.t -> Theory_syntax.command -> (Theory.t * Diagnostic.t list, Diagnostic.t) Stdlib.result;
  (** The theory after a source declaration, with warnings about it. *)
  methods : Theory.t -> Proof_method.extension list;
  close : unit -> unit;
}
(** A host supplies isolated source declarations and untrusted proof tactics.
    The document checker still owns lemma elaboration and proof finalisation. *)

type prepared
(** A private declaration proposal and its actual package-computed obligation.
    Preparing it publishes nothing. The input theory remains immutable. *)

val prepare : ?control:Search_control.t -> Theory.t -> Theory_syntax.command ->
  (prepared, Diagnostic.t) Stdlib.result
(** Elaborate through the same command path as source checking, stopping at
    its proof obligation. Supports lemmas, specifications, instances, quotients,
    interpretations and well-founded recursive definitions. *)

val obligation : prepared -> Tactics.goal
val continuation : prepared -> Proof_check.continuation

val warnings : prepared -> Diagnostic.t list
(** Warnings about the declaration's statement, as checking it in source
    reports them: [term.hidden_constant] ({!hidden_constant_warnings}). *)

val defining : Theory_syntax.command -> Parser.occurrence -> bool
(** Whether an occurrence lies in what a definition or other declaration
    writes, whose variables are deliberate: False for any other kind of
    command. *)

val hidden_constant_warnings : ?defining:(Parser.occurrence -> bool) ->
  Theory.t -> Parser.occurrence list -> Diagnostic.t list
(** For occurrences read in a theory, a [term.hidden_constant] warning for
    each variable bound only implicitly whose name {!Theory.hidden_constants}
    has, once for each name, with {!Theory.hidden_constant_hint} as its
    message. Only a constant compatible with the occurrence's inferred type
    is named, at the first such occurrence, alike in what a command states
    and in a proof's local statements: a variable inferred at a type the
    constant cannot have, or at a bare type variable, which a constant of
    any type but a bare type variable is not compatible with, is an
    ordinary variable. A fixed variable is not implicit, so fixing one
    shadows the constant deliberately and without warning. Besides the
    theories of the loaded ancestry, a compound name is also sought among the
    constants of the workspace's other theories ({!Theory.import}'s
    [elsewhere]), there only when the occurrence has an inferred type that a
    constant's type fits, and not where [defining] holds of it (by default
    nowhere). Such a variable whose name is a locale's in scope instead has
    a [term.locale_name] warning, with {!Theory.locale_name_hint} as its
    message: a locale is no term, so a statement that applies its name
    assumes nothing of the locale. *)

val watch : ?on_warning:(Diagnostic.t -> unit) -> Theory.t -> (Parser.occurrence list -> unit) * (unit -> Diagnostic.t list)
(** [watch ?on_warning theory] observes what statements written outside a
    command of the theory's own, such as the claims of a proof block run
    step by step, read: the first function is given each batch of occurrences
    as it is read, and reports to [on_warning] a [term.hidden_constant]
    warning as soon as its name is read, once for each name ({!hidden_constant_warnings},
    with every occurrence read as a proof-local statement); the second gives
    all the warnings of what has been read so far. Written applications
    ({!Parser.Application}) and lambdas ({!Parser.Lambda}) are not kept. *)

val collect_proof_warnings : ?on_warning:(Diagnostic.t -> unit) -> at:Source.range -> (unit -> 'a) -> 'a * Diagnostic.t list
(** Run an action, such as the steps of a proof, collecting the warnings
    checking it gives ({!Proof_trace.warn}) as diagnostics with the code of
    each one's concern: the slower routes its automation took
    ([proof.fallback]), each at the method that gave it, and its claims
    whose whole conclusion is a proposition variable they generalise
    ([proof.variable_conclusion]), each at the claim; a warning is at [at]
    where it names no source and no source scope was open. Each is also
    reported to [on_warning] as it is given, so that a proof stopped by its
    deadline has already said what slowed it. Checking a command
    ({!execute}) collects its own. *)

val finalise : ?control:Search_control.t -> prepared -> Kernel.thm ->
  (result, Diagnostic.t) Stdlib.result
(** Re-elaborate and reconstruct against the original command's obligation,
    then extend only its private input theory. No matching by printed names,
    cached goal strings, or nominal hashes substitutes for kernel checking. *)

val advisory : (unit -> Diagnostic.t list) -> Diagnostic.t list
(** [advisory hints] is [hints ()], or no hint if computing them fails. A
    hint, such as {!Notation_availability.hints} or
    {!Redundant_parentheses.hints}, only advises: the command that is hinted
    keeps the result it had without it, whatever the generator raises
    ([Lexer.Error] on a display too large to lex among it). The exceptions
    {!Control_exception.is_control} recognises propagate, so that cancellation
    and exhausted budgets still reach the boundary that owns them. *)

val execute : ?observe:bool -> ?extensions:Proof_method.extension list -> ?host:host -> ?control:Search_control.t -> ?on_proved:(proved_obligation -> unit) -> ?image:image -> ?on_proof_failure:(Proof_check.snapshot list -> unit) -> ?on_occurrences:(Parser.occurrence list -> unit) -> ?on_warning:(Diagnostic.t -> unit) -> Theory.t -> Theory_syntax.command ->
  (result, Diagnostic.t) Stdlib.result
(** A lemma is published only after reconstruction of an explicit kernel
    theorem and finalisation against the original statement and grade. The
    command's documentation documents everything it declared, except facts
    an interpretation transported; documentation before a command that
    declares nothing, other than a heading, fails the command. Its references
    are resolved only by {!check}, and have no targets here. A command that
    exhausts its search budget fails with an {!Diagnostic.t.exhausted}
    diagnostic at the command; {!Search_control.Cancelled} propagates, as
    does every exception {!Control_exception.is_control} recognises. The
    command runs under {!Search_control.observe}, so work that charges the
    work budget rather than search steps, as elaboration, definitional
    packages, the kernel and the printer do, polls [control] as it goes. Any
    other exception escaping the checker fails the command with
    {!Diagnostic.internal_exception}. By default every proof is observed as
    it is checked; with [observe:false], and without [host] or [extensions],
    native lemma proofs are fully checked without constructing editor snapshots;
    their observations are replayed when {!snapshots} first asks for them.
    Native proof-bearing declaration packages instead retain one exact
    prepared lexical theory and goal, and replay only the proof checker.
    Their declarations and nominal symbols are never reconstructed for a query.
    Notepads and extension-backed proofs retain observations.
    [on_proof_failure] receives an empty list for a deferred native proof;
    a failed {!check} instead exposes deferred observations in its {!prefix}.
    A failed command's diagnostic carries,
    as related locations, the [term.hidden_constant] warnings its result
    would have had, unless its message already gives them; [on_warning]
    observes each such warning as soon as its name is read, as {!check}
    describes. [on_proved] observes each successful source obligation before
    its declaration is finalised; callbacks do not imply that the complete
    document will succeed. Lazily requested proof observations do not call it.

    [image] offers stored theorems for proof obligations, as {!image}
    describes. A stored theorem accepted for an obligation is reported to
    [on_proved] like a source proof, with [source_checked = false]. *)

type checked = private {
  document : Theory_syntax.t;
  initial : Theory.t;
  theory : Theory.t;
  results : result list;
  warnings : Diagnostic.t list;
  (** Those of the theory's own documentation. *)
  reused : int;
  reusable : bool;
  source_checked : bool;
  (** This theory's own command proofs retain authored-source validation.
      Imported theories have their own validation provenance. This is separate
      from reusable logical/nominal identities. *)
}

val defer_observations : checked -> checked
(** Replace observed ordinary native-lemma proofs with lazy replay over their
    original command-input theories. All command theories, nominal identities,
    source and presentation metadata remain unchanged. Returns the original
    checked record when nothing changes. Packages, existing replay recipes and
    nonreusable or embedded-OCaml documents retain their observations. *)

module Presentation : sig
  type result = {
    theorem : Kernel.thm option;
    occurrences : Parser.occurrence list;
    declared : Documentation.entity list;
    documented : (Documentation.entity list * Documentation.t) list;
    allowed : (Documentation.entity * Pragma.t) list;
    locales : Documentation.entity list;
  }
  (** The checked command data needed to publish documentation. It
      deliberately omits the command's persistent theory snapshot, proof
      observations and warning/provenance state. Documentation-lint allowances
      remain because source publication classifies their ranges as decorator
      tokens. *)

  type t = {
    document : Theory_syntax.t;
    theory : Theory.t;
    results : result list;
  }
  (** A checked theory's first publication projection. The final executable
      theory still supplies declarations, notation and resolved documentation;
      no imported initial theory or executable per-command proof state is
      retained. A whole-site renderer must subsequently freeze the semantic
      display data it needs and release this final theory too: this projection
      alone is not a bounded-memory site representation. *)
end

val presentation_of_checked : checked -> Presentation.t
(** Project the source and semantic data used by documentation publication.
    The projection preserves the physical final theory, document, theorem,
    occurrence, documentation and pragma values, while releasing proof
    observations and intermediate command theories once the original [checked]
    value is no longer reachable. It is not a reusable checked theory and
    cannot be used for imports, proof queries or authored-source provenance. *)

val without_results : checked -> checked
(** The checked theory with its document, initial and final theories,
    warnings and flags, but none of its commands' results: their per-command
    theories, proof observations and occurrences. Importers and reuse need no
    more, and an extension host needs no more of an ancestor that declares no
    OCaml ([runs_embedded_ocaml]); a theory installed from its image has no
    results either. It cannot answer proof queries or present the theory's
    commands. *)

val document_only : placeholder:Theory.t -> checked -> checked
(** The checked theory's document and flags, with [placeholder] for both its
    theories and neither results nor warnings. A host plans the modules of an
    ancestor that declares no OCaml from its document alone, so once its
    importers are done this is all that need be kept of one. It stands for
    nothing else: it can be neither imported nor presented. *)

val has_embedded_ocaml : checked -> bool
(** Whether a command of the theory runs OCaml embedded in it
    ({!Theory_syntax.runs_embedded_ocaml}), so that a host of an importer
    replays its results. *)

type backend = private {
  native : bool;
  start : Search_control.t -> Theory.t -> checked list -> Theory_syntax.t ->
    (host option, Diagnostic.t) Stdlib.result;
}
(** Create a private session for one theory on its checking domain. Ancestors
    are checked snapshots in canonical dependency order, without duplicates;
    one that declares no OCaml may be {!document_only}.
    Initialise their modules against their original declaration contexts;
    ancestor proofs are not replayed. [None] permits ordinary checkpoint reuse.
    The caller closes the host on its owning domain on every exit. *)

val backend : ?native:bool ->
  (Search_control.t -> Theory.t -> checked list -> Theory_syntax.t -> (host option, Diagnostic.t) Stdlib.result) -> backend
(** With [native:true], a document without ML or method declarations whose
    imports are reusable needs no host. Such documents may reuse warm results
    without starting the backend. General backends are always consulted. *)

type prefix = private {
  document : Theory_syntax.t;
  initial : Theory.t;
  theory : Theory.t;
  results : result list;
  failed_command : Source.range;
  failed_proof : observations;
  (** Native proof observations may be deferred, as for a successful command. *)
  failed_occurrences : Parser.occurrence list;
}
(** Successfully checked commands before a failure. This is a query snapshot,
    not a checked document or an importable loader entry. *)

type progress = { document : Theory_syntax.t; checked : int; next : Source.range option }
(** The first [checked] commands of [document] are checked; the next, if
    there is one, is being checked at [next]. *)

type command_outcome =
  | Command_checked of {source_checked : bool}
  | Command_rejected
  | Command_interrupted

type command_profile = {
  now : unit -> float;
  on_command : Source.range -> float -> command_outcome -> (string * float) list -> (string * int) list -> unit;
}

(** Report the elapsed monotonic time of each executed command, including
    a command that fails or is interrupted. A reused prefix runs no commands.
    [source_checked] is false if a stored certificate discharged a proof
    obligation within the command. The last two arguments give elapsed phases
    and event counts. The phases include preparation, proof and transport for
    lemmas and interpretations. *)

type check_options = {
  command_profile : command_profile option;
  observe : bool;  (** Keep each proof's observations; [true] by default. *)
  extensions : Proof_method.extension list;
  host : host option;
  control : Search_control.t option;
  on_proved : (proved_obligation -> unit) option;
  image : image option;
  previous : checked option;  (** A check whose unchanged prefix may be reused. *)
  on_failure : (prefix -> unit) option;
  on_progress : (progress -> unit) option;
  on_warning : (Diagnostic.t -> unit) option;
  parse_error : Diagnostic.t option;
}
(** How {!check} runs and what it reports. *)

val default_check_options : check_options
(** Nothing reused, observed, hosted or reported. *)

val check : ?options:check_options -> Theory.t -> Theory_syntax.t -> (checked, Diagnostic.t) Stdlib.result
(** Execute commands in order, stopping at the first failed dependency.
    Imports must already be joined into the supplied named theory. A previously
    checked document supplies an unchanged command prefix only when the initial
    context is identical and neither check uses extension callbacks. Extension
    callbacks may have private state and require replay instead. Once the
    commands are checked, documentation references are resolved, each in its
    command's namespace among everything the theory declares, so they may
    refer ahead. The theory's own documentation is read in the scope its
    commands leave and, where that finds nothing, in the namespace of each
    command that declared what it names, so that it may name a lemma of one
    of its contexts or locales as that lemma was written. The checked theory
    and results, and a reported prefix, carry the resolved documentation.
    Reuse preserves kernel
    objects while relocating every retained origin to the new source snapshot.
    Changed commands and their entire suffix are executed afresh. On command
    failure, [on_failure] observes only the successfully checked prefix, in the
    current source version. [on_progress] observes the reused prefix before
    any command is executed and then each command as it is checked, on the
    checking domain. [on_warning] observes, on the same domain, each
    [term.hidden_constant] warning of an executed command as soon as the
    name it concerns is read, before the command's proof is searched, once
    for each name in a command; the command's result, or a failure's
    related locations, report it again. A recovered syntax prefix must supply [parse_error]:
    after checking its commands, the document still returns that error. It can
    never produce a successful checked document or loader entry. [observe]
    is passed to {!execute} for every command; a reused prefix keeps what it
    had. [image] is passed to {!execute} for every executed command. *)

val forget_caches : checked -> unit
(** Drop the proof-search caches of the checked theory's snapshots
    ({!Theory.forget_caches}): the algebra laws its arithmetic methods
    established and the indexes its rewrites were searched by. Nothing
    checked changes; a later query in one of these snapshots rebuilds what
    it needs. *)

type failure = {
  command : Source.range;
  diagnostic : Diagnostic.t;
  dependencies : (string * Source.range) list;
  (** Empty for a command that failed of itself. For one left unchecked,
      what it needs that failed before it, each with the failed command:
      the names it mentions that such a command declares, and the scope it
      lies in, by that scope's first line, if the scope failed to open. *)
}
(** A command of a document that failed or that could not be checked. *)

val survey : ?extensions:Proof_method.extension list -> ?host:host -> ?control:Search_control.t ->
  ?on_progress:(int -> Source.range option -> unit) -> prefix -> Diagnostic.t -> failure list
(** Every failure of a document whose check stopped at the prefix's failed
    command with the diagnostic, in order, that failure first. The commands
    after it are checked over the prefix's theory, so that a failure does
    not hide the next. A failed command is unavailable to those after it,
    as is a command that needs one: neither changes the theory. A command
    needs a failed one if it mentions, as a name or a name's component, a
    name the failed one declares, or if it lies within a scope that a
    failed command opens, whose [end] is passed over. Such a command is not
    checked, since its meaning would change: a name that failed to be
    declared reads as a variable, or as an imported constant. Its failure
    is [declaration.unavailable], naming its dependencies, at each of which
    it has a related location. What a failed command declares is read
    lexically from what it writes: the name in a lemma's, locale's, bundle's,
    method's, module's or interpretation's header; a declaration's first
    name after its keyword and any grade clause, or after the last [⇒] of a
    class context; a datatype's constructors, each the first name after
    [=] or [|]; and the fields, methods and laws of other declarations,
    each a name directly after [=], [where], [,], [|] or [satisfying] and
    followed by [:]. Without [host], a command of embedded OCaml after the
    first failure fails with [extension.host_required]. A failure that is
    not at a command, such as a parse error, ends the survey. The result is
    a report: it never yields a checked document or a loader entry, and no
    proof is observed. Before each command after the failed one,
    [on_progress] is told how many of them have been surveyed and the
    range of the next; once none is left, the count and [None]. *)

val write_presentation : Image_codec.writer -> checked -> unit
(** Record in a theory image what a page shows of each command's result: its
    scope, theorem, occurrences, declarations, documentation, pragmas, the
    locale it reopens and its warnings. *)

val read_presentation : Image_codec.reader -> Theory_syntax.t -> Theory.t -> result list
(** The results {!write_presentation} recorded for the document's commands,
    over the theory installed from the image: each has that theory in the
    command's scope, its proof cannot be observed again, and none ran its
    authored proof. *)

val write_proof_occurrences : Image_codec.writer -> Parser.occurrence list -> unit
(** Record the occurrences of a proof obligation in the encoding of
    {!write_presentation}, leaving out the written fragments that only a
    hint reads, which a result never keeps. *)

val read_proof_occurrences : Image_codec.reader -> Parser.occurrence list
(** The occurrences {!write_proof_occurrences} recorded. *)

val installed : ?results:result list -> Theory_syntax.t -> initial:Theory.t -> Theory.t -> checked
(** The document of a theory installed whole from its image over [initial],
    the theory its imports joined: no command was elaborated here.  It has
    the [results] {!read_presentation} read, none by default, and its
    documentation is resolved again. *)

val link_theories : exists:(Ident.t -> bool) -> checked -> checked
(** Resolve explicit [theory@] navigation links against source theory headers,
    including theories outside the import closure. This imports no declarations
    and checks no proofs. Refreshes documentation on reused snapshots too;
    unchanged metadata preserves the checked theory's identity. *)

val undocumented : checked -> Diagnostic.t list
(** A warning, [documentation.missing], for the theory if it has no
    documentation of its own, and one for each command that declared
    something left without documentation: neither its own, as a member's,
    nor the command's. A pragma [#\[allow(missing_documentation)\]] allows
    what documentation in its place would document: before the theory's
    header, the theory; before a command, everything the command declares;
    before a member, that member. Before a command that opens a scope [end]
    closes, a namespace, a context or a locale, it also allows everything
    declared in the scope. A pragma that allows nothing so, since what
    follows it is documented, declares nothing, or is already allowed by an
    enclosing pragma, has a warning of its own,
    [documentation.unnecessary_allow]. *)
