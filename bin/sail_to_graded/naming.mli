(** Graded names for Sail identifiers.

    Every name the translator emits passes through this module, so that the
    generated theories read like hand-written ones: lower_snake_case for
    definitions, types and variables, an initial capital for constructors, no
    double underscores, no architecture prefixes that the theory already
    scopes, and curated names where a mechanical rule would read badly. *)

(** A Sail name that no mechanical rule gives a Graded name of its own, as
    when two Sail names would share one, a name is a Graded keyword or the
    library's, or a feature is missing from the feature table, with the
    reason. A curated entry names it; until then what bears it is left out
    and reported. Every other failure of naming is a defect. *)
exception Unnamed of string

(** Split an identifier into its lower-case words, at underscores and at
    case changes: [AddWithCarry] gives [add; with; carry], [EL2Enabled] gives
    [el2; enabled] and [E2H] stays one word, [e2h]. Arm's mixed-case
    acronyms are single words: [ELUsingAArch32] gives [el; using; aarch32],
    and a [v] between a letter and a digit starts a version word: [GICv3]
    gives [gic; v3]. *)
val words : string -> string list

(** The definition name of a Sail function, value or register: the curated
    entry when there is one, and otherwise its words after dropping an
    [AArch64_] prefix, joined by underscores. A feature register
    [FEAT_X_IMPLEMENTED] is [implements_x], with [x] the feature's name in
    the table {!load_features} reads. A variant [F__N] that Sail makes of an
    ASL overload of [F] is named after [F] and what tells it apart from it,
    as {!plan} records. The function [undefined_R] that Sail generates for
    a record [R] of {!plan}'s [records] is [undefined_r], with [r] the
    record's Graded name ([undefined_SCTLR_Type] of the curated
    [aarch32_sctlr_type] is [undefined_aarch32_sctlr_type]). *)
val definition : string -> string

(** Name finite-width instances of explicitly curated functions by appending
    their Sail width suffix. Their measured helpers also take the [rec_]
    prefix. An exact curated entry still takes precedence. *)
val name_width_instances : (string * string list) list -> unit

(** The definition name of a Sail register: its entry keyed [register Name]
    when there is one, which renames the register alone and leaves a field,
    local or function of the same Sail name as the plain entries and rules
    name it, and otherwise as {!definition}. *)
val register : string -> string

(** What tells overloads apart: the names of a function's parameters with
    a word for each one's type ([word], [integer], [boolean], [real] or the
    type's name), and the word for its result's type. *)
type signature = { parameters : (string * string) list; result : string }

(** The name of a Sail type, as for definitions. *)
val type_name : string -> string

(** The name of a local variable or field: a curated entry for multi-word
    ASL names written without separators ([setflags] becomes [set_flags]),
    and otherwise as for definitions. Single-letter operand names such as
    [d], [n] and [t] are kept, since they match the encoding diagrams. The
    variable [?] of a pattern that tests the matched value is [matched]. *)
val variable : string -> string

(** The name of a local variable or parameter: as {!variable}, except
    that a keyword, or one of the library's lower-case names that a pattern
    reads as a constructor ({!plan}'s [reserved_locals]), is followed by
    [_value], so that ASL's [data] is [data_value] and [pair] is
    [pair_value]. *)
val local : string -> string

(** The name of a field of a record type: its own name, the curated
    entry for [Record.Field] when there is one, since ASL's field names
    are often single letters ([PSTATE.N]) or abbreviations
    ([AccessDescriptor.acqsc]), and otherwise as for variables; preceded
    by the record's name when {!plan} found the own name taken, or when it
    is a keyword. If the prefixed name still collides, the planner adds a
    field suffix and, if necessary, a number. *)
val field : record:string -> string -> string

(** The name of a constructor among [siblings], the constructors of its
    type: a leading word that every sibling shares is dropped, as the type
    already names it ([Exception_Uncategorized] becomes [Uncategorized] and
    [Error_Undefined] becomes [Undefined]). The rest is its {!words}, each
    capitalised and joined, so that Arm's capitals read as words
    ([Exception_IRQ] becomes [Irq], [Exception_PCAlignment] [PcAlignment]
    and [Exception_NV2DataAbort] [Nv2DataAbort]), except that a mixed-case
    acronym keeps its spelling ([SError], [AArch32_NonDebugState] becomes
    [AArch32NonDebugState]). A name whose words run together, such as
    [ZEROBTYPE], needs a curated entry. A constructor of one of the model's
    enumerations and unions is preceded by its type's stem, the words of
    the type's Graded name without a final [type] or [op], unless it
    already begins with it ([MoveWideOp_N] is [MoveWideN], [Exception_IRQ]
    is [ExceptionIrq], and [Error_Undefined] of [exception], named [error],
    is [ErrorUndefined]); one that another constructor's name would still
    have is refused. *)
val constructor : siblings:string list -> string -> string

(** Read the architecture features from a tab-separated file of Arm name
    and Graded name, the table from which the configuration theories are
    generated too. Once it is read, the constructor of a feature or
    architecture version is its Graded name's words, each capitalised
    ([pmu_v3p5] gives [PmuV3p5], [armv8p0] gives [Armv8p0]), and a feature
    missing from the table is an error. *)
val load_features : string -> unit

(** The Graded name of an architecture feature or version, by its Arm name
    with or without [FEAT_], from the table {!load_features} reads; a name
    missing from the table is an error. *)
val feature : string -> string

(** Plan the names of the whole model before any is given, so that a
    slice of the model is named as the whole is. [types] and [terms] are the
    Sail names of the types and of the functions, registers and constants,
    of which [registers] are the registers, named as {!register} names them,
    so that one renamed by its own entry collides on that name and not on
    its mechanical one; [layouts] gives each bitfield type with its fields,
    whose accessors [t_field] are definitions that no term may share a name
    with ([TTBR0_S], the register, and the accessor of the field [S] of
    [TTBR0_Type], which are both [ttbr0_s]); [data] gives each enumeration and union with its
    constructors, and [stemmed] those whose constructors carry their type's stem, the
    model's own enumerations and unions; and
    [reserved_constructors] are the library's constructors that a generated
    theory can see. A function whose name only its [AArch64_] prefix tells
    apart from another's keeps the prefix ([AArch64_AddrTop] is
    [aarch64_addr_top] beside [AddrTop]); two types or terms that would
    still share a Graded name need a curated entry, and are refused until
    they have one. The decoders and executions of AArch64 instructions are
    named from their encodings and classes by the abbreviations
    {!load_words} read: an execution after the shortest end of its class's
    name that no other class's name ends with, and a decoder after its
    encoding's mnemonic and other words, decoders so named alike being told
    apart by the shortest ends of their classes' names that differ; one
    that no end tells apart is refused. When a constructor of another data
    type, such as the generated [event], has the name another constructor or a
    reserved one has, or begins with a digit, every constructor of its type
    is preceded by the words of the type's Graded name: [Fault_None] is [FaultNone],
    [SS_NonSecure] of [SecurityState] is [SecurityStateNonSecure], and
    [GPTRange_4KB] is [GptRange4kb]. [records] gives each record with its fields:
    a field is a function of the whole theory, so one whose name, or whose
    updater's [with_] name, another field, a definition, a type or one of
    the [reserved_names] that the library shows a generated theory has, or
    that is a keyword ([TLBRecord.context] is [tlb_record_context]), is preceded
    by its record's name ([FaultRecord.write] is [fault_record_write] beside
    [AccessDescriptor.write], which is [access_descriptor_write]). A
    curated field name is the field's own name, and is preceded by its
    record's name in the same way; other curated names are taken as they
    are. [signatures] names each overload
    variant [F__N] of a function [F]: [F] keeps its name, a curated variant
    has its curated name, another variant that
    only adds parameters is [f_with_p_and_q] ([FPAdd__1] is
    [fp_add_with_fpexc]), one that only drops some is [f_without_p]
    ([ELR_read__1] is [elr_read_without_el]), and one whose parameters differ
    otherwise is [f] with the types of its own parameters
    ([IsAsyncAbort__1] of a [FaultRecord] is [is_async_abort_fault_record]);
    a variant still named like another is [f] with its result's type
    instead when that differs from [F]'s, and
    a variant of a missing [F] with no sibling is [f]. Variants that remain
    alike are refused. After qualification, remaining constructor
    collisions, reserved constructor names, and collisions between a
    constructor and a term or field fail planning. A definition
    whose name is one of [library_names], the library's names that a generated
    theory sees, is refused, so that a curated entry names it ([Reverse] beside the
    library's [reverse]). *)
val plan :
  types:string list ->
  terms:string list ->
  registers:string list ->
  layouts:(string * string list) list ->
  signatures:(string * signature) list ->
  data:(string * string list) list ->
  stemmed:string list ->
  records:(string * string list) list ->
  reserved_constructors:string list ->
  reserved_names:string list ->
  reserved_locals:string list ->
  library_names:string list ->
  unit

(** Whether a name is an architecture feature or version of the table
    {!load_features} read. *)
val is_feature : string -> bool

(** Whether a Graded name is that of a constructor named by
    {!constructor}. *)
val is_constructor : string -> bool

(** The name of a constructor used in an expression or pattern: the name
    its type declaration was given by {!constructor}, or, for a constructor
    whose type was not translated, the name {!constructor} gives it
    without siblings. *)
val constructor_of : string -> string

(** Read the expansions of the abbreviations in the names of Arm's
    encodings and instruction classes from a tab-separated file of an
    abbreviation, which may join several words with underscores, and its
    expansion, words joined by underscores or nothing; a line starting
    with [#] is a comment. *)
val load_words : string -> unit

(** Read curated names from a tab-separated file of Sail name and Graded
    name, one pair to a line; a third column, when present, is ignored, and
    a line starting with [#] is a comment. The entries take precedence over
    the mechanical rules. Reject a Graded name that is not a simple
    identifier or is a reserved keyword, with its file and line. *)
val load_table : string -> unit

(** A name is reserved when it is a keyword of the Graded surface language
    and so cannot be emitted as an identifier. *)
val reserved : string -> bool

(** Record the name of a generated definition, field accessor or lens,
    which no local variable is then given, so that a use of it is never
    hidden. *)
val declare_global : string -> unit

(** Whether a name is that of a generated definition, accessor or lens. *)
val global : string -> bool

(** Reserve an auxiliary name after planning the names of the whole model. *)
val fresh_generated : string -> string

(** Forget names generated for the previous model, retaining curated tables. *)
val reset_model : unit -> unit
