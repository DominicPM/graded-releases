(** Version-one TOML export profiles. The accepted TOML subset is explicit:
    bare/quoted dotted keys, basic and literal single-line strings, booleans,
    decimal integers, and arrays (including multiline arrays and comments).
    Other value forms are rejected, never silently ignored. *)
type implementation = { name : string; constant : string; equations : string list;
                        source : Graded.Source.range }
type symbol = {constant : string; name : string option; file : string option;
               modules : string list option; visibility : Layout.visibility option;
               parameters : string list option; source : Graded.Source.range; selector_source : Graded.Source.range}
(** [source] locates the first layout setting; [selector_source] locates the
    selector key. Empty layout tables retain their original empty setting span. *)

type operation = {source_name : string; path : string list; kind : Mapping.operation_kind; role : Mapping.role;
                  contract : string; source : Graded.Source.range; selector_source : Graded.Source.range}
(** [source] locates the contract binding; [selector_source] locates the actual
    source selector key, including quoted and implicit dotted-table forms. An
    [operations] table gives an [Implementation] and an [oracles] table an
    [Oracle], always a [Function]. *)

type representation = {source_name : string; path : string list; codecs : Mapping.codecs option;
                       numerals : Mapping.numerals option; contract : string; source : Graded.Source.range}
(** A [types] entry gives its codecs [to_native] and [from_native] together,
    with [constant_safe] only beside them, or omits all three for a carrier
    that is its own representation. It gives [decimal] and [of_decimal]
    together, or neither. *)

type quotient_operation = {source_name : string; quotient_type : string; law : string option; source : Graded.Source.range}
(** An exact source operation, its quotient carrier, and one checked law,
    which only the quotient's own projection omits; [source] locates the law
    setting, or the type setting of a projection. *)

type mapping_selection = {package : string; source : Graded.Source.range}
(** Each source package selection retains its own quoted-string range. *)

type datatype_field = {name : string; visibility : Layout.visibility; projection : string option}
type datatype_form = Variant | Record of datatype_field list | Tuple
type datatype = {source_name : string; name : string option; file : string option;
                 modules : string list option; visibility : Layout.visibility option;
                 generic : bool; constructors : (string * string) list;
                 form : datatype_form; source : Graded.Source.range}

(** [natural] supplies target paths and an external contract for a selected
    checked natural presentation; it does not itself select or prove one. *)
type target = { name : string; profile : string; file : string option;
                options : (string * Graded_wire.Json.t) list; implementations : string list; symbols : symbol list;
                operations : operation list; representations : representation list;
                mappings : mapping_selection list; quotients : quotient_operation list; natural : Natural_model.t option; datatypes : datatype list }
type t = { theories : string list; roots : string list; world : Graded.World.t;
           targets : target list; implementations : implementation list; max_symbols : int;
           max_steps : int; partial : bool; text : string }
(** [max_steps] (default a million) is the search-step budget of each pass
    over a target: its planning, and each generation of it. A larger export
    states a larger budget rather than exhausting a fixed one.
    A root written [Theory.*] stands for every exportable value the theory
    itself declares (see {!Plan.build}). With [partial = true] a refused root
    no longer blocks the others: the export publishes what remains and
    reports each refused root (see {!Partial_export}). [text] is the text the
    profile was parsed from, which an export digests with the definitions it
    implements (see {!Source_semantics.digest}). *)

val parse : Graded.Source.t -> (t, Problem.t list) result
(** Require [version = 1], nonempty [theories] and [roots], and one or more
    {v [targets.NAME] v} tables with a [profile]. A target's optional [file]
    names the source file of every item no layout places elsewhere, in place
    of the backend's default ([graded.ml], [lib.rs]); the backend checks it as
    it checks a symbol's [file]. Unknown or duplicate keys and
    tables fail at their actual source positions. Backend settings live in
    {v [targets.NAME.options] v}. Named {v [implementations.NAME] v} tables
    specify a [constant] and nonempty [equations] fact-name array. Targets opt
    into them explicitly with an [implementations] name array. *)

val implementation_selection : Graded.Theory.t -> t -> target -> (Equation_bundle.selection, Problem.t list) result
(** The code equations a target opts into: each named implementation
    resolved by {!Equation_bundle.of_facts} through the checked theory's
    namespace, its problems at its table's source range, then selected
    together by {!Equation_bundle.select}. Every problem of every
    implementation is reported. Whatever plans a target's roots passes this
    selection to {!Plan.build}; without it the declaration equations remain. *)

(** Per-symbol layout lives in {v [targets.NAME.symbols."Theory.constant"] v}.
    Optional [name], [file], [modules], [visibility] and [parameters] fields
    control the native API. Visibility is [public], [private] or [crate].
    Unknown fields and invalid field shapes fail with source locations;
    backend-specific names, paths and arities are checked during generation.
    A bare name applies to every recovered instance of that declaration;
    [Theory.constant : source type syntax] selects one exact typed instance.
    Overlapping broad and exact selectors remain duplicate rules, with no
    implicit override or precedence. *)

(** Functional datatype layouts live in
    {v [targets.NAME.datatypes."source type syntax"] v}. Optional [name],
    [file], [modules], [visibility], and [constructors] control native data;
    constructor renamings are arrays of two-string [source, target] arrays.
    Resolution addresses actual used type instances and constructor identities.
    [generic = true] applies one placement to the entire original declaration,
    selected by a used instance, when supported by the backend. Instance and
    generic tables for the same declaration cannot be mixed.
    *)

(** [form] is [variant] by default, or [record] or [tuple]. Records specify
    [fields] as ordered two-string [name, visibility] arrays, covering every
    field of the single actual constructor. Tuples also require one
    constructor. A type is presented as the target's own Boolean, option or
    tuple only by a selected checked presentation package, never by a layout
    form. Backends reject unsupported forms; an explicit variant table remains
    an explicit layout selection. Constructor renamings require the variant
    form. *)

(** A record field array can include a third string selecting a source field
    projection. Checked equations must prove that it returns this exact slot
    of the actual constructor. Its original doc-comment is then transported
    to the target field. A selector name alone supplies no correspondence. *)

(** A quotient operation receipt is explicitly selected with
    {v [targets.NAME.quotients."Theory.operation"] v}, with [type] naming the
    quotient carrier and [law] naming exactly one checked representative
    theorem. The quotient's projection omits [law]: its representative is its
    own input. This supplies source correspondence only; the carrier,
    operation, helper and native contracts require their independent
    selections. *)

(** Operation mapping keys may select an actual declaration instance with
    {v [targets.NAME.operations."Theory.constant : source type syntax"] v}.
    Bare operation names retain the original schematic declaration type.
    Annotations supply neither equation evidence nor operational admission.
    {v [targets.NAME.oracles."Theory.constant : source type syntax"] v}
    selects an untrusted oracle the same way, with a [path] and a
    [contract] but no [kind]: it may replace only a constant declared with
    [[oracle]], and the code it names need not agree with the constant's
    definition (see {!Mapping.role}). *)

(** Top-level [mappings] supplies default named source packages to each target.
    A target's [targets.NAME.mappings], including an empty array, replaces the
    default for that target. Each selection retains its original source range.
    [targets.NAME.mappings] selects named checked source packages using an
    array of strings. Each name is resolved in the actual imported generic
    package catalog; importing a package alone does not select it. Package
    names grant no operation or native execution authority. *)

val read : uri:string -> in_channel -> (t, Problem.t list) result
(** Read at most 1 MiB plus one byte, validate UTF-8, then parse the profile.
    No seek or file-size query is required. I/O errors propagate. *)
