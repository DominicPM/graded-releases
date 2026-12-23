(** Shared OCaml naming, settings and compiler command policy. *)
type settings = private {step : string list option; step_inline : bool; forbid_clones : bool; term_codec : bool;
                         equation_table : bool; persistent_arrays : bool; linear_roots : string list}
(** [step], absent by default, names an external [unit -> unit] work hook.
    Entries of recursive definitions call it, and native array traversals
    call it once for each entry they visit; nonrecursive helpers do not, so
    every loop iteration costs a constant charge. Its exceptions propagate,
    allowing a host to enforce cancellation and budgets. Computed constants
    whose evaluation can reach a charge become functions taking [unit], so
    their work starts only when a caller invokes them under its control.
    Returning normally adds no proof authority to native computation.

    [step_inline], false by default, is set by naming the hook module's
    contract, ["scope-counter"]: every call of the hook becomes
    [Work_hook.step ()], a support function that counts the step inline
    as [Solver_control] documents and calls the hook only for a full batch
    or another domain's scope ({!Ocaml_step}). It needs [step].

    [forbid_clones], false by default, refuses a program that
    {!Functional_ownership} finds would copy or share a value holding an
    array, listing every such site.

    [linear_roots] lists source functions whose calls must be free of
    array copies even in a unit containing persistent operations. Each
    must take and return closed data free of callbacks, and may only
    borrow arrays passed by the caller. Arrays it returns cease to be
    owned before the caller receives them.

    [arrays], absent by default, lets {!Functional_ownership} decide where
    arrays are updated in place: everywhere ([Linear_array]) when the
    program uses each value holding one once, and otherwise at the sites of
    the classes it finds owned. Set to ["persistent"], it keeps every array
    persistent: no [Linear_array] and no owned site, whatever the analysis
    would say, which is then not run. Every value is immutable, so neither
    a copy site nor the order in which operands are evaluated can change a
    result. It excludes [forbid_clones], since no array is then copied to
    be updated.

    [term_codec], false by default, ends the generated unit with a functor
    [Term_codec (T : Term_view.S)] of the runtime's [Term_view]: a codec for
    each type the roots reach, which reads native values from host terms and
    writes them as terms, and each root with arguments called on terms.

    [equation_table], false by default, publishes beside the generated unit,
    under its name with the extension [.equations], the digest of each
    constant's equations that the export was generated for
    ({!Graded.Native_search.equation_digests}), one to a line: the digest, a
    space and the constant's qualified name. A host that links the unit can
    then tell when the library has changed since. The [Term_codec] functor
    holds the same table, so the two options exclude each other. *)

val defaults : settings
(** Ordinary standalone output, with no work hook and copies permitted. *)

val settings : (string * Graded_wire.Json.t) list -> (settings, Problem.t list) result
(** Read the options of a target; an unknown option or a value of the wrong
    shape is refused. *)

val reserved : string list
(** The OCaml keywords and [Stdlib], which no generated identifier may be. *)

val stdlib_values : string list
(** The [Stdlib] values that generated code names unqualified, as
    [Stdlib.fst] is printed [fst] whenever no generated top-level value of
    that name exists. A local binder of the same name would capture them and
    silently change a program's meaning, so no generated local takes one. *)

val policy : Layout.policy
(** How generated OCaml is named: snake-case values, capitalised modules,
    none of the {!reserved} words, and [.ml] files whose module names are
    valid. *)

val default_file : string
(** The file of the generated unit when a symbol names none, [graded.ml]. *)

val documentation_destination : Layout.destination -> Doc_ir.destination
(** The documentation name of a declaration: the unit's capitalised file name
    and its qualified path. *)

val build : settings -> directory:string -> includes:string list -> edition:string option -> Native.artifact list ->
  (Native.command list, Problem.t list) result
(** The compiler commands, one per interface and then one per source, that
    compile the generated files of [directory] with every warning an error,
    searching [includes] for the runtime. An edition is refused, since OCaml
    has none, and so are two units of one module name. *)

val runtime_directories : sdk:string -> string list
(** The directories of an SDK that hold the runtime's compiled interfaces. *)
