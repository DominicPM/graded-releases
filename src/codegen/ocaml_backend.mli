(** Shared OCaml naming, settings and compiler command policy. *)
type settings = private {step : string list option; step_inline : bool; forbid_clones : bool; term_codec : bool;
                         persistent_arrays : bool; linear_roots : string list}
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
    writes them as terms, and each root with arguments called on terms. *)

val defaults : settings
(** Ordinary standalone output, with no work hook and copies permitted. *)

val settings : (string * Graded_wire.Json.t) list -> (settings, Problem.t list) result
val reserved : string list
val policy : Layout.policy
val default_file : string
val documentation_destination : Layout.destination -> Doc_ir.destination
val build : settings -> directory:string -> includes:string list -> edition:string option -> Native.artifact list ->
  (Native.command list, Problem.t list) result
val runtime_directories : sdk:string -> string list
