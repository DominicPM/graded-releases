(** The machine state of a Sail model.

    The registers of the model are the fields of a structure [state], kept
    in the namespace [State] so that each register's own name is free for
    its lens, [pstate : lens State.state process_state], through which the
    translated functions read and write it with [read_register] and
    [write_register]. The model's computations are those of the [sail]
    monad of [Language.Sail] over this state, written [machine α]. *)

open Libsail

(** Read the register group table. The state has one field [g_group] of
    type [g_registers] for each nonempty top-level group. A group record
    holds its registers and the records of its nonempty subgroups.
    Register lenses compose the projections along that path. *)
val load_groups : string -> unit

(** Divide the registers of the whole model, given by Sail name, among the
    groups of the table read by {!load_groups}, if any, before a slice
    keeps some of them. Raises [Failure] unless the table puts every
    register of the model in exactly one group and uses each of its rules
    and groups. *)
val divide : string list -> unit

(** Record the lens name of every register, for the translation of
    function bodies. *)
val declare : ?lens_owner:(string option -> string) -> (Ast.typ * Ast.id) list -> unit

(** The model's interface with its environment, from the outcomes of
    Sail's concurrency interface that it instantiates: the type of its
    memory requests and the fault that aborts one, the events it reports,
    each by its unit-valued outcome's name with its payload, unsupported
    non-unit outcomes, and its exceptions, the union [exception]. *)
type interface = {
  memory_request : Ast.typ option;
  fault : Ast.typ option;
  events : (string * Ast.typ) list;
  boolean_queries : string list;  (** Operations whose answers are Booleans, by Sail name. *)
  integer_choices : string list;  (** Named choices of implementation integers, by Sail name. *)
  unsupported_events : (string * string) list;  (** Refused non-memory outcomes and their reasons. *)
  memory_outcomes : string list;  (** Recognised concurrency-interface memory outcomes. *)
  memory_v2 : bool;  (** The outcomes use version 2 of the interface. *)
  unsupported_memory_outcomes : string list;  (** Memory-named outcomes with unsupported source or signatures. *)
  error : Ast.typ option;
}

val interface : Type_check.Env.t -> ('a, 'b) Ast.def list -> interface

(** Represent selected platform externals as events or Boolean queries
    carrying their declared arguments. Events must be impure and return
    unit. {!check_events} requires a closed payload carrier after erasing
    Sail's scalar refinements. *)
val with_external_operations :
  Type_check.Env.t -> ('a, 'b) Ast.def list -> events:string list ->
  queries:string list -> interface -> interface

(** The outcomes, by Sail name, that are events. *)
val event_names : interface -> string list

(** Give selected nullary functions a named integer choice. Their checked
    bodies must only forward to Sail's unspecified integer primitive. *)
val with_integer_choices :
  Type_check.Env.t -> ('a, 'b) Ast.def list -> string list -> interface -> interface

(** Refuse unit-valued outcomes whose payloads do not have a closed type
    over the translated declarations and the known library types. *)
val check_events : declared:(string -> bool) -> interface -> interface

(** The Graded text of the data type [event], with a constructor for each
    event, when the model reports any. *)
val events : external_events:bool -> interface -> string option

(** Classify every register by whether its name and type translate, retaining
    the diagnostic for each rejection. Only entries with [Ok ()] may be
    declared or passed to [text]. *)
val translatable : (Ast.typ * Ast.id) list -> ((Ast.typ * Ast.id) * (unit, string) result) list

(** The Graded text of the state structure, the [machine] alias and the
    register lenses, for the given registers, each with its type.
    [partial] also emits the carrier for unbounded computations. A
    model without registers has the state [unit], since a structure has at
    least one field. The given registers must have passed [translatable]. *)
val text : partial:bool -> Type_check.env -> interface -> (Ast.typ * Ast.id) list -> string

(** The theories the last state text uses. *)
val imports : unit -> string list

(** The optional placement of a register group's emitted theories. *)
val group_theory_path : record:bool -> string -> string option

type state_section =
  | State_core
  | Register_record of string
  | Vector_lengths
  | Group_lenses
  | Register_lenses of string option

(** All possible sections under the current grouping table, including ones
    that can be omitted for a slice. Available before register declaration. *)
val possible_sections : unit -> state_section list

type model_type = Sail_type of string | Event_type

type state_fragment = {
  section : state_section;
  dependencies : state_section list;
  imports : string list;
  model_types : model_type list;
  text : string;
}

(** Render independent pieces of the state. [dependencies] names other pieces of this
    state. [imports] names the library owners needed to render this piece.
    [model_types] supplies the used model types, whose owners are assigned
    by the model emitter. The record and invariant pieces declare names
    within [State], whereas the machine aliases and lenses remain outside it. *)
val fragments :
  partial:bool -> Type_check.env -> interface -> (Ast.typ * Ast.id) list -> state_fragment list
