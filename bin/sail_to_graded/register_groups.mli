(** The table of register groups, which arranges a model's machine state
    into direct register fields and one record for each group.

    The table is tab-separated, with a [#] comment line or one row on
    each line:

    - [group], a group's name in lower_snake_case and the documentation of
      its record, which describes the subsystem of the model whose registers
      it holds; the groups are emitted in the order of these rows;
    - [subgroup], a previously declared parent group, the subgroup's own
      lower_snake_case name, and the documentation of its record;
    - [theory], a previously declared group and its dotted theory path below
      the register records and group lenses directories. This optional row
      changes file placement without changing the record or register names;
      [record_theory] limits the placement to the record;
    - [registers], a pattern of Sail register names and their group,
      or [root] for direct fields of the machine state.
      A pattern is a register name in which [*]
      stands for any sequence of characters, so [ZCR_EL*] matches [ZCR_EL1]
      and [ZCR_EL3].

    A register belongs to the group of the first pattern that matches its
    name, with [root] leaving it outside the groups. A more specific
    pattern precedes a more general one. {!assign} checks that the table
    assigns every register of the model and uses every rule and group. *)

(** A group of registers. *)
type group = {
  name : string;  (** In lower_snake_case: the record is [name_registers]. *)
  documentation : string;  (** The docstring of the group's record. *)
  parent : group option;  (** The containing group, when nested. *)
}

(** A table of groups and the rules that assign registers to them. *)
type t

(** The rows of a table, read from the lines of the file [file], which
    names it in errors. Raises [Failure] at the first malformed row: one
    of an unknown kind or with the wrong number of fields, a group name
    that is not lower_snake_case, a group declared twice, or a rule whose
    group is not declared before it or whose pattern an earlier rule has. *)
val parse : file:string -> string list -> t

(** {!parse} the lines of a file. *)
val load : string -> t

(** The groups of a table, in the order of their rows. *)
val groups : t -> group list

(** A group's explicit theory path, if the table supplies one. *)
val theory_path : t -> record:bool -> string -> string option

(** The groups from the state field down to the supplied group, inclusive. *)
val path : group -> group list

(** Whether a pattern matches a register name. *)
val matches : string -> string -> bool

(** The group of each of the model's registers, with [None] for a direct
    field of the state. Registers are given by Sail name and returned in
    the order given. Raises [Failure] with every problem found when a
    register matches no rule, a rule is the first match of no register,
    since the model has none it matches or the rules before it take them
    all, or a group has neither a register nor a descendant with one. *)
val assign : t -> string list -> (string * group option) list
