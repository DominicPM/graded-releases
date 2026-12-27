(** Allocate target names before lowering or documentation rendering. *)
type visibility = Public | Private | Crate
type destination = {file : string; modules : string list; name : string; visibility : visibility}
type rule = {
  constant : Graded.Kernel.term;
  name : string option;
  file : string option;
  modules : string list option;
  visibility : visibility option;
  source : Graded.Source.range option;
}
type policy = {
  default_name : Graded.Kernel.term -> string;
  constant_name : Graded.Kernel.term -> string;
  (** A default for semantically admitted native constants, selected by the
      current source configuration. This changes naming only. *)
  identifier : string -> bool;
  module_identifier : string -> bool;
  module_name : string -> string;
  (** The target spelling of one component of a source theory's qualified
      name, for the module that holds that theory's definitions by default. *)
  file : string -> bool;
  reserved : string list;
  crate_visibility : bool;
}
type binding = {constant : Graded.Kernel.term; destination : destination}

val portable_path : string -> bool
(** Nonempty relative slash-separated paths, excluding traversal, controls,
    backslashes, drive prefixes and nonportable filename characters. *)

val snake_case : string -> string
(** A source name in lower snake case: capitals become lower case, and one
    after a lower-case letter or digit starts a new word after an
    underscore, so [nzcvFlag] is [nzcv_flag] while a run of capitals such as
    [EQ] stays the one word [eq]. Sub- and superscript digits become digits,
    and any other character is an underscore, never doubled. A name with
    no letter or digit is [value]. *)

val numbered : string -> int -> string
(** [numbered name index] is [name] when [index] is zero, and otherwise [name]
    with the index as a suffix, after an underscore unless [name] already
    ends in one or is written in upper camel case, as a Rust type is: [tree]
    becomes [tree_1] but [Tree] becomes [Tree1]. *)

val declaration : Graded.Kernel.term -> bool
(** A constant, or a constant applied to closed leading arguments, such as a
    helper specialised at its dictionary prefix. *)

val basename : Graded.Kernel.term -> string
(** The unqualified name of a declaration's constant. *)

val allocate : ?control:Graded.Search_control.t -> policy:policy ->
  default_file:string -> rules:rule list -> Graded.Kernel.term list ->
  (binding list, Problem.t list) result
(** Rules address actual typed declarations. Duplicate rules, rules for absent
    declarations, invalid names/paths, unsupported visibility and collisions
    fail. Default names use the source basename; collisions receive stable
    suffixes in canonical declaration/type order. Explicit names never change.
    Source order does not influence allocation. *)

val destinations : binding list -> Graded.Kernel.term -> destination option
(** [destinations bindings] indexes the bindings once; the function it
    returns finds a constant's destination, the first binding's if several
    bind the constant. *)

val qualified : separator:string -> destination -> string
val visibility_name : visibility -> string
