(** Dependency ordering for OCaml's lexically scoped, non-recursive modules. *)
type 'a item = {modules : string list; name : string; dependencies : int list; value : 'a}
type 'a node = Declaration of 'a | Module of string * 'a node list
  | Part of string * string * 'a node list
      (** [Part (name, part, children)]: children of module [name] that the
          surrounding scope needs before the rest of it, declared as module
          [part]. The module [name] itself follows, after everything it needs,
          and includes each of its parts, so its contents are as one module's. *)

type cycle = {problem : Problem.t; closing : int list}
(** A refused placement. [closing] indexes the items that induce one edge of
    the cycle, the edge with the fewest such items: without them that edge,
    and so this cycle, disappears. *)

val order : ?control:Graded.Search_control.t -> ?split:bool -> 'a item list -> ('a node list, cycle) result
(** Dependency indices address the supplied items. A module is serialized once,
    after everything its contents need from the surrounding scope. Dependencies
    between its children are ordered recursively. With [split], a module that
    the scope needs part of before the rest, as a theory module [Arithmetic]
    needs [Data.Boolean] while [Data.Word] needs [Arithmetic], is placed in
    {!Part}s at the level of its children, each part named [<module>_part_<n>] for
    a number unused at that level. A cycle that remains, or any cycle
    without [split], is refused, even when the underlying declarations are
    acyclic; no recursive modules are introduced. *)
