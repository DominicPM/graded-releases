(** Opt-in partial publication. An export normally succeeds only when every
    root does; under partial publication a refused root is set aside, with
    the symbol responsible for its refusal, and the remaining roots are
    generated again until they all succeed. Each root that is published
    keeps exactly the checked evidence an export of it alone would carry:
    pruning only removes roots, it never weakens a check. *)

type refusal = private {
  root : Graded.Kernel.term;
  cause : Graded.Kernel.term option;
  (** The symbol whose failure refused the root: the root itself, or a
      dependency that failed in planning, functional recovery, recursion
      admission or native lowering. Absent when a generation failure names
      no symbol, in which case every remaining root is refused with it. *)
  problems : Problem.t list;
  (** The cause's own diagnostics. When the cause is a dependency, each also
      relates the dependency's declaration, so the report names it. *)
}

type t = private {
  plan : Plan.t;
  (** The plan restricted to the roots that remain. *)
  generation : Generation.t option;
  (** The successful generation of the remaining roots; absent when none
      remain. *)
  refused : refusal list;
  (** Refused roots, in the order the plan lists them. *)
}

val build : generate:(memo:Functional_program.memo -> Plan.t -> Generation.t) -> Plan.t -> t
(** Set aside the roots that planning refused, then generate the rest with
    [generate], which every attempt passes the same memo so that each
    declaration is recovered once, setting aside after each failed attempt the roots that reach a
    failed symbol, until an attempt succeeds or no root remains. An attempt
    whose failure names no symbol refuses every remaining root, and so do
    problems of the whole plan. A written root that selects nothing, such as
    one naming an unknown theory, is left out with its own diagnostics
    ({!Plan.t.unresolved}) and refuses no other root. Control exceptions from
    [generate] propagate. *)

val refusal_json : refusal -> Graded_wire.Json.t
