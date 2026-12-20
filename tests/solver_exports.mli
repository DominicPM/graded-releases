(** The library's certifying solvers, exported as the solver codegen tests
    and the checked-in OCaml solvers in [src/automation/solvers] export
    them. Each client theory is checked from the library's sources on first
    use. *)

open Graded_codegen

(** [rational_tables ?constants ?projection runtime rational] maps the
    rationals onto the runtime module [runtime]'s type [rational]: the
    quotient carrier and each operation the solvers reach, with the
    representative law that justifies it. With [constants], as in OCaml, zero
    and one are values. With [projection], the projection [fraction] is the
    runtime's [of_representative]; a mapping no root uses is refused, so only
    an export that builds rationals from representatives selects it. *)
val rational_tables : ?constants:bool -> ?projection:bool -> string -> string -> string

(** [integer_tables ?constants ?euclidean ?natural_embedding runtime integer] maps the
    integer quotient carrier and its arithmetic, comparison, magnitude, and
    total Euclidean and floored division operations to [runtime]. Every row is
    tied to its checked representative law. [natural_embedding] names the
    backend's natural-to-integer function; with [constants], zero and one are
    values rather than nullary functions. [euclidean] may omit the two
    Euclidean operations when a root reaches only floored division. *)
val integer_tables : ?constants:bool -> ?euclidean:bool -> ?natural_embedding:string -> string -> string -> string

(** [sat ?forbid_clones roots] exports the SAT solver's [roots] to Rust
    with the naturals of the shared exact runtime. The target forbids
    copying an array by default. *)
val sat : ?forbid_clones:bool -> string list -> Generation.t

(** [smt ?backend ?forbid_clones ?tables roots] exports the SMT solvers'
    [roots], with the rationals given by [tables]; the Rust target forbids
    copies when [forbid_clones] holds, as it does by default. *)
val smt : ?backend:string -> ?forbid_clones:bool -> ?tables:string -> string list -> Generation.t

val integers : unit -> Generation.t
(** Export the checked all-variable integer driver and structural
    refutation-tree replay over natural unknown identifiers, with monitored
    OCaml work and exact arbitrary-precision integer mappings. *)

(** [compare_checked_in ~test role candidate] checks that the solver
    checked in as [src/automation/solvers/role.ml] and [.mli], read relative
    to [tests], is [candidate]'s implementation and interface below a first
    line naming [test] as its generator, and that [role.assumptions] lists
    [candidate]'s external assumptions ({!Solver_profile.assumptions}). With
    [GRADED_UPDATE_EXPECTED=1] it writes them instead, as
    {!Solver_profile.compare} does. *)
val compare_checked_in : test:string -> string -> Native.candidate -> unit

(** As {!compare_checked_in}, additionally requiring the generation plan to
    have captured its checked inputs, so that the implementation and interface
    record the digest of the definitions and laws they implement
    ({!Graded_codegen.Source_semantics.digest}). *)
val compare_checked_generation : test:string -> string -> Generation.t -> unit
