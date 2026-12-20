(** Native compiler validation, distinct from proof reconstruction. *)
type execution = {
  invocation : string;
  arguments : string list;
  output : string;
  attempted : bool;
  succeeded : bool;
  process_status : Unix.process_status option;
  refusal : Graded_host.Process_run.refusal_reason option;
  entrypoint_before : Compiler_identity.t option;
  entrypoint_after : Compiler_identity.t option;
  entrypoint_unchanged : bool;
}
type edition_status = Not_required | Accepted | Refused | Not_checked
type edition_check = {
  description : string;
  arguments : string list;
  status : edition_status;
  problems : Problem.t list;
}
type t = private {toolchain : Toolchain.observation option; edition_checks : edition_check list; executions : execution list;
                  validated : bool; edition_checked : bool; problems : Problem.t list}
val run : ?control:Graded.Search_control.t -> ?compiler:string -> ?seconds:float -> ?includes:string list ->
  ?sdk:string -> registry:Backend.t -> target:Profile.target -> directory:string -> Generation.t -> t
(** The directory must contain the exact candidate sources and a private
    [.graded-build] directory. [includes], by default none, are the
    directories of the compiled external modules the units name, which the
    backend searches after the units' own (see {!Generator.S.build}), and
    after them the directories of the Graded SDK [sdk], when given, that hold
    the target's runtime (see {!Generator.S.runtime_directories}). Probe
    the compiler, enforce its profile minimum,
    then execute backend-owned argument lists with bounded output and
    processor time: [seconds], default 30, bounds each command's process
    group, with an elapsed safety net of ten times it, and the probe has at
    most 5 of them. Stop
    after the first failed command. Keep actual observations and diagnostics;
    compare observed entrypoint snapshots around each command, preserving the
    invocation name needed by multicall tools. Snapshot changes invalidate
    validation while retaining completed output and partial command history.
    Snapshots do not attest executed bytes or delegated compiler identities.
    A selected edition additionally needs the driver's check of every actual
    command's edition selection; profile metadata alone grants no such claim.
    Preserve planned argument lists and partial check status if preflight fails.
    Timeout and output overflow retain a bounded output prefix, the refusal
    reason and any process status observed before cleanup. A failed command's
    problem quotes the opening lines of its output, so that its one line
    says why the unit did not compile.
    Never add an observed compiler to a profile's tested-version list. *)

val json : t -> Graded_wire.Json.t
