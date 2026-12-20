(** Native toolchain observations, separate from source and target proofs. *)
type driver
type edition_verifier = control:Graded.Search_control.t -> edition:string -> arguments:string list ->
  (unit, string) result
val make : backend:string -> program:string -> arguments:string list ->
  parse:(string -> (Compatibility.version, string) result) -> driver
val backend : driver -> string
val with_edition_verifier : edition_verifier -> driver -> driver
(** Return a driver with its own command-edition selector check. This is
    validation policy, carrying no source/native proof authority. *)

val verify_edition : ?control:Graded.Search_control.t -> driver -> edition:string -> arguments:string list ->
  (unit, Problem.t list) result
(** Refuse a missing or unsuccessful driver-owned check. The callback observes
    the same request control; callback exceptions propagate unchanged. *)

type observation = private {
  configured_command : string;
  invocation : string;
  executable : string;
  entrypoint_before : Compiler_identity.t;
  entrypoint_after : Compiler_identity.t option;
  entrypoint_unchanged : bool;
  arguments : string list;
  output : string;
  version : Compatibility.version;
  profile : Compatibility.t;
  version_compatible : bool;
      (** The reported version meets this profile's minimum. *)
  compatible : bool;
      (** At this probe, the version is compatible and its entrypoint snapshots
          agree. Each later build command needs its own snapshot checks. *)
  tested : bool;
  problems : Problem.t list;
}

val probe : ?control:Graded.Search_control.t -> ?program:string -> ?seconds:float ->
  driver -> Compatibility.t -> (observation, Problem.t list) result
(** Run only the driver's version command, without a shell, with bounded
    output and processor time: [seconds], default 5, bounds the processor
    time of the command's process group, with the elapsed safety net of ten
    times it of {!Graded_host.Process_run.processor}, which also bounds the
    entrypoint snapshots taken around it. A below-minimum compiler is retained as an incompatible
    observation. Version compatibility is not native build validation, edition
    testing, source certification, or an update of the profile's tested list.
    Preserve the configured spelling and final invocation name for multicall
    tools such as rustup. Changed snapshots retain the probe output and reported
    version in an unusable observation with explicit problems. Equal snapshots
    do not attest transient executed bytes or identify a delegated compiler.
    Timeout and overflow return distinct refusal problems with a lossless
    bounded output prefix and any post-probe snapshot changes; they cannot
    create an observation without a successfully reported version. *)

val json : observation -> Graded_wire.Json.t
val text : observation -> string
val ocaml : driver
val rust : driver
