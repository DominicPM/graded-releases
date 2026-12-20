(** Observed entrypoint snapshots, not attestations of executed compiler bytes.
    A wrapper's delegated compiler is outside this observation. *)
type t = private {
  path : string;
  device : int;
  inode : int;
  bytes : int;
  modified : float;
  changed : float;
  permissions : int;
  digest : string;
}

val capture : ?control:Graded.Search_control.t -> ?seconds:float -> string ->
  (t, Problem.t list) result
(** Follow the supplied invocation to a regular executable file, read at most
    256 MiB with request polling and a deadline, and compare descriptor/path
    metadata around the read. Preserve the invocation separately when launching
    multicall tools. Cancellation and resource exhaustion propagate unchanged. *)

val equal : t -> t -> bool
val json : t -> Graded_wire.Json.t
val describe : t -> string
