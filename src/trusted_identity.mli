(** The identity of the trusted kernel a build contains. *)

val digest : string
(** The hexadecimal digest of the sources of [src/trusted], with their
    paths: equal for builds of the same kernel, and different once any
    kernel source changes. *)
