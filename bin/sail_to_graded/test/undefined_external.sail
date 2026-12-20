/* A user-specified external is not Sail's UNKNOWN primitive merely because
   its name begins with undefined_. */
val undefined_external = impure "external_side_effect" : unit -> int

val ReadExternal : unit -> int
function ReadExternal () = undefined_external()

val undefined_external_pure = pure "external_pure" : unit -> int
val ReadExternalPure : unit -> int
function ReadExternalPure () = undefined_external_pure()

val undefined_external_unit = pure "external_unit" : unit -> unit
val ReadExternalUnit : unit -> unit
function ReadExternalUnit () = undefined_external_unit()
