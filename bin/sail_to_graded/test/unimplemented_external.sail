/* Unknown user externals must not become unbound generated names. */
val external_read = impure "external_read" : unit -> int
val external_pure = pure "external_pure" : unit -> int

val ReadExternal : unit -> int
function ReadExternal () = external_read()

val ReadPure : unit -> int
function ReadPure () = external_pure()

val CallReadExternal : unit -> int
function CallReadExternal () = ReadExternal()

/* Neither an unresolved source declaration nor an unknown pure external
   provides an implementation, even when its return type is unit. */
val missing_decoder : unit -> unit
val pure_unit_external = pure "vendor_unit" : unit -> unit
val CallMissingDecoder : unit -> unit
function CallMissingDecoder () = missing_decoder()
val CallPureUnitExternal : unit -> unit
function CallPureUnitExternal () = pure_unit_external()
