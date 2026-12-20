/* The sequential Sail library defines this function; its symbolic variant
   is an external. The argument read must be retained before the call. */
$include <concurrency_interface.sail>
register Target : bits(64)
val Announce : unit -> unit
function Announce () = sail_branch_announce(64, Target)

/* A computed width is not silently discarded by library-call lowering. */
val Width : bool -> int(64)
function Width flag = if flag then 64 else 64
val ComputedWidth : bool -> unit
function ComputedWidth flag = sail_branch_announce(Width(flag), Target)

/* An effectful width is evaluated before it is omitted from the target call. */
register WidthFlag : bool
val EffectWidth : unit -> int(64)
function EffectWidth () = { WidthFlag = true; 64 }
val EffectfulWidth : unit -> unit
function EffectfulWidth () = sail_branch_announce(EffectWidth(), Target)

/* Keep the wrapper and the marker it calls from the same Sail library
   source. In the symbolic profile the marker is an external. */
function IgnoreTargetWrite() -> unit = sail_ignore_write_to(ref Target)
