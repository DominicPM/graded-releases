/* Diagnostic contracts must retain effects in their arguments. */
val Format : string -> string
function Format text = text
register Sample : bits(8)
val PrintSample : unit -> bits(8)
function PrintSample () = { print_endline(Format("hello")); prerr_bits("sample", Sample); Sample }
val print_log = pure {interpreter: "print_endline", cpp: "print_log", lem: "print_dbg", _: "print_endline"} : string -> unit
val ReadLogMessage : unit -> string
function ReadLogMessage () = if Sample == 0x00 then "zero" else "nonzero"
val TraceSample : unit -> unit
function TraceSample () = print_log(ReadLogMessage())
val print_string = pure "print_string" : (string, string) -> unit
val DisplaySample : unit -> unit
function DisplaySample () = { print_string("sample", ReadLogMessage()); print_bits("sample", Sample) }
val unresolved_unit : unit -> unit
val Missing : unit -> unit
function Missing () = unresolved_unit()
