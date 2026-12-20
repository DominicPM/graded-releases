/* A unit-valued outcome is an event; a returning outcome needs an
   environment response, which the event interface does not provide. */
outcome notify : int -> unit = { impl emulator(_) = () }
instantiation notify

outcome query : unit -> bool = { impl emulator(_) = true }
instantiation query

val Send : int -> unit
function Send x = notify(x)

val Ask : unit -> bool
function Ask () = query(())

val AskAgain : unit -> bool
function AskAgain () = Ask()

/* These user outcomes reuse memory names but not their interface. */
outcome sail_mem_read : unit -> bool = { impl emulator(_) = true }
instantiation sail_mem_read
outcome sail_mem_write : int -> unit = { impl emulator(_) = () }
instantiation sail_mem_write

val FakeRead : unit -> bool
function FakeRead () = sail_mem_read(())
val FakeWrite : int -> unit
function FakeWrite x = sail_mem_write(x)

/* An event cannot mention a width unbound by its type declaration. */
outcome report_word : forall 'n, 'n > 0. bits('n) -> unit = { impl emulator(_) = () }
instantiation report_word
function SendWord(word : bits(8)) -> unit = report_word(word)
