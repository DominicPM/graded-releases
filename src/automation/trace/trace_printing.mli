(** Terms as the automation's traces and diagnostics print them: with the
    printer of the traced theory where one is in force
    ({!Proof_trace.use_printer}), and otherwise in the plain logical syntax,
    which needs no theory's notation. Every engine prints through these, so
    the plain printer is present wherever a term is printed, whatever the
    executable links. *)

val plain : Kernel.term -> string
(** A term in the plain logical syntax. *)

val term : Kernel.term -> string
(** A term as {!Proof_trace.print} prints it, falling back on {!plain}. *)

val summary : Kernel.term -> string
(** A bounded summary of a term, as {!term} prints it. *)
