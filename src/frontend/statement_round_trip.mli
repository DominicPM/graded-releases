(** Every theorem a checked theory proves displays in the notation of that
    theory, and the display reads back to the theorem's own statement. *)

type report = { theorems : int; failures : string list }
(** The number of theorems examined, and one description of each failure,
    naming the fact. *)

val explicit_syntax : string list
(** The prefixes of the printer's explicit syntax, as [@c("…", …)], which it
    falls back to for a part it cannot write so that it reads back. *)

val check : Theory_document.checked -> report
(** Display each theorem's conclusion as entity cards do: with the finished
    theory's syntax, the declaring command's scope, and the theorem's context
    fixed. A display is a failure when it uses {!explicit_syntax}, does not
    parse back with the readable counterpart of that syntax, scope and context,
    or parses to a proposition that differs from the conclusion up to
    alpha-equivalence and the checked coherence of implicit dictionaries
    ({!Dictionary.equal_up_to_coherence}). This is the same comparison used
    by the printer; distinct dictionary leaves and ordinary terms do not
    become interchangeable. *)
