(** Terms as the automation's traces and diagnostics print them. *)

let plain = Printer.string_of_term (Printer.options Logical_syntax.initial)

let term tm = Proof_trace.print ~fallback:plain tm

let summary tm = Proof_trace.show_term ~fallback:plain tm
