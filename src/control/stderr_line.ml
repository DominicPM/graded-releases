(** Whole lines on standard error; see the interface. *)

let print text = prerr_string (text ^ "\n"); flush stderr
