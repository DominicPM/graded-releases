(** Structural checking of an exact constructor exhaustion statement. *)
val matches : ?control:Search_control.t -> Kernel.simple_type -> Kernel.term list -> Kernel.thm -> bool
(** Whether the conclusion states [∀x. ∨c. ∃fields. x = c fields],
    with each distinct supplied constructor exactly once and its fields in
    order. This is a shape check only: callers must separately admit the terms,
    theorem, signature and world. *)
