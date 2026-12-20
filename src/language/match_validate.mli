val validate : Syntax_context.t -> ?fixed:Kernel.term list -> Match_spec.t -> unit
(** Validate a rich presentation before compilation or declaration, refusing
    a malformed one with {!Refusal.Refused}. *)
