(** Typed observation equations. The recursive function is a free variable. *)
type clause = {
  left : Kernel.term;
      (** An observation of the function, [obs (f p₁ … pₙ) i₁ … iₘ], or, in
          constructor form, the function itself, [f p₁ … pₙ], which
          {!Corec_view.observe} turns into an observation before definition. *)
  right : Kernel.term;
  patterns : Match_spec.pattern list;
  guard : Kernel.term option;
}
type t = { name : Ident.t; signature : Kernel.simple_type; clauses : clause list }
