(** Shared elaboration of theory and proof-local declaration bundles. *)
val define : ?local:bool -> ?fixed:Kernel.term list -> ?resolve:(Ident.t -> Kernel.thm list option) ->
  ?on_occurrences:(Parser.occurrence list -> unit) -> control:Search_control.t -> range:Source.range ->
  Theory.t -> Ident.t -> Source.range list -> (Theory.t, Diagnostic.t) result
(** Elaborate declarations in order against an isolated preview, so included
    notation is available to subsequent declarations. Capture resolved facts
    and notation without activating them in the returned theory. Fixed
    parameters default to the current locale's; proofs supply their variables.
    With [local:true], facts supplied by [resolve] retain their kernel hypotheses,
    context and grade in a proof-local bundle. Otherwise the bundle is exported
    from the current locale and transported through checked interpretations.
    A failed declaration leaves the input theory unchanged. *)
