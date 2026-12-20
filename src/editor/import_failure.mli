(** A failure inside an imported theory belongs, for the importing document,
    at the import clause that brings the failing theory in. *)

val imports : Graded.Source.t -> (Graded.Theory_name.t * Graded.Source.range) list
(** The theories a source's header imports, in source order, each with where
    it is named. A source that does not parse gives the imports read before
    its first error. *)

val anchor : root:Graded.Source.t -> sources:(Graded.Theory_name.t * Graded.Source.t) list ->
  Graded.Diagnostic.t -> Graded.Diagnostic.t
(** [anchor ~root ~sources diagnostic] returns [diagnostic] unchanged when it
    lies in [root]. Otherwise the result lies on the first of [root]'s import
    clauses, in canonical name order, whose import closure within [sources]
    (the theory sources read while checking [root]) contains the failing
    source. Its message names the imported theory, any theory that brings the
    failing one in, and the failure's location as [File.grd:line:column]
    before the original message. Code, details and suggestions are kept, and
    the original location is prepended to the related locations. When no
    import chain reaches the failing source, the result lies at the start of
    [root]. *)
