(** [graded_cli html]: check theories and write their documentation site. *)

val run : Runtime_options.t -> output:string -> ?publication_output:string -> ?documentation:(string * string) list ->
  require_documentation:bool -> validate_library:bool ->
  render_jobs:int -> tikz_jobs:int -> Graded.Theory_name.t list -> int
(** [output] and, when [output] is a stage to be typeset first, the final
    [publication_output] are validated before any theory is checked.
    Without [names], document the libraries the root and the library path
    offer ({!Runtime_options.site_libraries}). A library the root's
    requires, directly or not, whose site [documentation] gives by name,
    or else its manifest's [documentation] field, is published there
    rather than here: its theories are checked but get no page, and every
    link to what they declare leads to their pages beneath that address
    ({!Graded_presentation.Entity_index.create}).
    Check each theory and everything it imports in a fresh process, freeze a
    versioned snapshot and body store containing no theory or proof state, then let a
    second fresh process write one page for every theory checked, the front
    page and the search data into [output]. The checker process has exited
    before rendering starts, so its loader, kernel and proof graph cannot
    contribute to renderer memory.
    Every theory that fails is reported, with those it kept from being
    checked, and then nothing is written. Each theory's warnings are printed.
    With [require_documentation], each undocumented theory and declaration is
    also reported and fails the command.
    The checking process freezes the snapshot with as many domains as it
    checks with ([--jobs]), since every one of them allocates beside the
    whole checked library; [render_jobs] bounds the fresh renderer's page
    writing;
    [tikz_jobs] separately bounds TeX/Poppler toolchains. Both must be
    positive. Report separate checking, post-check validation and rendering
    progress, timings and process-memory summaries on standard error. TikZ pictures
    in documentation are drawn with [pdflatex] and [pdftocairo] from the
    [PATH], cached in the user's own cache directory
    ({!Graded_presentation.Tikz.default_cache}). When a theory read for the
    check draws one, a missing tool or an unusable cache
    ({!Graded_presentation.Tikz.ready}) fails the command before any theory
    is checked; without pictures neither is needed. A picture that still
    cannot be drawn, whether TeX rejects it or the toolchain has gone since,
    is shown as its source and fails the command. Interactive figures reference JavaScript and companion SVG
    files beneath the configured root's [assets/diagrams/]; these are
    validated before rendering and copied without executing scripts.
    Missing assets fail publication. The notable results selected by the root's
    [documentation.json], or its optional [README.md] by default, lead the
    front page and each named theory's page ({!Graded_presentation.Catalogue}). Exit status 1 if a
    theory fails to check, a page links an anchor no page defines, a picture
    cannot be drawn, the catalogue names a fact no theory
    declares, or documentation required is missing; 3 if the checker itself
    failed. Only a run that exits 0 replaces the site at [output], by
    {!Graded_presentation.Site_directory.publish}; any other leaves it as it
    was.

    Publication requires physical sources and the actual checked source text
    to agree with an inventory captured before checking. Added, removed or
    changed sources refuse publication before validation and site replacement.
    Configuration and catalogue/tag Markdown are captured before checking
    and must still match before rendering and at staged-site acceptance.
    [validate_library] additionally requires all sources in that initial
    inventory to have been checked, no warnings or missing documentation, which
    its report lists and which fail the command, and
    theorem-statement round trips. It validates the
    same checked snapshots used for publication, without replaying proofs. *)

val publish_synopsis : string

val publish : unit -> int
(** [graded_cli publish]: install a complete, separately finished site at its
    output by the protocol of {!Graded_presentation.Site_directory.publish},
    which is how a site that was typeset after rendering is published. *)
