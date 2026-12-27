(** Project a checked publication into its durable, theory-free receipt,
    theory by theory as checking finishes each.

    Each theory added is indexed at once, and a job, on one of up to [jobs]
    domains, writes its theory and source pages, the cards of its own
    declarations, its search rows, the entries of the tagged declarations it
    writes and the fences of its pictures, printing each signature once and
    keeping nothing of it afterwards. A root's page, which presents the
    whole library, is written once every theory is added. What is kept
    across theories is the index's location of each declaration and row per
    theory, the uses between declarations, locale headers, tags, each
    theory's printing scope, each notation's declaration as written
    and the declarations pages cite that no theory owns, whose cards are
    written once the last page citing one, the front page, is; the printing
    scopes are released then, before the rest of the library's pages. Exact page bodies and assets go to the new store at
    [bodies] as they are produced. The result refers to them and holds
    canonical search rows, TikZ occurrence receipts and producer
    diagnostics. It retains no theory, checked command result, theorem or
    proof observation. *)

type t
(** A publication being extracted. Theories may be added from several
    domains at once. *)

val start : ?jobs:int -> ?catalogue:Catalogue.area list -> ?tags:Tag_registry.t ->
  ?asset_root:(Graded.Theory_name.t -> string option) ->
  ?cache:Fragment_cache.t -> ?published:(Graded.Theory_name.t -> string option) -> bodies:string -> base:Graded.Theory.t -> roots:Graded.Theory_name.t list ->
  diagnostic_source:string -> source_fingerprint:string -> documentation_fingerprint:string -> unit -> t
(** Create the store at [bodies] and start [jobs] domains to write pages.
    The grades of every fact the [catalogue] may name are recorded as the
    theory displaying it is added, so that {!finish} can present any part
    of it ({!Catalogue.within}) without that theory.
    A theory's interactive figures are read beneath the root that
    [asset_root] gives for it, the root of the library owning it, and
    published together ({!Figure_assets.gather}); a theory it gives no
    root may have no such figure.
    With a [cache], a theory whose fragment it holds
    ({!Fragment_cache.key}) is not written again. A root uses a separate
    key that includes every shown theory and the rendered overview. A
    theory that runs embedded OCaml, every theory importing one, and a
    root of a site showing one are always written: the source does not
    decide what checking gives. A theory to which [published] gives the
    address of another site publishing its pages, as for a required
    library's ({!Entity_index.create}), is only indexed when it is added:
    its declarations link to that site, and it has no page, search row or
    card here. *)

val add : t -> Graded.Theory_name.t -> Graded.Theory_document.Presentation.t -> unit
(** Add a checked theory after every theory it imports. It is indexed and
    its locales' headers written before this returns; its pages are written
    by a job, which this waits to queue while every domain is busy and
    [jobs] more wait: a checker faster than the writers is held back rather
    than retaining every checked theory meanwhile. After this returns, the extraction keeps the printing scope and any
    waiting job. A root is kept until {!write_roots} or {!finish} writes
    its page.
    The first theory added under a name is the one extracted. A job's
    failure, such as {!Figure_assets.Rejected}, is raised by the next [add],
    so that checking stops at once, or else by {!finish}. *)

val active : t -> string list
(** The names of theories whose pages are being written, in name order. *)

val write_roots : ?catalogue:Catalogue.area list -> t -> unit
(** Once every theory is added, wait for every job and write the root
    pages, presenting the [catalogue] of notable results when there is one,
    which names nothing that the one {!start} was given could not (else
    [Invalid_argument]), and release the roots' checked theories, which
    reach every theory they import: called as soon as checking ends, it
    keeps them from being held while the rest is decided. {!finish} then
    writes the same snapshot as without it. A second call with the same
    [catalogue] does nothing, and with another raises [Invalid_argument]. *)

val finish : ?catalogue:Catalogue.area list -> t -> Documentation_snapshot.t
(** Wait for every job, write the root pages ({!write_roots}) unless they
    are written, presenting the [catalogue] of notable results when there
    is one, the uses of each declaration
    on its theory's page, every breadcrumb, and the front, subject, tag and
    grade pages and the cited declarations' cards, then validate and close
    the store. On failure the extraction is abandoned and the failure
    raised. *)

val abandon : t -> unit
(** Stop the jobs, release every theory and the store, raising nothing. *)

val freeze : ?jobs:int -> ?catalogue:Catalogue.area list -> ?tags:Tag_registry.t ->
  ?asset_root:(Graded.Theory_name.t -> string option) ->
  ?cache:Fragment_cache.t -> ?published:(Graded.Theory_name.t -> string option) -> bodies:string -> base:Graded.Theory.t -> roots:Graded.Theory_name.t list -> diagnostic_source:string ->
  source_fingerprint:string -> documentation_fingerprint:string ->
  (Graded.Theory_name.t * Graded.Theory_document.Presentation.t) list -> Documentation_snapshot.t
(** {!start}, {!add} each theory in {!order}, and {!finish}. *)

val order : (Graded.Theory_name.t * Graded.Theory_document.Presentation.t) list ->
  (Graded.Theory_name.t * Graded.Theory_document.Presentation.t) list
(** The theories, the first under each name, in an order {!add} accepts:
    each theory's imports first, and otherwise by name. *)
