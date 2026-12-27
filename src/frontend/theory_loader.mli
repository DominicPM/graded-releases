(** Persistent, dependency-aware loading of checked theory documents. Imports
    are visited in canonical name order and joined commutatively. When [read]
    supplies the theory {!Namespace.prelude}, every theory outside the prelude
    depends on it as if it imported it, and opens it pervasively
    ({!Namespace.pervade}); without one, theories have no prelude. *)
type t

type import_identity
(** A lightweight checked source/signature/import identity. Metadata-only
    relocations share it; it retains no imported proof-context snapshots. It
    also records the theories the documentation's explicit links reach, whose
    resolution importers join: a version whose links reach others does not
    share it. *)

type navigation
(** The explicit theory links of an entry's documentation and the theories
    they last resolved to: a cache, so that a warm entry whose links resolve
    as before is neither lexed nor resolved again. *)

(** What an entry holds of its theory's check. An entry released
    ({!release}) serves importers, but no load that requests its theory,
    which is checked again; one released whole serves no later load at
    all. *)
type held =
  | Base  (** The built-in base, which has no checked document. *)
  | Whole of Theory_document.checked  (** The checked document with its commands' results. *)
  | Without_results of Theory_document.checked
      (** The checked document without its commands' results
          ({!Theory_document.without_results}), as the entries a session
          keeps for importers are. *)
  | Released
      (** Released whole, keeping only its identity and, as its [theory],
          what importers read of it ({!Theory.for_importers}). *)

type entry = private {
  held : held;
  theory : Theory.t;
  dependencies : (Theory_name.t * Theory.t) list;
  identity : import_identity;
  navigation : navigation;
  interface : string option Deferred.t;
      (** The interface digest of the theory the entry publishes
          ({!Theory_interface.digest}), taken when first needed. A recheck
          whose digest equals it keeps publishing that theory, under its
          identity, so that importers are not checked again; the entry then
          holds the recheck's document, and its [theory] is still the one
          published before. *)
}

val checked : entry -> Theory_document.checked option
(** The checked document an entry holds, with or without its commands'
    results: [None] for the base and for an entry released whole. *)

type identity_view =
  | Builtin_source of Theory_name.t
  | Checked_source of { name : Theory_name.t; source : Source.t; imports : import_identity list; reusable : bool;
                        interface : string option option }
      (** [interface] is the theory's interface digest
          ({!Theory_interface.digest}) once taken: [None] until then, and
          [Some None] for a theory with none. A load takes the digests of a
          theory's imports before asking its verifier about the theory. *)

val identity_view : import_identity -> identity_view
(** Read-only source inputs for a portable input key. This is not proof
    evidence and exposes no way to manufacture a checked identity. *)

val closure_lookup : (Theory_name.t -> Source.t -> 'key) -> import_identity list ->
  'key -> (Theory_name.t * Source.t) option
(** [closure_lookup project imports key] is the checked theory of the
    transitive import closure of [imports], themselves included, that
    [project] gives [key], with its source: the first such theory a
    breadth-first walk from [imports] reaches, each key once. The walk goes
    only as far as each lookup needs, so a near import is found without
    crossing the ancestry of another, and a key the closure lacks costs one
    walk of it. Built-in theories are not looked at. Safe to call from
    several domains. *)

type verification_input = {
  verification_base : Theory.t * import_identity;
  verification_document : Theory_syntax.t;
  (** Its name and source, which a session keys on; in a check releasing
      {!Documents}, perhaps only the header of an import ({!create}'s
      [vouched]), whose whole document {!install} is then given if it is
      wanted. *)
  verification_imports : (Theory_name.t * Theory.t * import_identity) list;
  verification_control : Search_control.t;
}

type verification_session = {
  image : Theory_document.image option;
  (** Stored theorems for the theory's obligations ({!Theory_document.image}).
      The loader offers them only to a theory it loads as an import, never to
      a requested root, whose authored proofs always execute. *)
  interface : string option option;
  (** The interface digest of the theory {!install} installs, as the pack
      its image was read from records it ({!Pack.interface}), or [None] when
      none does. The loader names the installed theory by it in its
      importers' keys in place of taking {!Theory_interface.digest} of it,
      which gives the same digest. *)
  exportable : bool;
  (** Whether the theory's image reads alike over {!Theory.export_join} of
      its imports as over the theory its imports joined. The loader then
      installs an import that keeps no document past its importers, and
      whose [interface] is known, over that join ({!install_exported}),
      and lets no other load share it: what the theory exports, its own
      declarations, is what it would have been, but its imports' facts are
      not joined into it. *)
  install_exported : linked:(string -> bool) -> Theory_syntax.t -> Theory.t -> Theory_document.checked option;
  (** [install_exported ~linked document view] is the theory installed
      whole from its image over [view], {!Theory.export_join} of its
      imports, with its documentation resolved as its image records, or
      [None] where that is not how resolving it again with the theories
      [linked] names would resolve it, or the image is not
      [exportable]. *)
  observe_proved : Theory_document.proved_obligation -> unit;
  install : Theory_syntax.t -> Theory.t -> Theory_document.checked option;
  (** [install document initial] is the theory installed whole from its
      image over the theory [initial] its imports joined, elaborating none
      of its commands, or [None] to check it. The loader asks only for an
      import, never for a requested root. [document] is the session's own,
      or, for a session opened on an import's header, either that header,
      when the import keeps no document past its importers and [interface]
      is known, or its whole document. *)
  complete_theory : Theory_document.checked -> unit;
  close_verification : unit -> unit;
}
(** A session for one theory. [observe_proved] observes each completed proof
    obligation, from source or from [image]. All source command semantic
    stages still execute. [complete_theory] runs only after all declarations
    succeeded. Retain neither the session nor its lexical theories beyond
    this call, except for bounded background work on the checked theory, as
    {!Theory_image.verifier}'s encoding of its image. [close_verification]
    must be idempotent and nonraising; it releases all captured state and
    runs on every source outcome, cancellation or exception, including a
    failure in [complete_theory]. The factory owns cleanup until it returns
    a session; only then does the loader own this obligation. *)

type verifier = verification_input -> verification_session option
(** Optional sessions, such as {!Theory_image.verifier}'s. Source
    elaboration, finalisation and publication remain mandatory.
    Extension-backed theories, traced work, private edited targets and every
    theory importing one, directly or not, do not create sessions while they
    check; the unchanged imports of a private check do, and so does a
    proposal once {!promote_proposals} makes it canonical, completing its
    session at once with the theory it checked. Warm/shared results need not
    open a session again. A verifier must treat a bad or missing image as a
    fallback to source and preserve cancellation and resource exhaustion. *)

val create : ?verifier:verifier -> ?recorded:(Theory_name.t -> float option) ->
  ?admit:(importer:Theory_name.t -> Theory_name.t -> (unit, string) result) ->
  ?vouched:(Theory_name.t -> Source.t -> bool) -> Theory.t -> t
(** The supplied base is a built-in theory and needs no source resolver.
    [admit] says whether a theory may import another, as the libraries of a
    library path do ([Graded_editor.Library.admits]); by default every
    import is admitted. Discovery asks it about every import, the prelude's
    implicit one included, and rejects one it refuses with an
    [import.boundary] diagnostic at the import, giving its reason.
    [vouched] says whether an image store vouches that this front end read
    exactly this source of the named theory without failure, as a pack of
    its images does ({!Theory_image.vouches}); by default none is. A check
    releasing {!Documents} then reads only the import's header until it
    wants the rest, so a caller that reads an import's commands from what
    [on_checked] shows it gives none. [recorded] says how many seconds a
    theory's latest check took, where that is known, as
    {!Theory_image.recorded_seconds} does; by default nothing is. A load
    dispatches first the theory with the longest path of checking still to
    do above it to the load's roots, each theory on it weighing its recorded
    seconds, or without a record its source's size at the rate at which the
    recorded theories of the load were checked. *)

val entries : t -> (Theory_name.t * entry) list
(** The checked theories of the current dependency closure, by name. *)

val retain : previous:t -> t -> t
(** Retain previous warm entries beyond the latest dependency closure. Entries
    from the latest load take precedence. Future loads still validate all source
    and dependency identities. The two loaders must share the actual base. *)

type status =
  | Passed  (** The theory checked. *)
  | Failed of Diagnostic.t  (** The theory itself failed, for this reason. *)
  | Blocked of Theory_name.t  (** The theory was not checked, since this theory it imports failed. *)

type profile_route =
  | Setup
  | Memory_entry
  | Shared_result
  | Retained_failure
  | Whole_image
  | Document

type profile_outcome = Completed | Rejected_check | Interrupted_check

type profile_command = {
  line : int;
  heading : string;
  seconds : float;
  outcome : Theory_document.command_outcome;
  methods : string list;
  (** The methods its proofs called and the engines they entered, as
      {!Theory_document.timing.methods} names them; none if it was interrupted. *)
  phases : (string * float) list;
  counts : (string * int) list;
}

type profile_timing = {
  slowest_command : profile_command option;
  slow_commands : profile_command list;
  (** Up to five command timings in descending duration, breaking ties by source position. *)
  route : profile_route;
  outcome : profile_outcome;
  lookup_seconds : float;
  coordinator_wait_seconds : float;
  prepare_seconds : float;
  worker_wait_seconds : float;
  work_seconds : float;
  shared_wait_seconds : float;
  image_read_seconds : float;
  document_seconds : float;
  image_record_seconds : float;
  document_steps : int;
  document_uncharged_steps : int;
}

type profile_event =
  | Profile_roster of Theory_name.t array
  | Profile_finished of int * profile_timing
  | Profile_closed of (Theory_name.t * status) list
(** Timings of one ordinary closure, in seconds from a monotonic clock.
    The roster uses canonical closure order and supplies the indices used
    by the measurements. A measurement may arrive from a worker domain.
    The final verdicts arrive in roster order on the calling domain. They
    include failed and blocked theories. Cancellation or discovery failure
    may prevent final verdicts or the roster.

    [lookup_seconds] is the warm probe. [coordinator_wait_seconds] is the
    interval between an unsuccessful probe and preparation.
    [worker_wait_seconds] is the interval from preparation to worker start.
    [work_seconds] includes shared wait and synchronously observed image
    and document work. Shared wait includes regaining the worker slot.
    [image_record_seconds] includes submitting an image for recording and
    any synchronous recording, but not background encoding after return.
    [document_seconds] includes re-elaboration if stored proof certificates
    were used. The slowest executed command, if any, is timed at the
    execution boundary and identified by its zero-based source line.
    Ties retain the first command. Values in different rows may overlap
    in real time.

    [document_steps] counts the work units ({!Work_budget}) that checking
    the theory's commands charged on its checking domain, and is zero when
    no command ran. When no stored proof certificate discharged an
    obligation it depends on the theory, its imports and the prover, not
    on the machine, so it compares the cost of a check across builds.
    [document_uncharged_steps] counts the work units charged on that domain
    within the uncharged sections of the check
    ({!Work_budget.measured_uncharged}): computing values that are shared
    or cached, such as deferred values and a theory's tables, which
    [document_steps] leaves out. Which theory computes a shared value first
    depends on what was checked before it, so this count varies with the
    order of a closure's checks, but a markedly larger count across builds
    shows work the charged count cannot. *)

type profile_observer = {
  now : unit -> float;
  report : profile_event -> unit;
}

(** A monotonic clock in seconds, safe to read on the calling domain and
    checking domains. [report] may be called concurrently. *)

type activity =
  | Discovering of {read : int; found : int; latest : Theory_name.t}
      (** Discovery, parallel when [jobs] exceeds one, has read [read] of the
          [found] theories that the requested theories, or those read so
          far, name, the requested ones among them, and read [latest] last.
          [found] grows as theories are read; once all are read it counts
          the closure, and the built-in base theory if one names it.
          Reported on the calling domain, whenever the counts change,
          before {!Closure}. *)
  | Closure of int
      (** Discovery has found the requested theories and every theory they
          import, directly or not: this many in all. Reported once, on the
          calling domain, before any of them is queued. *)
  | Queued of Theory_name.t
      (** A theory's imports have checked, and its check waits for a free
          processor, which other loads may hold. *)
  | Checking of Theory_name.t  (** A theory's check begins on a processor. *)
  | Commands of Theory_name.t * int * Source.range option
      (** A theory being checked has checked this many commands, the reused
          prefix among them, and begins the next, which the range locates:
          reported before each command, so that how long a theory has been
          quiet is how long its current command has run. [None] once every
          command is checked. *)
  | Finished of Theory_name.t  (** A theory's check has ended, whatever its outcome. *)
  | Checked of Theory_name.t  (** A theory checked successfully, published as it completes, after its imports. *)
  | Check_failed of Theory_name.t
      (** A theory's own check failed, reported as {!Checked} would be.
          Those importing it are not checked, and report nothing. *)
  | Surveying of Theory_name.t * int * Source.range option
      (** Reported by a caller, not by a load: a theory whose check failed is
          being checked past its failures ({!Theory_document.survey}), this
          many commands after the first failed one surveyed, and the next,
          which the range locates, about to be; [None] once none is left. *)
  | Waiting of string
      (** A shared load waits for the authority, held by the load this
          describes, as ["the editor's snapshot for load of Top"]. A load holds
          it only to take a snapshot or to publish, so such a wait is brief. *)
  | Acquired of float  (** A shared load that waited acquires the authority after this many seconds. *)
  | Awaiting of Theory_name.t * string
      (** The load of this requester, as ["the editor"], is checking this
          theory at the same source and dependencies, and its outcome, an
          entry or a failure with its prefix, is awaited. *)
  | Warned of Theory_name.t * Diagnostic.t
      (** A requested theory being checked read as a variable a name that a
          theory of its ancestry, hidden from it, declares as a constant
          ([term.hidden_constant]). It is reported as soon as the name is
          read, before the command's proof is searched, so that a check
          stopped while that proof searches can still say so; the command's
          result, or its failure, reports it again. *)
(** What a load is doing, for a progress display. *)

val consume : ?jobs:int -> t -> read:(Theory_name.t -> (Source.t, string) result) -> Theory_name.t ->
  (Theory_name.t -> Theory_document.checked -> unit) -> (unit, Diagnostic.t) result
(** Check a theory's closure as {!load} does, handing each theory's checked
    result to the consumer on the calling domain as it is published, after its
    imports, and then releasing it. Only each theory's signature and theorems stay in memory, which
    is what lets one process read a closure larger than memory could hold
    with its proofs and documents. No loader is returned, since its entries
    would have lost the checked results that reuse and documentation need. *)

val load : ?jobs:int -> ?max_theories:int -> ?max_depth:int -> ?control:Search_control.t -> ?on_steps:(int -> unit) ->
  ?backend:Theory_document.backend -> ?on_failure:(Theory_document.prefix -> unit) ->
  ?on_progress:(Theory_document.progress -> unit) -> ?on_activity:(activity -> unit) -> ?concurrent_reads:bool ->
  ?fork_proofs:bool -> t -> read:(Theory_name.t -> (Source.t, string) result) -> Theory_name.t ->
  (t * entry, Diagnostic.t) result
(** Check independent theories concurrently after all imports succeed. [jobs]
    defaults to {!Theory_scheduler.default_jobs}, the processor's cores; one
    checks sequentially.
    Discovery and canonical cache publication belong to the caller; progress
    callbacks can run on checking domains as described below. With more
    than one job, discovery reads and parses the closure's sources, and
    lexes their documentation for theory links, on the calling domain
    helped by idle pool workers ({!Theory_scheduler.assist}), as soon as an
    import names each; its every decision and diagnostic is then made on
    the calling domain, in the order and with the outcome of a sequential
    walk. A theory unchanged since its warm entry was checked is not parsed
    again. [read] is called on one domain at a time unless
    [concurrent_reads] (default [false]) vouches that it may be called on
    several at once, which lets their reads overlap too.
    [max_theories], when supplied, is a positive explicit bound on the number
    of distinct theories discovered, including the requested root. Omitting it
    leaves discovery unbounded by theory count. [max_depth] is a positive bound
    on import depth and defaults to 256.
    Each theory is checked under its own default search allowance, exactly as
    when it is loaded alone, so its outcome depends neither on the request nor
    on which other theories this load rechecks. An explicit control supplies
    cancellation and trace, never steps. [on_steps] receives, on the calling
    domain and as each theory is published, the steps each theory of the
    closure used under its allowance; a reused theory uses none. [on_failure]
    receives the commands that checked of the first canonical failure, the
    one the load is rejected with. Cancellation joins all workers.
    [fork_proofs] (default [false]) forks proofs as for {!check}; only the
    editor's checks of its documents ask for it, never a research
    session's loads, whose every result must be final when it is read.
    Reuse requires unchanged source and checked dependency identities. A
    metadata-only revision relocation preserves identity only when its source
    text, actual nominal declarations and checked import identities agree.
    Changed automation registrations therefore invalidate descendants too. Edited
    extension-free theories reuse unchanged prefixes. Per-theory extension
    sessions initialise imported modules afresh; their proof calls are not
    replayed, and their results and failures are never reused from a warm cache.
    Only the requested theory, and only of a load, not a check, is checked
    with the observations of its proofs in hand; those of every other theory of the closure are replayed when
    {!Theory_document.snapshots} first asks for them, since they are most of
    what a checked theory holds in memory. For the same reason each of those
    others forgets, once checked, the proof-search caches its snapshots share
    ({!Theory_document.forget_caches}). As each theory is published, the
    process relieves any memory pressure ({!Runtime_memory.reclaim}), so that
    a load of many theories hands back what the finished ones no longer need.
    Cycles, missing sources, header mismatches and failed ancestors reject the
    load. A failure blocks only the theories importing it: the others are
    still checked, so that what the load finished is retained, before the
    first canonical failure rejects it. The built-in base name is reserved.
    That failure alone may report its read-only prefix, which is never an
    importable cache entry. Each theory's check is queued in the shared pool
    by the length of the chain of source still to check above it, longest
    first.
    All hosts close on their owning domains. [on_progress] observes the
    commands of the requested theory, not its imports, on its checking domain as
    {!Theory_document.check} reports them. [on_activity] observes every
    theory of the closure; {!Commands}, {!Finished} and {!Awaiting} can arrive
    from the domain checking the theory. Both progress callbacks must therefore
    be safe to call from any domain. The result contains this closure. *)


(** What a check keeps of each theory once its consumer has seen it. *)
type release =
  | Keep  (** Everything, its commands' results included. *)
  | Results
      (** All but its commands' results ({!Theory_document.without_results}):
          the document, the theories and the identity, which importers and
          warm reuse need. *)
  | Documents
      (** Only what the importers of this check read of its theory
          ({!Theory.for_importers}), and its identity, until they have all
          taken it: a caller that will not load again over the returned
          loader, as a site build or a command-line check, holds no theory's
          parsed document, nor the tables its imports joined, nor any theory
          no importer still needs. The returned loader keeps only the
          requested theory, released so. An ancestor of a theory an
          extension host checks keeps its document, as with {!Results}, for
          the host. A later load checks a theory released so again, and so
          the theories importing it.

          Such a check reads only the header ({!Theory_syntax.parse_header})
          of an import that {!create}'s [vouched] accepts and that is
          neither requested nor edited, and installs it over that header when
          its whole image is current and the pack it is read from records its
          interface digest; otherwise it reads the import whole before
          checking it. [on_checked] is then shown that import's document as
          its header. Where its image reads alike over the join of what its
          imports declare themselves ({!Theory.export_join}), as most do, it
          is installed over that join, with its documentation resolved as
          its image records: [on_checked] is shown a theory that holds its
          own declarations and what its imports join of their classes,
          locales and signatures, but not their facts or registrations, and
          its importers join what it exports, as they would have. *)

val check : ?jobs:int -> ?max_theories:int -> ?max_depth:int -> ?control:Search_control.t -> ?on_steps:(int -> unit) ->
  ?backend:Theory_document.backend -> ?on_activity:(activity -> unit) -> ?concurrent_reads:bool ->
  ?on_checked:(Theory_name.t -> Theory_document.checked -> unit) -> ?on_profile:profile_observer -> ?release:release ->
  ?fork_proofs:bool -> t -> read:(Theory_name.t -> (Source.t, string) result) -> Theory_name.t ->
  (t * (Theory_name.t * status) list, Diagnostic.t) result
(** Check a theory and everything it imports as {!load} does, except that a
    theory that fails blocks only the theories importing it, directly or not:
    every other theory is still checked. Returns the loader with the theories
    that checked, and every theory of the closure with its status, in
    canonical order; a blocked theory names the first canonical failure among
    its imports. Discovery failures, such as a cycle or a missing source,
    still reject the whole check.

    [on_checked] sees each theory that checks, once, as soon as it has: on
    the domain that checked it, after its verification session has completed
    (so that its image write is queued), before any theory importing it is
    dispatched; a theory taken unchanged from the loader's warm entries is
    seen on the calling domain as it is taken. Calls for independent
    theories can therefore overlap, and the callback must be safe to call
    from any domain. It holds its domain while it runs, which bounds how
    many theories it handles at once by [jobs]. An exception it raises ends
    the check, as a defect of the checker outside any theory does; a control
    exception propagates as ever. Once [on_checked] has seen a theory, what
    [release] (default {!Keep}) names of it goes, except that a theory
    running embedded OCaml keeps everything for the extension hosts of its
    importers. A later load over the returned loader reuses an entry
    released to its {!Results} without checking it again, unless it requests
    that theory; [on_checked] does not see it again. [on_profile] observes
    the closure's timings and work, as for {!shared_check}, and must be
    thread-safe. [fork_proofs] (default [false]) lets each theory checked from
    source fork its proofs onto the places of the load its theories leave
    idle, as {!Theory_document.check} does with [places], never using more
    domains than [jobs] in all. *)

val check_publication : ?jobs:int -> ?control:Search_control.t -> ?on_steps:(int -> unit) ->
  ?backend:Theory_document.backend -> ?on_activity:(activity -> unit) ->
  ?on_imports:(Theory_name.t -> Theory_name.t list -> unit) ->
  on_checked:(Theory_name.t -> Theory_document.checked -> unit) -> ?verifier:verifier ->
  ?recorded:(Theory_name.t -> float option) -> ?admit:(importer:Theory_name.t -> Theory_name.t -> (unit, string) result) ->
  Theory.t -> read:(Theory_name.t -> (Source.t, string) result) -> Theory_name.t ->
  ((Theory_name.t * status) list, Diagnostic.t) result
(** A fresh check for publication, with the callbacks and canonical verdicts
    of {!check}, admitting imports as {!create} does. Without extension hosts, a checked entry is kept only until
    its last direct importer acquires it. Hosted closures retain their
    ordinary document lifetime until the check returns. [on_imports] reports
    a passing theory's direct imports on the coordinator before publishing it. *)

type authority
(** Identity-preserving warm cache shared by a workspace's editor and research
    service. Private source proposals are retained separately for incremental
    rechecking and never published as workspace theories. Every load over the
    authority takes an immutable snapshot of it, checks its closure
    privately, and publishes each theory it checks as that theory completes;
    the authority is locked only to take a snapshot and to publish, never
    while a theory is checked, so loads overlap. Overlapping loads check each
    theory they share once: a theory another load is checking at the same
    source and dependencies is awaited, and one another load has finished,
    or published since the snapshot, is taken as it is. A load waiting for
    the lock does so without spinning, and observes its control's
    cancellation when woken by {!wake}. Exact failed
    observations are retained separately, never as importable entries. A failure whose
    diagnostic is {!Diagnostic.t.exhausted}, or whose category is internal,
    is never retained: neither is a verdict on the source, so it retries.
    A retained failure reached over a theory since superseded, and a
    proposal over a superseded identity, are dropped; so is every warm entry
    checked over a superseded identity, directly or through other warm
    entries, since no load takes it again. Only the theories most recently
    asked about their commands, at most 16, keep their commands' results;
    every other entry keeps what importers and later loads read of it, and a
    load asking about its commands checks it again, keeping the theory and
    identity its importers hold while the interface they observe is unchanged. Overlapping checks of
    one theory at different sources or dependencies are each awaited by the
    loads sharing them; an import read at another revision of the same text
    is shared, a root only at its own revision. A shared check belongs to
    every load awaiting its verdict, not to the one running it: a load's
    cancellation, deadline or exhaustion withdraws only that load, and the
    check, which the leader's domain keeps running, stops when the last load
    that wants it has left. A load that reaches a check every load has left
    starts a check of its own, and one whose leader stopped without a
    verdict checks the theory again; neither takes the cancellation as its
    own. A load whose control was cancelled while it led a check others
    await ends with its cancellation once the check has ended. *)

val authority : ?verifier:verifier -> ?recorded:(Theory_name.t -> float option) ->
  ?admit:(importer:Theory_name.t -> Theory_name.t -> (unit, string) result) -> ?source_exists:(Theory_name.t -> bool) ->
  ?retention:int -> ?retained_bytes:int -> Theory.t -> authority
(** [source_exists] is a server-owned diagnostic resolver. It must not
    capture an invocation, sources, proposals, overlays or request controls.
    Its default reports unavailable. A load's diagnostics know whether each
    theory the load read was there, and ask [source_exists] about any other:
    the resolver never reads through a load's reader, so a diagnostic adds
    nothing to what the load depends on. These scalar observations survive
    for deferred proof diagnostics, while the reader is released.
    [retention], default 65,536, a safety cap, bounds the canonical entries the authority
    owns strongly. Owning an entry owns the entries of the imports it holds
    too, so that the entries owned are those kept reachable. Beyond the
    bound it evicts the least recently used entry that no owned entry
    imports, since an import an owned entry holds frees nothing when it
    goes; only where every other entry is imported, as by a chain of
    imports longer than the bound, the least recently used. [retained_bytes]
    bounds what they hold in memory, as estimated from the size of each
    theory's source and whether it keeps its commands' results; by default
    40% of physical memory, when the host reports it, else nothing.
    The entry most recently used is kept whatever its size. *)

type trimmed = { hot : int; proposals : int; failures : int }

val trim_caches : authority -> trimmed option
(** Try once to drop every server-owned hot metadata, proposal and
    failed-prefix root, as an explicit collection asks. [None] means the
    authority is busy; this never waits or runs listeners/deferred
    publications. Work is bounded by the cache maps, with no source checks or
    process-wide authority registry. Canonical weak nominal identities and
    objects owned by active contexts/loads survive. A later GC can reclaim
    entries no longer owned elsewhere. Revision advances if roots were
    removed, without changing any checked theorem. *)

val relieve_pressure : ?keep_proposals:bool -> ?all:bool -> authority -> trimmed option
(** As {!trim_caches}, under confirmed memory pressure, but incrementally:
    drop up to a quarter of the hot entries, each the least recently used
    that no hot entry imports and that is not a root of the latest loads
    (so never one such a root imports), and the oldest quarter of the proposals and
    failed prefixes, reporting how many of each went. [keep_proposals]
    leaves checked proposals available for promotion during an application.
    With [all], every hot entry goes, those of the latest roots included, as
    the authority's registered relief asks while a full collection confirms
    live data near exhausting the host ({!Runtime_memory.live_confirmed_dangerous}). *)

val on_publish : authority -> (unit -> unit) -> unit
(** [on_publish authority listener] calls [listener] after each outcome, checked
    or failed, that a load publishes into the authority, on the publishing
    domain while it holds the authority. [listener] must be brief and must not
    use the authority; it may, for instance, wake another domain to read
    {!observations}. A defect it raises is recorded in {!usage.faults}, and
    the other listeners still run. *)

val revision : authority -> int
(** How many times loads have changed the outcomes the authority retains, by
    publishing a new outcome or dropping server-owned roots in
    {!trim_caches}; a theory published as it already was changes nothing.
    What {!observations} reads once this is [n] includes the first
    [n] changes, so observations need be read again only once it has
    grown. *)

val wake : authority -> unit
(** Wake every load waiting for the authority, so that each polls its
    control's cancellation now. Whoever cancels a load that may be waiting,
    rather than running, must call this; a waiting load otherwise polls only
    when the running load finishes. *)

val workspace : authority -> read:(Theory_name.t -> (Source.t, string) result) -> Theory.workspace
(** What the theories the authority has checked declare, as {!Theory.import}'s
    [workspace] wants it: the constants, each with its theory and type
    ({!Theory.constant_interface}), and the types. Constants and types a
    package generated only to build a declaration are not among them. A
    theory that imports the one asking, directly or not, is left out, since it
    cannot be imported by it, and so is one that [read] no longer finds. This
    explicit resolver retains [read]; supply a server-owned reader, never a
    captured invocation. Shared loads instead install a scoped reader that is
    cleared on exit, retaining only scalar availability for deferred diagnostics
    and using {!authority}'s [source_exists] for new names. It knows the theories
    published so far, so a theory the workspace has never loaded is not named.
    This affects diagnostics only and grants no import or theorem authority.
    The workspace holds the authority weakly, so that the theories that keep
    it do not keep the authority's cache alive; once the authority is
    collected, it names nothing. *)

val shared_load : ?jobs:int -> ?publish:bool -> ?max_theories:int -> ?max_depth:int -> ?control:Search_control.t -> ?on_steps:(int -> unit) ->
  ?backend:Theory_document.backend -> ?on_failure:(Theory_document.prefix -> unit) ->
  ?on_progress:(Theory_document.progress -> unit) -> ?on_activity:(activity -> unit) -> ?requester:string ->
  ?concurrent_reads:bool -> ?fork_proofs:bool -> authority -> read:(Theory_name.t -> (Source.t, string) result) -> Theory_name.t ->
  (t * entry, Diagnostic.t) result
(** Load with retained warm closures and ordinary source/dependency
    validation, against an immutable snapshot of the authority. Evicted
    entries stay weak in the snapshot until a load reaches them. Each theory
    of the closure is published as it completes, after its imports, under a
    brief lock, and only while it is still current: the theory's published
    entry and failure are those of the snapshot, so a competing newer
    publication wins, and its dependencies are the exact canonical objects,
    so a theory checked over a superseded import is not published. A
    publication the lock cannot take at once is made as soon as its holder
    releases it, so that it never waits. Another load waiting for the lock or
    for a theory this load checks is told of [requester] (default
    ["another request"]). [publish:false] checks a private source proposal
    without publishing anything. The load has the demand of its caller
    ({!Theory_scheduler.within}). Discovery, [concurrent_reads] and
    [fork_proofs] are as for {!load}: a theory published from a check that
    forked proofs is the one an ordered check publishes, so a research
    session reading it reads a final result. *)

val shared_check : ?jobs:int -> ?max_theories:int -> ?max_depth:int -> ?control:Search_control.t -> ?on_steps:(int -> unit) ->
  ?backend:Theory_document.backend -> ?on_activity:(activity -> unit) ->
  ?on_profile:profile_observer -> ?requester:string -> ?concurrent_reads:bool -> ?root_results:bool ->
  proposals:Theory_name.t list -> authority -> read:(Theory_name.t -> (Source.t, string) result) -> Theory_name.t list ->
  ((Theory_name.t * (entry, Diagnostic.t * Theory_document.prefix option) result) list, Diagnostic.t) result
(** Check several roots in one load over the warm cache, each theory of the
    union of their closures at most once. With [root_results] false (default
    true), a root answers no query about its commands: it is taken from, and
    leaves, an entry without command results ([Without_results]), as an import
    does, and only [proposals] keep theirs. [on_profile] may observe an
    ordinary closure when [proposals] is empty and must be thread-safe.
    [read] supplies the private source
    of each of [proposals]; those theories and every theory importing one are
    never published. The check has the demand of its caller
    ({!Theory_scheduler.within}). Edited targets cannot reuse compiled proof bodies,
    compiled failure prefixes or in-flight checks lacking authored-source
    validation. Their imports may retain existing logical/nominal identities.
    The whole check runs against one immutable snapshot of
    the warm authority, so independent proposal checks can overlap without
    manufacturing competing published identities. A theory another load over
    the authority is already checking at the same source and dependencies is
    awaited, observing this check's cancellation, and its entry shared, so
    overlapping checks do not each check their common ancestry; a theory whose
    awaited check ends without an entry is checked here. A theory another
    load has finished but not yet published, or has published since this
    check's snapshot, at the same source and dependencies, is taken as it
    is, so that overlapping checks agree on every theory they share and
    each one's checked ancestry can be retained. Completed unchanged imports
    are retained immediately under short locks, even if the request is later
    cancelled. An entry is retained only while its dependency identities and
    its previous canonical entry still match; a competing publication of the
    same name wins, while unrelated preparations do not discard warm imports.
    Every check keeps only importer form for a reusable theory checked only as
    an import: no command results. A canonical copy of the same document
    with its results already available keeps them. Requested roots, edited
    theories and the private imports between edited theories keep their
    results, so that promotion can also record their presentation images.
    Proposed replay entries and the private ancestors they need for
    promotion remain private. Edited imports-only roots join
    their complete exact imports against completed proposals and current warm
    entries; cold or stale imports fall back to closure checking. Fresh host
    initialisation, effective prelude imports, reserved names and discovery
    limits are preserved. A failed theory
    blocks only its dependants: each root
    reports its entry, its own failure with any read-only prefix, or else the
    first canonical failure among its imports. Discovery failures, such as a
    cycle or a missing source, reject the whole check. Discovery, and
    [concurrent_reads], are as for {!load}. *)

type join =
  | Joined of { unloaded : Theory_name.t list }
      (** The theory joined its imports without conflict, leaving out these,
          whose checked entries were not at hand. *)
  | Join_failed of Diagnostic.t
      (** Joining failed, as a conflict between the theories it imports. *)
  | Join_blocked of Theory_name.t  (** This theory, imported directly or not, failed. *)
(** How joining an imports-only theory ({!Theory_syntax.imports_only}) went. *)

val shared_check_joining : ?jobs:int -> ?max_theories:int -> ?max_depth:int -> ?control:Search_control.t -> ?on_steps:(int -> unit) ->
  ?backend:Theory_document.backend -> ?on_activity:(activity -> unit) -> ?requester:string -> ?concurrent_reads:bool ->
  proposals:Theory_name.t list -> joins:Theory_name.t list -> authority -> read:(Theory_name.t -> (Source.t, string) result) -> Theory_name.t list ->
  ((Theory_name.t * (entry, Diagnostic.t * Theory_document.prefix option) result) list * (Theory_name.t * (join * entry option)) list,
   Diagnostic.t) result
(** {!shared_check}, then a join of each of [joins], theories that only
    import, against the same immutable authority snapshot. Checking such a theory can
    fail only where {!Theory.import} joins what it imports: its imports and
    headings cannot fail, and its documentation only warns. So it is not
    checked by loading what it imports; its imports are joined, by
    {!Theory.import}, from the checked closure of the roots, from other
    [joins], and from warm entries whose source and dependencies are still
    current. The closure is authoritative for every theory it checked: a warm
    entry over another check of one of them, as one published by a competing
    load while this check ran, is not current. An import found in none of
    these is left out and reported, so the join is partial: any conflict it
    reports is one of the full join, but a conflict with a theory left out
    goes unseen. A theory that joined has its private entry, the joined
    theory with its documentation resolved in the scope of the imports at
    hand, so a reference to a declaration of an import left out is
    unresolved there. Nothing joined here is published. [joins] must be
    imports-only theories that are not roots; one may be among [proposals],
    so that a root importing it checks its proposed text privately, and its
    join reads that text through [read]. A join refuses an import that the
    authority's admission rule refuses ({!authority}'s [admit]), at the
    import with [import.boundary], as discovery does.

    Edited imports-only roots are instead complete joins: every import must
    have a current checked entry, or the root follows ordinary checking.
    Nested edited roots join in dependency order after their combined source
    graph has been checked for cycles and the default depth bound. Explicit
    discovery limits retain the ordinary discovery path. *)

type usage = {
  hot : int;  (** Canonical entries the authority owns strongly, within its retention. *)
  hot_bytes : int;  (** What they hold in memory, as the authority estimates it. *)
  canonical : int;  (** Canonical entries still alive, whether owned by the authority or elsewhere. *)
  with_results : int;
  (** Those of [canonical] that keep their commands' results, which only a
      load requesting the theory needs: most of what a checked entry holds
      beyond its theory. *)
  proposals : int;  (** Retained speculative proposals, at most 64. *)
  failures : int;  (** Retained failed prefixes, at most 64. *)
  faults : string list;
  (** The latest defects, newest first and at most 16, that a deferred
      publication or a {!on_publish} listener raised. Each is isolated: it
      stops neither the other publications nor listeners, and does not
      reach the load that happened to run it. *)
}

val cache_usage : authority -> usage
(** What the authority retains. Live nominal theories preserve their exact
    command theories through ephemerons beyond the hot entries. While an editor,
    load or hot cache owns full observations, these remain preferred; otherwise
    ordinary native lemmas retain replay recipes over their original lexical
    inputs instead of observed proof states. *)

val promote_proposals : ?control:Search_control.t -> authority -> read:(Theory_name.t -> (Source.t, string) result) -> int
(** Once an edit is applied, publish as canonical the retained proposals
    and their checked private prerequisites whose sources match [read] and
    whose dependencies are the canonical objects. Other loads reuse the
    check. Returns how many entries were published, in dependency order.
    A proposal already provided by a current canonical entry is dropped
    instead. Each promoted entry with command results and no host then
    completes a session of the authority's verifier with the theory it
    checked, in promotion order, so that an image store records it as a load
    of its text would have, and an engine that has since trimmed or lost
    its warm theories installs it rather than checking it again; [control]
    bounds the wait for the image writer. *)

type active_check = {
  theory_name : string;
  requester : string;
  followers : int;
  awaited : bool;
  commands : int;
  next : Source.range option;
}
(** A shared check, with its last completed command count and the current
    command's range when available. *)

type traffic = {
  holder : string option;
      (** Who holds the authority now, briefly, to take a snapshot or to
          publish, as ["the editor's snapshot for load of Top"]. *)
  loads : (string * bool) list;
      (** The loads running over the authority, as ["the editor's load of
          Top"], each with whether an operation awaits it
          ({!Theory_scheduler.demand}). *)
  checks : active_check list;
      (** The checks under way that other loads may await. *)
}

val traffic : authority -> traffic
(** What the authority is doing now, read without waiting for any load. *)

type observation = {
  name : Theory_name.t;
  source : Source.t;  (** The text the outcome belongs to. *)
  outcome : Theory.t option;  (** The checked theory; [None] when the theory itself failed. *)
  imports : (Theory_name.t * Theory.t) list;  (** The imported theories the outcome was reached against. *)
  changed : Theory_name.t list;
      (** The imports whose latest outcome is not one this outcome still
          holds over: neither the theory it was reached against nor, for a
          checked outcome, a recheck of the same source text, declarations
          and, recursively, unchanged imports, which a load would accept
          without checking this theory again. An import that has failed or
          gone since has changed. *)
}

val observations : authority -> observation list
(** The latest outcome retained for each theory, without waiting for a
    running load: a checked warm entry, or a failure of the theory's own
    commands. A theory blocked by a failed import has no observation. An
    outcome is current only while its source is the theory's text, none of
    its imports has [changed], and each import's outcome is current. *)
