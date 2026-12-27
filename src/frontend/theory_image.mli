(** Trusted theory images: the persistent store of checked theorems that
    long-lived engines use by default ([--artefacts cache]).

    A theory image holds, for every proof obligation of one checked theory,
    the kernel theorem its proof produced, recorded by {!Kernel.Image}, and
    normally a record of the whole checked theory. When a theory whose image
    key matches is imported again, it is installed from that record if the
    record was written by this build of the front end, elaborating none of its
    commands. Otherwise {!Theory_document.check} runs every command from
    source except the authored proofs: each obligation's freshly elaborated
    goal is certified by its stored theorem, which {!Kernel.Image.theorem}
    admits without a derivation. Neither way executes a tactic. The checked
    document of a theory loaded either way has [source_checked = false], and so
    does each command whose proof came from the image.

    {b What this trusts.} An admitted theorem rests on the check that wrote
    the image, and on the integrity of the owned store. The kernel rebuilds
    every term against the current signature and refuses a theorem when any
    declaration it depends on no longer has the fingerprint it had when
    written, so a theorem never outlives the meaning of its constants. A
    theory checked with an image's proofs refuses a theorem that does not
    certify the current obligation, so that image can only discharge
    statements the current source makes. A theory installed whole certifies
    nothing afresh: that the record is what the source means rests on the key,
    which binds the theory's exact source and what its importers can observe
    of each import, and on the record's front-end identity.

    {b Keys.} The key of a theory binds: the image file format and
    {!Kernel.Image.format}; {!Trusted_identity.digest}, the identity of the
    kernel sources; the built-in base's name; the theory's name and the
    BLAKE2b-256 digest of its exact source; and the keys of its effective
    imports. An import's key binds its name, its interface digest
    ({!Theory_interface.digest}), which covers everything an importer can
    observe of it, and the keys of its own imports; an import with no
    digest, or one the load has not taken, is bound by its exact source
    instead. A change to an import's statements, registrations or
    declarations thus invalidates every importer, while an edit inside a
    proof, or one moving its commands, leaves their images usable: their
    ranges in the import are recorded by command ({!Command_anchors}). The elaborator, packages and automation are deliberately
    not in the key, so rebuilding them does not discard the stored theorems.
    They are bound instead to the whole record, which names
    {!Frontend_identity.digest}. A record from another front end is not
    installed: the source is elaborated afresh, each stored theorem must
    certify its goal and keep the kernel's declaration fingerprints. A proof
    runs from source if its theorem fails these checks. A proof that does
    not run still reports the occurrences it reported when it did, which
    each obligation records beside its theorem, so that the links and
    "Used by" lists a page draws from proof bodies do not depend on how
    the theory was loaded; what only a hint reads, the notation a proof
    wrote out in full or its redundant parentheses, is not recorded. The whole record for
    the current front end is saved in a separate slot, leaving the portable
    record available to later readers.

    {b Store.} Images live only in an owned directory that no other user can
    write, as files of mode [0600] installed by atomic rename. Portable
    records are named by their key and additional whole records by their
    key and front-end identity. A file is read only if it is a regular, singly linked file owned
    by this user within the size bound. Each image names its own key and
    theory and ends with a BLAKE2b-256 digest of its contents keyed by a
    per-user secret ({!user_secret}); a missing, corrupt, truncated or
    mismatched image, or one sealed without that secret, as one that arrived
    in a project tree or a copied cache is, is refused and the theory is
    checked from source, then written again. The seal does not defend against
    code running as this user, which can read the secret.

    {b Signed images.} An image may instead be vouched for by a builder this
    machine trusts explicitly ({!Builder_signature}): a store opened with
    shared stores ({!create}'s [shared]) looks there for an image it lacks.
    A builder publishes its own images into a shared store with {!publish},
    with an index, signed once, of each image's file name, payload digest and
    theory, under the identity of the kernel that checked them. A reader
    verifies each index once a process and admits an image only when its
    payload's digest is one a verified index of this kernel gives it, and its
    payload names the key and theory loaded; no process is spawned an image.
    The admitted image is copied into this store, sealed with this user's
    secret and naming its builder, key and key fingerprint, and that copy is
    read afterwards like any other, provided the builder's key is still
    trusted and not revoked: removing a key from the trust list withdraws
    every image it vouched for. An image is installed or offers its theorems
    only at the key that binds the kernel identity, the exact sources and the
    imports, as an image this user built does, so a signed image built by
    another kernel, or for other sources or imports, is never read. Each
    theory whose theorems a signed image provided is counted for its builder
    ({!trusted}), and an image written again with some of those theorems
    keeps the builder's name, so that no signed theorem is republished as
    this user's own. A store with no trust, the default, admits no signed
    image, its own copies included.

    {b Packs.} The images of a library may also be held in a pack
    ({!Pack}): an index and a few segment files in the store's [packs]
    directory, built explicitly ({!pack}), which a load reads without
    opening a file for each member. A pack adds nothing to what is trusted:
    each member is the payload of a loose image, under that image's file
    name, read only at its exact key and admitted as that image would be,
    the digest in an index sealed with this user's secret standing for the
    image's own seal. The store reads, of the packs this front end, image
    format and kernel recorded, the latest of each library, looking there
    before it looks for a loose image; a pack or member that is refused
    leaves the loose image, or the source, to be read instead.

    A builder may publish the pack of a library into a shared store with
    {!publish_pack}, its index signed once over the pack's root
    ({!Pack.message}). A store with shared stores copies the latest
    published pack of each library that it holds no pack of the same
    identity of, after verifying its signature, once a process: the
    segments, each checked against its digest, and a local index sealed with
    this user's secret, naming the builder as every member's origin. The
    copy is read like a pack built here, of whichever front end the builder
    ran, each member looked up by its own file name; a member is admitted
    only while its builder is still trusted and not revoked, and so a store
    with no trust reads none.

    Theories with embedded OCaml or proof-method declarations, private
    proposals, edited targets and their importers, and traced checks have no
    session and are checked from source, as the loader decides. A proposal
    whose edit is applied has its image written when the loader promotes it
    ({!Theory_loader.promote_proposals}). *)

type limits = {
  max_bytes : int;  (** The largest image read or written. *)
  max_files : int;
  (** Images kept. Beyond this, or [max_total_bytes], housekeeping evicts
      to a tenth below it: first files this build cannot read, then images
      of a theory that a later-used image of the same theory has superseded
      in the same slot (portable, or one front end's whole record), then
      the rest, each the least recently used first. Reading an image that
      is used records its use, at most once a minute. An additional whole
      record is evicted before its portable counterpart. Packs count too,
      each index and segment a file, but only loose images are evicted;
      housekeeping keeps the latest pack of each library and the one before
      it for an hour after the latest was written, and removes the others
      and the segments no kept pack names. Beyond packs, only images count:
      beside each image the store also keeps its timings
      ({!proof_usages}), one file of at most a mebibyte, evicted with it. *)
  max_total_bytes : int;
  (** Bytes of images kept, with the same eviction order; the timings
      beside them are not counted. *)
  max_queued_bytes : int;
  (** Encoded images retained by the background writer. Encoding waits once
      this many bytes are retained. Because an image's size is known only
      after encoding, the images being encoded may take the queue beyond this
      allowance, by at most [max_encoders] images, each bounded separately by
      [max_bytes]. *)
  max_encoders : int;
  (** Images encoded at once, or one while memory is pressured
      ({!Runtime_memory.pressured}), and the encoder domains the store may
      spawn. Twice as many checked theories may await or undergo encoding
      on those domains, each retained until its image is encoded. An image
      is the same bytes however many are encoded beside it, and wherever. *)
  max_encode_seconds : float;
  (** How long an encoder domain may take over one image. An image encoded
      beside its check stops with the check; one deferred to an encoder
      domain outlives it, and is stopped instead once it has taken this
      long, and the theory then only lacks its image. *)
}

val default_limits : limits
(** 1 GiB an image, 262144 images, 32 GiB in the store, 256 MiB queued,
    four encoders and ten minutes an image. *)

type usage = {
  theories : int;  (** Sessions the loader opened. *)
  declined : int;  (** Theories without a portable key, such as those importing an extension-backed theory. *)
  hits : int;  (** Theories whose image at the exact key was read. *)
  misses : int;  (** Theories with no image at their exact key. *)
  unusable : int;  (** Images at the exact key that were refused: unreadable, unsafe, corrupt or mismatched. *)
  installed : int;  (** Theories installed whole from their images, elaborating no command. *)
  install_failures : int;  (** Whole images whose installation failed, so that the theory was checked. *)
  fallbacks : (string * int) list;
  (** Why theories had no whole image, each reason with the number of theories it kept checking. *)
  from_image : int;  (** Checked theories every obligation of which an image discharged. *)
  partial : int;  (** Checked theories whose image discharged only some obligations. *)
  from_source : int;  (** Checked theories with no image, whose proofs all ran. *)
  accepted : int;  (** Obligations discharged by stored theorems. *)
  refused : int;  (** Stored theorems the kernel or the goal's certification refused. *)
  missing : int;  (** Obligations an image read had no theorem for. *)
  writes : int;  (** Images written. *)
  write_failures : int;  (** Images that could not be encoded or written. *)
  bytes_read : int;
  bytes_written : int;
  install_seconds : float;  (** Time spent installing theories whole. *)
  image_seconds : float;  (** Checking time of theories whose proofs came wholly from images. *)
  source_seconds : float;  (** Checking time of the other theories with a session. *)
  encoding : int;  (** Checked theories whose images await or undergo encoding on an encoder domain. *)
  queued : int;  (** Images awaiting the background writer. *)
  queued_bytes : int;
  (** Encoded image bytes retained by queued and currently writing jobs. *)
  peak_queued_bytes : int;
  (** Greatest [queued_bytes] since this store opened. *)
  copied : int;  (** Signed images copied from shared stores into this one after their index's signature was verified. *)
  packed : int;  (** Images read from packs, each counted among the [hits] too. *)
  pointed : int;
  (** Theories with no image at their key, each counted among the [misses], whose
      obligations were offered from the latest image of the same source written
      over other imports, found by its proof pointer ({!verifier}). *)
}

type t

val user_secret : unit -> string
(** The secret that seals this user's images, kept with mode [0600] in
    [graded/theory-image-secret] under [XDG_STATE_HOME], or else
    [~/.local/state], outside any project, and created on first use. Fails if
    neither variable names an absolute path or the file is not private. *)

val create : secret:string -> ?limits:limits -> ?read:bool -> ?housekeeping:bool -> ?trust:Builder_signature.trust ->
  ?shared:string list -> ?compare:bool -> directory:string -> unit -> t
(** Open, creating it with mode [0700] if absent, the image store at
    [directory], whose images are sealed with [secret]. With [read] false (default true), as for [--artefacts
    verify], no image is read: every proof is checked from source and every
    theory checked has its image written. The store keeps itself within its
    [limits] as it opens and after every 1024 writes, removing images in the
    order of {!limits.max_files}, each with its timings ({!proof_usages}),
    the temporaries of writes interrupted over an hour ago, and timings
    written over an hour ago whose image is gone. With [housekeeping] false (default true), it removes neither,
    as for a test process sharing an engine's store: it only adds images,
    each by atomic rename, and a writer removes only its own temporary when a
    write fails. Raises [Invalid_argument] for
    invalid limits, a secret of the wrong length, or a directory that is not a
    real directory owned by this user and closed to others' writes. A whole
    record of a theory, installed without elaborating it, is installed only
    by the front end that wrote it, under the same
    {!Parse_allowance.variable} setting.

    A store admits the signed images of the builders [trust] lists (default
    {!Builder_signature.none}), copying those it lacks from the [shared]
    stores (default none), each a directory holding a [graded-shared-images]
    marker; one without it raises {!Refusal.Refused}. With [compare] (default
    false), which requires [read] false, as for [--verify-images], each
    theory checked from source has the image it earned compared with the
    signed image the store would otherwise have admitted at its key
    ({!comparisons}). *)

val exportable : Theory_document.checked -> (unit, string) result
(** Whether the theory's image, read without its imports over
    {!Theory.export_view} of the join it was checked from, declares what the
    theory declares itself, alike and in the same order
    ({!Theory.exported_alike}), or else what differs. A pack records this
    of each member a measuring session installed ({!verifier}'s
    [exactness]), so that an importer can read the theory's own
    declarations without installing its imports where they are alike. *)

val export_validations : unit -> int * int
(** With [GRADED_VALIDATE_EXPORT] set in the environment, every theory
    installed whole, and every theory checked from source whose imports
    were, is also joined as an importer that installs none of its imports
    would join it ({!Theory.export_join}, then {!Theory.import}), from its
    imports' own declarations read from their images where they read
    alike; the load fails where those joins, or the theory's own
    declarations read over the first, differ from its real join's
    ({!Theory.view_alike}, {!Theory.join_alike}, {!Theory.exported_alike}).
    Every theory is then installed over its real join, which they are
    compared with, never over {!Theory.export_join}. This counts the joins
    so validated, and those not made because some import was checked from
    source without its imports' handles. *)

val vouches : t -> Theory_name.t -> Source.t -> bool
(** Whether a pack this store reads, which this front end recorded, has a
    member of the named theory checked from exactly this source, holding the
    interface digest that check took, which the store has not refused and
    whose builder, if one signed it, is still trusted: the check that wrote
    its image read the source whole without failure, so a load may read
    only its header ({!Theory_loader.create}'s [vouched]). Nothing is
    admitted on this answer; a member is still read only at its exact key.
    The session of a theory installed from such a member gives the
    interface digest ({!Theory_loader.verification_session}). *)

val default_cache : string -> string
(** The private artefact store for a root, whose [images] directory holds
    theory images: [_build/cache/graded/proofs] of the nearest directory
    containing the root, itself included, with a [dune-project], where
    [make html] and the editor's default setting also keep it. Elsewhere,
    [graded/proofs] in an absolute [XDG_CACHE_HOME], else in [~/.cache]. *)

val unmeasured : t -> member:(string -> bool) -> string list
(** The theories [member] admits that a session of this store opened and
    no measuring session installed from an image ({!verifier}'s
    [exactness]), sorted: a pack written now records none of them as read
    over its export view. *)

val verifier : ?whole:(Theory_name.t -> bool) -> ?results:bool -> ?exactness:bool -> t -> Theory_loader.verifier
(** For a theory the loader may load from an image: a session offering the
    image at the theory's exact key, if one is readable, and recording every
    proved obligation. An import whose image records it whole is installed
    from it, elaborating none of its commands, unless another front end wrote
    that record or [whole] refuses its name, as for a theory whose commands a
    consumer elaborates again; it is then checked with the image's proofs.
    A theory with no image at its key, as when one of its imports changed its
    interface, is offered instead the obligations of the latest image written
    for the same source over other imports, which its proof pointer names, as
    a sealed file beside the images; each stored theorem is still decoded
    against the current signature and certified against the obligation
    elaborated afresh, and that image's whole record is never installed.
    Every image written writes its theory's pointer after it, and
    housekeeping removes pointers over an hour old that name no image left.
    With [results], an installed theory has each command's result as its
    image recorded what a page shows of it
    ({!Theory_document.read_presentation}); such a session offers no
    interface digest, so that the loader installs it over the whole
    document.

    A theory installed from a pack member that the pack records as reading
    alike over its export view ({!exportable}) may be installed over that
    view, without its imports' facts. With [exactness], no theory is, and
    each theory installed from an image is read again over its export view
    and the store remembers whether it reads alike, which a pack written
    afterwards records of its member ({!pack}), as it does the interface
    digest of every theory such a session checks or installs: [graded_cli pack] measures
    so once the check that made the images current has finished, so that a
    check writing images pays nothing for it. A store that reads no image,
    as [graded_cli share --pack] verifies, measures instead each image as
    its encoder writes it, reading it again there.

    Once the whole theory has checked, a theory whose image was missing,
    refused or incomplete has its image encoded and written in the
    background, and the theory is accepted at once, however long its image
    takes to encode: the session hands an encoder domain the checked theory
    and its proved obligations, and the encoder queues the image for a
    writer domain. Nothing the check meets afterwards, its cancellation
    included, stops that encoding; exhausting the memory budget does, since
    the image is built whole in memory, and the theory then has no image
    written. When as many theories await or undergo encoding as
    {!limits.max_encoders} allows, or no encoder domain can be spawned, a
    theory's image is encoded on its check instead, which then waits for
    capacity observing its cancellation and memory control, and is stopped
    by either. Encoding and the retained write queue are byte-bounded by
    {!limits.max_queued_bytes} either way. The key binds the exact source
    checked, so an image of an unsaved buffer can only serve a load of that
    same text, and a load that is later cancelled keeps the images of what
    it checked. *)

val drain : t -> unit
(** Wait until every image submitted is encoded and written, for a command
    about to exit. *)

val close : t -> unit
(** Encode and write what is submitted, stop the encoder and writer domains
    and join them. A theory completing afterwards has no image written.
    Idempotent. *)

val recorded_seconds : t -> Theory_name.t -> float option
(** How many seconds the latest check of a theory took, through this store,
    in this process or an earlier one: installed whole, with its proofs from
    an image, or from source, whichever it was, as its next check will
    likely be. The store keeps the record in [check-seconds.tsv] beside the
    images, writing it at most once a minute while theories are checked, and
    when the store is drained or closed. Since other processes may share the
    directory, each write first reads the file again, keeping this store's
    entry for each theory it recorded since it was opened and the file's for
    every other. It is only a hint, for
    {!Theory_loader.create}'s [recorded]: a record that cannot be read or
    written leaves loads to weigh theories by their sources. *)

val recorded_bytes : t -> base:Theory_name.t -> Theory_name.t -> Source.t -> int option
(** The size in bytes of the latest image this store wrote for a theory's
    exact source over the built-in base [base], whatever its imports were,
    found through its proof pointer; [None] when there is none or it is
    gone. It is only a hint, for estimating the memory a check of the theory
    takes, and reads only the pointer and the image's metadata. *)

type proof_usage = {
  theory : string;
  methods : string list;
  (** The methods its proofs called and the engines they entered, sorted,
      as {!Mechanism_usage.recording} names them: every call, failed
      alternatives and macro bodies included. *)
  proof_seconds : float;  (** The seconds its proofs took, summed over its obligations. *)
  check_seconds : float option;  (** Its latest check's duration, as {!recorded_seconds} gives it. *)
}
(** What the proofs of a theory used, as its image records it. *)

val proof_usages : ?limits:limits -> directory:string -> unit -> proof_usage list
(** For each theory with an image of this build's format in the store at
    [directory], what its proofs used, as its most recently used image
    records it: longest proofs first, then by name. Each image records,
    beside its name, the methods its proofs called and the engines they
    entered, and each obligation its own; the seconds they took, summed and
    for each obligation, are kept in a file beside the image, named after
    it with the suffix [.grt], since
    they differ from one check to the next and an image is the same bytes
    for the same sources. An obligation whose proof an image discharged
    keeps what the image and its timings recorded, so that what a theory's
    proofs used survives every way of loading it. The record is read from
    the head of each image, without checking its seal, and from its
    timings, loose or a member of a pack (whose index's time counts as the
    member's use), and opens no store: it only selects theories to check,
    as a canary run does, and admits nothing. An unreadable image is skipped,
    and missing or unreadable timings count as no time. A directory that
    cannot be read has none. *)

val reads : t -> bool
(** Whether the store offers images to loads, as {!create}'s [read]. *)

val usage : t -> usage

val refusals : t -> (string * string) list
(** The latest refusals, newest first, at most 16: each theory and why its
    image or one of its stored theorems was refused. *)

type builder_use = {
  builder : string;  (** The trust list's name for the builder. *)
  public_key : string;  (** The builder's key, as the trust list writes it. *)
  fingerprint : string;  (** How [ssh-keygen] identified the key when the image was admitted. *)
  theories : int;  (** Theories installed, or checked with theorems, from images this key signed. *)
}

val trusted : t -> builder_use list
(** Each builder whose signed images provided theorems in this process. *)

type difference = {
  differing : string;  (** The theory. *)
  signer : string;  (** The builder that signed the image compared. *)
  signer_fingerprint : string;
  reason : string;  (** What differs: the theorems, or what the record says of the theory. *)
}

val comparisons : t -> int * difference list
(** For a store opened with [compare]: how many signed images were compared
    with the images fresh checks of the same theories wrote, and each that
    differed, a defect of the builder or of the prover. The theorems and
    their places are compared byte for byte, and what the records say of the
    theory too when the same front end wrote both. *)

val shared_stores : t -> string list
(** The shared stores a store copies signed images from, as absolute paths. *)

val shared_store : string -> unit
(** Raise {!Refusal.Refused} unless the directory is a shared image store of
    this format, as {!create} requires of each of its [shared] stores. *)

val compares : t -> bool
(** Whether the store compares signed images with fresh checks, as {!create}'s [compare]. *)

type publication = {
  published : int;  (** Images written into the shared store. *)
  unchanged : int;  (** Images already there with the same payload. *)
  foreign : int;  (** Images another builder signed, which are not published again. *)
  index : string option;  (** The signed index written, if any image was listed. *)
}

val publish : t -> signing_key:string -> destination:string -> publication
(** Once every image submitted is written ({!drain}), publish into the
    shared store [destination], creating it if absent, the images this user
    built of every theory a session of this store loaded, in each slot, and
    an index of them signed with the private key [signing_key]
    ({!Builder_signature.sign}). Images and the index are written readable
    by everyone, each by atomic rename, the index last. Raises
    {!Refusal.Refused} if [destination] is a shared store of another format
    or signing fails. *)

type packing = {
  pack_file : string option;  (** The index written, if the pack was. *)
  pack_identity : string option;  (** Its identity ({!Pack.identity}). *)
  pack_members : int;  (** Its members: an image of each theory, and another of a theory with a whole record of this front end in its own slot. *)
  packed_theories : string list;  (** The theories with images, sorted. *)
  unpacked : string list;  (** The theories without a current image, sorted; the pack is written only if there are none. *)
  foreign_theories : string list;
  (** For {!publish_pack}, the theories of which this store holds only
      images another builder signed, sorted; the pack is published only if
      there are none. *)
  unmeasured : string list;
  (** The packed theories whose image no measuring session of this store
      installed ({!verifier}'s [exactness]), sorted: their members are
      recorded as not read over their export view. *)
  library_interface : Pack.library_interface option;
  (** The library's interface digest the pack records
      ({!Pack.members_interface}), if every member has a measured interface digest. *)
  uninterfaced : string list;
  (** The packed theories with no measured interface digest, sorted, as a
      theory that ends inside a locale or that no measuring session checked
      or installed has none: while there is one, the pack records no
      library interface. *)
}

val pack : t -> library:string -> library_digest:string -> member:(string -> bool) -> packing
(** Once every image submitted is written ({!drain}), write a pack
    ({!Pack.write}) of library [library], whose sources have the digest
    [library_digest], holding the images this store would read of every
    theory that a session of this store opened and [member] admits: each
    image at the key that session computed, in every slot, from a pack or
    a loose file, provided the store still admits it, with the digest of
    the source that session read, where a later session of this store
    named the theory as an import by it, its interface digest, where a
    measuring session ({!verifier}'s [exactness]) checked or installed it,
    the interface digest that session took ({!Pack.member}'s [measured]),
    and, where a measuring session installed it, whether its image reads
    alike over its export view. If a theory has no
    such image, as when its check failed or its image could not be written,
    nothing is written and the theory is listed in [unpacked]. Packs are
    read by the next lookup of this store and every other. Raises
    {!Refusal.Refused} if the pack directory is not this user's. *)

val publish_pack : t -> library:string -> library_digest:string -> member:(string -> bool) -> signing_key:string ->
  destination:string -> packing
(** As {!pack}, but publish the pack into the [packs] directory of the
    shared store [destination], creating them if absent, readable by
    everyone, its index signed with the private key [signing_key] in
    {!Builder_signature.pack_namespace} ({!Pack.publish}). Only images this
    user built are published: if a theory has only an image another
    builder signed, nothing is written and it is listed in [foreign_theories]. *)

type installed = {
  installed_identity : string;  (** The pack's identity ({!Pack.identity}). *)
  installed_path : string;  (** Its local index in this store. *)
  builder : string;  (** The builder whose signature admitted it, as the trust list names it. *)
  fingerprint : string;  (** Its key's fingerprint. *)
  already : bool;  (** Whether this store already held a copy of it. *)
}

val install_pack : t -> published:string -> library:string -> library_digest:string -> (installed, string) result
(** Copy into this store a pack published in the directory [published] of
    the library [library] whose sources have the digest [library_digest],
    checked by this kernel in this image format, once a builder this
    store trusts is found to have signed it ({!Pack.copy}), unless the
    store already holds a pack of its identity. Loads then read it as the
    latest pack of the library. The [Error] says why none was installed:
    no pack of those sources is published there, those that are were
    checked by another kernel, or no trusted builder signed one, with each
    signature's refusal. *)

type pack_use = {
  library : string;
  identity : string;
  path : string;  (** The index. *)
  members_read : int;
  signed_by : string option;  (** For a pack copied from a shared store, the builder whose signature admitted it. *)
  interface : Pack.library_interface option;  (** The library's interface digest its index records. *)
}

val packs_used : t -> pack_use list
(** Each pack members were read from in this process, and how many. *)

(** {2 Remote caches}

    A builder publishes the pack of a library into a remote cache
    ({!Remote_cache}) under a {i key} that digests exactly the inputs its
    images were checked from ({!remote_key}); a machine computes the same
    key for the library it is about to load and fetches only what that key
    names, so a hit is always an exact match. A fetched pack is admitted
    under the same rules as one copied from a shared store: its index must
    carry the signature of a builder this store trusts, in
    {!Builder_signature.pack_namespace}, over {!Pack.message} for this
    kernel, and every segment must match the digest the index gives it.
    It must also be a pack of the library, and of the sources, it was
    fetched for. It is then copied into this store's [packs] directory,
    sealed with this user's secret and naming its builder, and read
    afterwards like any copied pack: only while the builder is trusted. *)

val remote_key : t -> build:string -> library:string -> library_digest:string -> requirements:(string * string) list -> string
(** The key, in hexadecimal, of the pack of the library [library], whose
    sources have the digest [library_digest] that its lock file records,
    checked by the build whose identity is [build], with each
    library it requires, directly or not, by name and the digest of its
    sources. It binds as well the image, kernel image and pack formats,
    {!Trusted_identity.digest} and this store's front end, which includes
    the parse allowance. Requirements are named by their sources for now:
    a library has no interface digest of its own yet, and its sources
    determine every key its importers compute, so a hit stays exact. *)

type remote_outcome =
  | Fetched of { identity : string; builder : string; fingerprint : string; bytes : int }
      (** The pack of this identity was fetched and copied, signed by this
          builder, after [bytes] bytes were transferred. *)
  | Held of string  (** The key names a pack of this identity, which this store holds already. *)
  | Absent  (** The cache holds no pack under the key. *)
  | Unreachable of string  (** The cache could not be asked, for this reason. *)
  | Refused of string
      (** What the cache holds under the key is refused, for this reason:
          unsigned, signed by a key this store does not trust, of another
          library, sources or kernel, or malformed or altered even when
          fetched twice. *)

val fetch_remote : t -> Remote_cache.t -> key:string -> library:string -> library_digest:string -> remote_outcome
(** Fetch the pack the remote cache publishes under [key], for the library
    [library] whose sources have the digest [library_digest], unless this
    store holds it already: first the key entry, then the pack's index, then
    the segments this store lacks, at most {!Remote_cache.transfers} at
    once, each streamed into a private staging directory of this store and
    checked against its digest, then moved into the [packs] directory, the
    sealed local index written last. A key entry, index or segment that is
    malformed or does not match is fetched once more before it is refused.
    The pack is read from the next lookup on. The outcome is recorded for
    {!remote_fetches}. *)

type remote_fetch = { cache : string; remote_library : string; outcome : remote_outcome }

val remote_fetches : t -> remote_fetch list
(** Each fetch from a remote cache in this process, in order: the cache, as
    {!Remote_cache.to_string} names it, the library and the outcome. *)

type remote_publication = {
  packing : packing;  (** The pack built and signed, as {!publish_pack} reports it. *)
  key : string;  (** The key it was published under. *)
  uploaded : int;  (** Files written into the cache: segments, the index and the key entry. *)
  present : int;  (** Segments, or the index, that the cache held already. *)
}

val publish_remote : t -> Remote_cache.t -> key:string -> library:string -> library_digest:string -> member:(string -> bool) ->
  signing_key:string -> remote_publication
(** As {!publish_pack}, into a private staging directory, then publish the
    signed pack into the remote cache under [key]: each segment and then the
    index, those it holds already left as they are, and last the key entry,
    so that a reader that finds the key finds everything it names. Raises
    {!Refusal.Refused}, naming the cache, if a file cannot be written. Nothing
    is written into the cache when the pack is not built. *)

val off_json : unit -> Graded_wire.Json.t
(** The status of a process with no image store: mode ["off"], every proof
    checked from source. *)

val json : t -> Graded_wire.Json.t
(** Mode ["cache"], or ["verify"] for a store that reads no image, the store, and the counters of {!usage}, with
    [kernelAdmitted], the theorems {!Kernel.Image.theorem} has admitted in
    this process, and the latest refusals. [sourceProofsExecuted] is false
    once a stored theorem has replaced an authored proof, whether by
    certifying its obligation or by installing its theory whole. Also the
    number of trusted builder keys, the shared stores, the images [copied]
    from them, the images read from packs ([packed]) and each pack read
    ([packs]: library, identity, index, members read and, for a copied
    pack, its builder), and, under [trusted], each builder whose signed images were
    used, with its key, fingerprint and number of theories; under [remote],
    each fetch from a remote cache ({!remote_fetches}): its cache, library
    and outcome ([fetched], [held], [absent], [unreachable] or [refused]),
    with the pack's identity, builder and bytes transferred, or the reason;
    for a store opened with [compare], mode ["verify-images"] and
    [verification], the images compared, those that agreed and each
    difference. *)

module For_test : sig
  val create : secret:string -> frontend:string -> ?trust:Builder_signature.trust -> ?shared:string list ->
    directory:string -> unit -> t
  (** {!create}, as if this build's front end had the given identity. *)

  val publish : prover:string -> t -> signing_key:string -> destination:string -> publication
  (** {!publish}, as if the kernel that checked the images had the identity [prover]. *)

  val publish_pack : prover:string -> t -> library:string -> library_digest:string -> member:(string -> bool) ->
    signing_key:string -> destination:string -> packing
  (** {!publish_pack}, as if the kernel that checked the images had the identity [prover]. *)

  val frontend : ?parse_items:string -> unit -> string
  (** The identity {!create} gives this build's front end, with
      {!Parse_allowance.variable} set to [parse_items], by default as it is
      in this process ({!Parse_allowance.setting}). *)

  val opened : unit -> int
  (** Files opened in this process to read loose images, their timings and
      packs ({!Pack.opened}). *)

  val submit : t -> control:Search_control.t -> key:string -> name:string -> (unit -> string) -> unit
  (** Submit the bytes an encoder returns as the verifier submits a checked
      theory's image: deferred to an encoder domain while there is room, and
      otherwise encoded at once through the same admission, under
      [control], for queue and cancellation contract tests. *)
end
