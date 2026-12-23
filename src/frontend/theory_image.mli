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
    which binds the exact sources, and on the record's front-end identity.

    {b Keys.} The key of a theory binds: the image file format and
    {!Kernel.Image.format}; {!Trusted_identity.digest}, the identity of the
    kernel sources; the built-in base's name; the theory's name and the
    BLAKE2b-256 digest of its exact source; and the keys of its effective
    imports, recursively, so any change to an import's source invalidates
    every importer. The elaborator, packages and automation are deliberately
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

    Theories with embedded OCaml or proof-method declarations, private
    proposals, edited targets and their importers, and traced checks have no
    session and are checked from source, as the loader decides. A proposal
    whose edit is applied has its image written when the loader promotes it
    ({!Theory_loader.promote_proposals}). *)

type limits = {
  max_bytes : int;  (** The largest image read or written. *)
  max_files : int;
  (** Images kept. Eviction starts with the least recently written records.
      An additional whole record is evicted before its portable counterpart. *)
  max_total_bytes : int;  (** Bytes kept, with the same eviction order. *)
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
(** 1 GiB an image, 65536 images, 32 GiB in the store, 256 MiB queued,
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
}

type t

val user_secret : unit -> string
(** The secret that seals this user's images, kept with mode [0600] in
    [graded/theory-image-secret] under [XDG_STATE_HOME], or else
    [~/.local/state], outside any project, and created on first use. Fails if
    neither variable names an absolute path or the file is not private. *)

val create : secret:string -> ?limits:limits -> ?read:bool -> ?housekeeping:bool -> directory:string -> unit -> t
(** Open, creating it with mode [0700] if absent, the image store at
    [directory], whose images are sealed with [secret]. With [read] false (default true), as for [--artefacts
    verify], no image is read: every proof is checked from source and every
    theory checked has its image written. The store keeps itself within its
    [limits] as it opens and after every 1024 writes, removing images in the
    order of {!limits.max_files} and the temporaries of writes interrupted
    over an hour ago. With [housekeeping] false (default true), it removes neither,
    as for a test process sharing an engine's store: it only adds images,
    each by atomic rename, and a writer removes only its own temporary when a
    write fails. Raises [Invalid_argument] for
    invalid limits, a secret of the wrong length, or a directory that is not a
    real directory owned by this user and closed to others' writes. *)

val default_cache : string -> string
(** The private artefact store for a root, whose [images] directory holds
    theory images: [_build/cache/graded/proofs] of the nearest directory
    containing the root, itself included, with a [dune-project], where
    [make html] and the editor's default setting also keep it. Elsewhere,
    [graded/proofs] in an absolute [XDG_CACHE_HOME], else in [~/.cache]. *)

val verifier : ?whole:(Theory_name.t -> bool) -> ?results:bool -> t -> Theory_loader.verifier
(** For a theory the loader may load from an image: a session offering the
    image at the theory's exact key, if one is readable, and recording every
    proved obligation. An import whose image records it whole is installed
    from it, elaborating none of its commands, unless another front end wrote
    that record or [whole] refuses its name, as for a theory whose commands a
    consumer elaborates again; it is then checked with the image's proofs.  With [results], an installed
    theory has each command's result as its image recorded what a page
    shows of it ({!Theory_document.read_presentation}).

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

val reads : t -> bool
(** Whether the store offers images to loads, as {!create}'s [read]. *)

val usage : t -> usage

val refusals : t -> (string * string) list
(** The latest refusals, newest first, at most 16: each theory and why its
    image or one of its stored theorems was refused. *)

val off_json : unit -> Graded_wire.Json.t
(** The status of a process with no image store: mode ["off"], every proof
    checked from source. *)

val json : t -> Graded_wire.Json.t
(** Mode ["cache"], or ["verify"] for a store that reads no image, the store, and the counters of {!usage}, with
    [kernelAdmitted], the theorems {!Kernel.Image.theorem} has admitted in
    this process, and the latest refusals. [sourceProofsExecuted] is false
    once a stored theorem has replaced an authored proof, whether by
    certifying its obligation or by installing its theory whole. *)

module For_test : sig
  val create : secret:string -> frontend:string -> directory:string -> unit -> t
  (** {!create}, as if this build's front end had the given identity. *)

  val submit : t -> control:Search_control.t -> key:string -> name:string -> (unit -> string) -> unit
  (** Submit the bytes an encoder returns as the verifier submits a checked
      theory's image: deferred to an encoder domain while there is room, and
      otherwise encoded at once through the same admission, under
      [control], for queue and cancellation contract tests. *)
end
