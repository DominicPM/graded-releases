(** Library packs: the theory images of one library, built by one front
    end, held in a single index file and a few content-addressed segment
    files of an image store, so that a load reads each member without
    opening a file of its own.

    A pack adds nothing to what an image store trusts. Each member is the
    payload of an image that the store would otherwise read as a loose file
    ({!Theory_image}), byte for byte, under the file name that loose image
    has, and it is read only through the same admission: its key and
    theory must be the ones loaded, and its theorems pass the kernel's
    checks exactly as a loose image's do. What vouches for a member's
    bytes is a BLAKE2b-256 digest of its payload in the pack's index,
    where a loose image has a seal of its own; the index is vouched for in
    turn by the seal of this user's secret. A pack that cannot be read, or a member whose
    digest does not match, is refused, and the store reads the loose image
    or checks the theory from source instead.

    {b The index.} The file begins with a fixed preamble: a magic line, the
    pack format, the size and number of the blocks of the canonical part,
    its length and its Merkle root, and where the local part lies. The
    {i canonical part} depends only on what the pack holds: the image and
    kernel image formats, {!Trusted_identity.digest}, the identity of the
    front end that recorded the members, the library's name and the digest
    of its sources, the segments by digest and length, and the members
    sorted by theory name and file name, each with its segment, place,
    length, payload digest and direct imports, given by member rank within
    the pack or by name outside it, the BLAKE2b-256 digest of the source it
    was checked from, its interface digest ({!Theory_interface}) where
    the store that packed it had taken it for an importer, the interface
    digest its measuring load took, and whether its image reads
    alike over its export view, and the library's interface digest
    ({!library_interface}) where every member records an interface digest.
    Two packs of the same images, interface digests and export flags are
    the same bytes. The canonical part is divided into blocks of
    {!block_size} bytes, whose BLAKE2b-256 digests follow it; the root
    digests those, so that a reader verifies each block only when it first
    reads from it, and the root alone stands for the whole. The pack's
    {i identity} is that root.

    The {i local part}, outside the canonical part, says whether the pack
    was copied from a published one, where this store keeps each segment,
    who vouches for each member ({!origin}) and how long each member's
    proofs took, which differs from one check to the next. A local index
    ends with the BLAKE2b-256 digest, keyed by this user's secret, of the
    preamble, which holds the root, and of the local part.

    {b Published packs.} A builder publishes a pack into a shared store
    with the same canonical part, followed in place of a local part by an
    OpenSSH signature ({!Builder_signature}, in
    {!Builder_signature.pack_namespace}) over {!message}, which names the
    kernel and the root, and so every byte of the canonical part and of
    every segment. Its segments are beside it, readable by everyone. A
    client verifies the signature once, then {!copy} copies the segments
    into its own store, checking each against its digest, and writes a
    local index naming the builder as every member's origin. Nothing is
    mapped from a shared store.

    {b Segments.} Members' payloads are concatenated in rank order into
    segments of at most {!segment_bytes} bytes (a larger payload has one
    of its own), each named by the BLAKE2b-256 digest of its contents.
    Segments are mapped into memory when a member of theirs is first read,
    and only from the store's own directory. A member read is copied out of
    the mapping and its digest checked on the copy, so that no byte is
    trusted before it is read. *)

val format : int
(** The pack format, in the preamble. *)

val suffix : string
(** [".grp"], the suffix of an index file, named by the pack's identity in
    hexadecimal. *)

val segment_suffix : string
(** [".grs"], the suffix of a segment file, named by its digest in hexadecimal. *)

val block_size : int
(** The bytes of each block of the canonical part that a reader verifies on
    first use: 16 KiB. *)

val segment_bytes : int
(** The most bytes a segment holds, unless one payload alone is larger: 64 MiB. *)

type header = {
  image_format : int;  (** The theory image file format of the members. *)
  kernel_format : int;  (** {!Kernel.Image.format}. *)
  trusted : string;  (** {!Trusted_identity.digest} of the kernel that checked the members. *)
  frontend : string;  (** The identity of the front end whose store recorded the members. *)
  library : string;  (** The library's name. *)
  library_digest : string;  (** The digest of the library's sources, as its lock file gives it. *)
}

type origin = Built | Signed of { builder : string; public_key : string; fingerprint : string }
(** Who vouches for a member: this user's own check, or a builder this
    machine trusted when it copied the member. *)

type member = {
  name : string;  (** The theory. *)
  file : string;  (** The file name of the loose image it stands for. *)
  payload : unit -> string;  (** Its image's payload, read once while the pack is written. *)
  imports : string list;  (** The theories it imports directly. *)
  source_digest : string;  (** The BLAKE2b-256 digest of the source it was checked from, 32 bytes. *)
  interface : string option option;
  (** Its interface digest ({!Theory_interface.digest}), 32 bytes, as the
      check that recorded it took it: [None] where it was not taken, [Some
      None] for a theory with none. A load names an import installed from
      the member by it, and installs a member that has one over its header. *)
  measured : string option;
  (** Its interface digest as the measuring load of [graded_cli pack] took
      it of every theory, importers or none: what the library's interface
      ({!members_interface}) is taken over. No load reads it, so recording
      it changes nothing a load installs. *)
  exportable : bool;
  (** Whether its image, read over its export view rather than over the
      join of its imports, declares what its check declared
      ({!Theory_image.exportable}), as a load of it from its image measured. *)
  timings : string;  (** How long its proofs took, as the file beside its loose image records it. *)
  origin : origin;
}

(** {2 The library's interface} *)

type library_interface = {
  view : string;
  (** Which interface of each theory the digest is taken over:
      {!theories_view} today. A later view, such as the public interface of
      each theory once declarations can be private, names another input set
      under the same field, so that a reader keys on the pair and no format
      changes. *)
  digest : string;  (** The digest, 32 bytes. *)
}
(** What the libraries built on a library can observe of it, as one digest. *)

val theories_view : string
(** ["theories"]: the view over the interface digest
    ({!Theory_interface.digest}) of every theory of the library, as every
    theory is importable. *)

val library_interface_digest : library:string -> view:string -> (string * string * string list) list -> string
(** The BLAKE2b-256 digest, under the tag [graded-library-interface 1], of
    the view, the library's name and, sorted by theory name, each theory's
    name, its interface digest and the names of the theories it imports
    directly, sorted. Theories whose records and import edges are equal give
    equal digests whatever order they are listed in, and the libraries
    they import from are named only by theory: their own digests say what
    those hold. Raises [Invalid_argument] for a theory listed twice or a
    malformed digest. *)

val members_interface : library:string -> member list -> library_interface option
(** The library's interface over {!theories_view} for a pack of these
    members, taken over their [measured] interface digests, if each
    theory's members agree on one and on their imports, and there is a
    member; [None] where any member has no measured digest. *)

exception Another_format
(** Raised by {!read} and {!read_published} for an index of another pack
    format, which another build of Graded wrote and this one passes over. *)

val write : secret:string -> directory:string -> header -> member list -> string
(** Write a pack of these members into [directory], which must exist:
    first each segment it lacks, then the index, sealed with [secret],
    each by atomic rename of a private file of mode [0600]. Returns the
    index's path. Members are read in rank order, at most one segment's
    payloads held at once. Raises [Invalid_argument] for two members of
    the same file name, a malformed name or a secret of the wrong length. *)

val message : trusted:string -> identity:string -> string
(** The text a builder signs to publish the pack of this identity checked
    by this kernel: [graded-pack-index 1], then a line [prover] with
    [trusted] and a line [pack] with [identity]. *)

val publish : sign:(string -> string) -> directory:string -> header -> member list -> string
(** Write a published pack of these members into [directory], which must
    exist, as {!write} does but readable by everyone and with [sign]'s
    armoured signature of {!message} in place of a local part and seal.
    Members' origins and timings are not published. Returns the index's
    path. *)

type t
(** A pack whose index has been read and whose seal has been checked. *)

val read : secret:string -> max_bytes:int -> string -> t
(** Read the index at this path: a regular, singly linked, private file of
    this user within [max_bytes], whose preamble is well formed, whose seal
    is [secret]'s and whose block digests give its root. Its blocks are
    verified when first read. Raises {!Refusal.Refused} otherwise. *)

val read_unsealed : max_bytes:int -> string -> t
(** {!read} without checking the seal, for reports that admit nothing, such
    as which methods each member's proofs called: its blocks and its
    members' digests are still checked when read. *)

val interface_of : t -> library_interface option
(** The library's interface its index records ({!members_interface}). *)

val path : t -> string
val identity : t -> string
(** The Merkle root of its canonical part, in hexadecimal. *)

val header : t -> header
(** Raises {!Refusal.Refused} if a block it reads is altered, as every
    accessor below does. *)

val size : t -> int
(** The bytes of its index and segments. *)

val members : t -> int

val find : t -> string -> int option
(** The rank of the member standing for the loose image of this file name. *)

val named : t -> string -> int list
(** The ranks of the members of this theory, by binary search: one for
    each image file of it the pack holds. *)

val name : t -> int -> string
val imports : t -> int -> string list
val source_digest : t -> int -> string
(** The digest of the source the member was checked from, 32 bytes. *)

val interface : t -> int -> string option option
(** The member's interface digest, as {!member} gives it. *)

val measured : t -> int -> string option
(** The member's measured interface digest, as {!member} gives it. *)

val exportable : t -> int -> bool
(** Whether the member's image reads alike over its export view, as
    {!member} gives it. *)

val origin : t -> int -> origin
val timings : t -> int -> string

val copied : t -> origin option
(** The builder whose signature a copied pack was admitted under, as every
    member's origin; [None] for a pack built in this store. *)

val payload : t -> int -> room:int -> bytes
(** The member's payload after [room] bytes of zeros, copied out of its
    segment, which is mapped on first use, its digest checked on the
    copy. Raises {!Refusal.Refused} for a segment that is missing, not a
    private regular file of this user, of the wrong length, or holding
    bytes that do not match the member's digest. *)

val opened : unit -> int
(** Files this module has opened in this process: an index each read, and
    a segment each mapped. *)

(** {2 Published packs} *)

type published
(** A published pack whose index has been read, every block of its
    canonical part checked against its root, and whose signature has not
    yet been verified. *)

val read_published : max_bytes:int -> string -> published
(** Read the published index at this path: a regular file within
    [max_bytes], named by its identity, whose preamble is well formed and
    whose blocks give its root. Raises {!Refusal.Refused} otherwise. *)

val published_pack : published -> t
(** Its canonical part, for {!header}, {!identity} and {!members}: it has
    no local part, so {!origin}, {!timings} and {!payload} are not for it. *)

val signature : published -> string
(** The armoured signature that follows its canonical part. *)

val segments : published -> (string * string * int) list
(** Its segments, in order: each one's file name, the BLAKE2b-256 digest of
    its contents, 32 bytes, and its length. *)

val copy : secret:string -> directory:string -> origin:origin -> published -> string
(** Once its signature is verified, copy the published pack into
    [directory]: each segment that [directory] does not already hold as a
    private file of its name and length, streamed from beside the index
    into a private temporary file, a buffer at a time, and installed by
    rename once its digest is checked; then a local index sealed with
    [secret], marked as copied and naming [origin] for every member.
    Returns the local index's path. Raises {!Refusal.Refused} for a
    segment that is missing, of the wrong length or altered. *)

(** {2 Housekeeping} *)

type summary = {
  summary_library : string;
  summary_copied : bool;  (** Whether it was copied from a published pack. *)
  summary_segments : string list;  (** The segment files its local part names. *)
}

val summary : max_bytes:int -> string -> summary option
(** The library and segments an index names, read without checking its
    seal, to order housekeeping only: nothing is admitted on its word.
    [None] for a file this build cannot read. *)
