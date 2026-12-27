(** Builder signatures: which builders a machine trusts, and whether a
    builder signed exact bytes.

    A builder signs the index of the theory images it publishes
    ({!Theory_image.publish}), or of the pack of a library's images
    ({!Theory_image.publish_pack}), so that another machine may install
    those images without checking their proofs again. This module decides
    only whether a signature over given bytes was made by a key this machine
    lists as a trusted builder's; which images an index admits is
    {!Theory_image}'s concern, image by image, by digest.

    {b Keys and the trust list.} Builder keys are OpenSSH public keys,
    normally Ed25519. A machine trusts no builder unless its configuration
    lists one: the file [graded/trusted-builders] in the configuration
    directory ([XDG_CONFIG_HOME], else [~/.config]) and every file given with
    [--trusted-builder]. Each line is either an OpenSSH [allowed_signers] line,
    [principals [options] algorithm base64-key [comment]], or a bare public
    key, [algorithm base64-key [comment]], as in a [.pub] file, whose builder
    is named by its comment or else by the file. The only option accepted is
    [namespaces="…"], which restricts the key to the kinds of index it
    names, {!namespace} for image indexes and {!pack_namespace} for packs: a
    line whose namespaces exclude both lists no builder, and any other
    option, such as an expiry, is refused rather than ignored. The keys in [graded/revoked-builders] of the same
    directory, written either way, are revoked: a revoked key is not trusted
    whichever list names it. Every file read must belong to this user and be
    writable by no one else, since whoever can write it decides what is
    admitted.

    {b Verification.} The signature is an OpenSSH signature ([SSHSIG]) in the
    namespace of the kind of index signed, {!namespace} unless a caller
    names {!pack_namespace}. This module reads the signing key from the
    signature and looks it up in the trust list itself; only then does it ask
    [ssh-keygen -Y verify] whether the signature is that key's over the exact
    bytes, with an allowed-signers file it writes holding that one key alone.
    [ssh-keygen] is found by a checked lookup of absolute [PATH] directories
    and run without a shell; its answer is a yes or no. Any failure, a missing
    program, a timeout, an unexpected exit, refuses the signature: nothing
    falls back to trusting. Verification spawns one process, so a caller
    verifies an index once and admits its images by digest. *)

val namespace : string
(** ["graded-image-index"], the OpenSSH signature namespace of image indexes. *)

val pack_namespace : string
(** ["graded-pack-index"], the OpenSSH signature namespace of the indexes of packs. *)

type key = {
  principal : string;  (** The name this machine's trust list gives the builder. *)
  public_key : string;  (** The key as the list writes it: its algorithm, a space and its base64 blob. *)
}

type trust
(** The builder keys a machine trusts, less those it revoked. *)

val none : trust
(** Trust in no builder: the default of every store. *)

val configuration : string -> string option
(** [configuration name] is the file [graded/name] in the user's
    configuration directory, [XDG_CONFIG_HOME] or else [~/.config], or
    [None] if neither names an absolute path. The file need not exist. *)

val load : ?files:string list -> unit -> trust
(** The builders listed in [trusted-builders] of the configuration directory,
    if it exists, and in each of [files], which must exist, less the keys in
    [revoked-builders], if it exists. Raises {!Refusal.Refused} for a file
    that cannot be read, is not a regular file of this user, is writable by
    others, or has a line that is neither form or carries an unsupported
    option. *)

val parse : ?revoked:string -> name:string -> string -> trust
(** The trust a list's text gives, less the keys in the text [revoked]:
    {!load}'s reading of one file, named [name], without the file. *)

val keys : trust -> key list
(** The trusted keys, revoked ones excluded, in the order listed, whatever
    kinds of index they may sign. *)

val listed : trust -> public_key:string -> key option
(** The trust list's entry for a key, written as {!key.public_key} is, if
    it is trusted and not revoked, for either kind of index. Spawns no
    process: a store that copied a signed image or pack asks this again each
    time it reads the copy, so that removing or revoking a key withdraws
    every image it vouched for. Which kinds of index a key may sign is
    decided when its signature is verified. *)

type verified = {
  builder : key;  (** The trusted key that signed, as the trust list names it. *)
  fingerprint : string;  (** How [ssh-keygen] identifies the key, such as ["ED25519 key SHA256:…"]. *)
}

val verify : ?namespace:string -> trust -> message:string -> signature:string -> (verified, string) result
(** Whether the armoured OpenSSH [signature] was made over exactly [message],
    in [namespace] (default {!namespace}), by a key that [trust] lists for
    that namespace and has not revoked; [Error] says why not. *)

val sign : ?namespace:string -> key_file:string -> string -> string
(** [sign ~key_file message]: the armoured OpenSSH signature of [message] in
    [namespace] (default {!namespace}) by the private key in [key_file], or the key an agent holds
    for the public key in [key_file], made by [ssh-keygen -Y sign]. The key
    must be usable without a passphrase prompt. Raises {!Refusal.Refused} if
    [ssh-keygen] is missing or fails. *)
