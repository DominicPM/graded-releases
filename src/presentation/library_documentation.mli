(** Catalogue and tag-registry inputs owned by a theory source root. *)
type t
(** An immutable selection and byte snapshot, independent of proof checking. *)

val capture : string -> t
(** Capture [documentation.json] in a theory root. When present it must be
    [{"version":1,"catalogue":"relative/path.md"}]; the relative path may
    point outside the theory root so a project book can own its metadata.
    That Markdown supplies both the notable-result catalogue and tag registry.
    Without configuration, the root's optional [README.md] remains the source.
    Configured missing inputs, malformed configuration/registries and unstable
    reads raise {!Publication_error.Failed}. Reads are regular files, bounded to 64 KiB of
    configuration and 8 MiB of Markdown, with inode and byte-snapshot checks. *)

val fingerprint : t -> string
(** A stable BLAKE256 identity of the selected canonical input paths,
    presence and bytes. File timestamps and inode numbers do not contribute,
    so a fresh renderer process can recapture and compare the exact
    publication configuration chosen by the checker. *)

val path : t -> string
(** The selected Markdown's canonical path, or its default path if absent. *)

val catalogue : t -> Catalogue.area list

val tags : t -> Tag_registry.t

val verify : t -> unit
(** Require configuration presence/bytes and the selected metadata's
    identity/bytes to match capture. A change, removal, creation or unreadable
    input raises {!Publication_error.Failed}, so callers can refuse stale publication/results. *)
