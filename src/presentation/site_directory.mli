(** Publication of complete documentation sites.

    A site is installed from a sibling staging directory in place of the
    previous one. A receipt, [OUTPUT.graded-publish], records the publishing
    process, the previous site and the stage by device and inode; the
    previous site is renamed to [OUTPUT.graded-backup], the stage renamed
    into its place, and the backup deleted. Between the two renames there is
    briefly no site at the output: this is a recoverable replacement, not an
    atomic exchange. *)

val marker : string
(** [.graded-html], the file at the top of every site [graded_cli html]
    writes, without which no directory is replaced or deleted. *)

val abandoned_after : float
(** Seven days, in seconds: far longer than any publication runs. *)

val abandoned : pid:int -> since:float -> bool
(** Whether what the process [pid] made, no later than the time [since],
    has been abandoned: the process is no longer running, or it was made
    more than {!abandoned_after} ago, so that a process ID another process
    has since taken does not keep it for ever. A process of another user's
    counts as running. *)

val stage : prefix:string -> string -> string
(** [stage ~prefix output] creates a fresh directory beside [output] to
    write a site in before it is published there, named by [prefix], this
    process's ID and a random suffix. Stages with that prefix beside
    [output] that are {!abandoned}, as one a process killed outright left
    is, are removed first. *)

val validate_output : string -> unit
(** Require an absent path, an empty real directory, or a real directory
    bearing the {!marker}; raise {!Publication_error.Failed} saying which it is not. Symbolic
    links at the output are refused. *)

val publish : ?rename:(string -> string -> unit) -> stage:string -> output:string -> unit -> unit
(** Install the site [stage], a sibling of [output] bearing the {!marker},
    at [output], replacing the site there. A receipt left by a publication
    that stopped part way is recovered first, if it is {!abandoned} and
    nothing it names has moved: the previous site is restored, or the new
    one kept and the backup deleted. If installation fails, the previous
    site is renamed back, and if that fails too, the backup and the receipt
    are kept for the next publication to recover. Raise {!Publication_error.Failed} for an
    unsafe or unknown receipt, another publication in progress, a stage that
    is not a sibling site, an output that is not a site, and an unrecorded
    backup, before moving anything. [rename] renames a directory; tests
    replace it to interrupt publication. *)
