(** Fresh-process phases of documentation publication. *)

type phase = Check | Render

val current : unit -> (phase * string) option
(** The private phase and snapshot directory requested by the parent
    [graded_cli html] process, or [None] in the public invocation. A malformed
    or unsafe private request is refused with {!Graded.Refusal.Refused}. *)

val with_snapshot_directory : beside:string -> (string -> 'a) -> 'a
(** Run an action with a fresh private directory beside the path [beside],
    removing the directory and everything below it afterwards. It holds the
    whole site's page bodies, which can be gigabytes, so it is made beside
    the site rather than in a temporary directory that may be memory. The
    directory records its owner, so that one left by a process killed
    outright is removed by the next publication beside the same path, once
    {!Graded_presentation.Site_directory.abandoned}. *)

val run : phase -> snapshot_directory:string -> int
(** Re-execute this exact [graded_cli] invocation in [phase], inheriting
    standard input, output and error. Return the child's exit status, or for
    a child ended by a signal, say so on standard error and return 128 plus
    the signal's system number, as a shell does. A hangup, interrupt or
    termination of this process is passed to the child, which is awaited. A
    [SIGUSR1], a request for a report, is passed to a running child, which
    answers it, and never ends this process. *)

val abandoned : unit -> bool
(** In a phase, whether the process that started it has gone: nothing remains
    to remove the private directory or report the phase's status, so its work
    should stop. Always [false] in the public invocation. [graded_cli html]
    asks at the start of each phase and at every heartbeat tick while
    checking, which it then cancels. *)

val dispatch : beside:string -> check:(string -> int) -> render:(string -> int) -> int
(** In the public process, run a fresh checker and then, only if it succeeds,
    a fresh renderer through one private snapshot directory made beside the
    path [beside] ({!with_snapshot_directory}). In a child,
    invoke only the callback for its requested phase. The directory is always
    removed by the public process. *)
