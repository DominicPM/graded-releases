(** Helper programs that Graded runs but does not trust: [ssh-keygen], which
    verifies and makes builder signatures ({!Builder_signature}), and [curl],
    which transfers files to and from a remote cache over HTTP
    ({!Remote_cache}).

    A helper is found by a checked lookup of the absolute directories of
    [PATH], so that the working directory never supplies the program, and it
    is run without a shell. Every exchange is through files in a directory
    the caller owns: no pipe can block either side, and nothing a helper
    writes is held in memory beyond what the caller reads back. A run that
    outlasts its time limit is killed. A helper's answer is only ever
    evidence that the caller checks, such as a yes or no, or a file whose
    digest the caller compares with one it trusts. *)

val find : string -> string option
(** The absolute path of the named program in the first absolute directory
    of [PATH] holding an executable regular file of that name. *)

type running
(** A helper that has been started and not yet waited for. *)

val start : program:string -> string list -> directory:string -> name:string -> ?input:string -> timeout:float -> unit -> running
(** Start [program], an absolute path, with these arguments: its standard
    input the file [input] of [directory] (default [/dev/null]), its
    standard output and error new files [name.stdout] and [name.stderr] of
    [directory], which must not exist. It must finish within [timeout]
    seconds of starting. Raises [Unix.Unix_error] if it cannot be started. *)

type outcome =
  | Exited of { status : int; output : string; complaint : string }
      (** It exited with this status, having written [output] to its
          standard output and [complaint] to its standard error. *)
  | Signalled  (** A signal ended it. *)
  | Timed_out  (** It outlasted its time limit and was killed. *)

val finish : running -> outcome
(** Wait for the helper to end, or kill it once its time limit has passed. *)

val run : program:string -> string list -> directory:string -> name:string -> ?input:string -> timeout:float -> unit -> outcome
(** {!start} followed by {!finish}. *)

val first_line : string -> string
(** The first line of a helper's complaint, trimmed, to quote in a
    diagnostic: ["no reason given"] for an empty one. *)
