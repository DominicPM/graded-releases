(** A check spread over several worker processes on one machine
    ([graded_cli check --workers N]).

    The coordinator reads the headers of the requested theories' closure,
    cuts the closure, less the requested theories themselves, into units,
    and checks each unit in a fresh worker process, [graded_cli worker],
    started with the same options. Workers hand each other what they
    checked only through the store of theory images: a unit starts once the
    units it imports from have ended and their images are in the store. The
    caller then checks the requested theories in process over that store,
    as an ordinary check reusing images does, so that its report,
    diagnostics, statuses and images are those of a single-process check;
    whatever a worker failed to check, or crashed before checking, is
    checked then. A worker's failure therefore costs only time.

    {b Units.} Units are formed as workers come free, from the theories
    ready then, so that every theory of a unit imports only theories
    checked or in the unit. A library of the closure weighing at most a cap,
    the closure's weight over twice the workers, is one unit once all it
    imports from other libraries is checked; a heavier library goes in
    chunks of at most the cap, each grown from the ready theory with the
    heaviest chain above it by the library's theories that import only
    theories checked or in the chunk. A theory weighs its latest check's
    recorded seconds, or else its source's bytes. A theory with an image of
    its exact source, all of whose imports are such, is current and goes to
    no worker.

    {b Memory.} A unit's estimate is a fixed process cost plus, for each
    theory of the unit and its ancestry, a multiple of the size of the
    latest image the store wrote for its source
    ({!Graded.Theory_image.recorded_bytes}), or of its source's size when
    there is none. A unit is admitted only while the running units' memory,
    each taken as the larger of its estimate and the footprint its worker
    last reported, plus the unit's estimate and a margin, stays within the
    budget, and while the host has the unit's estimate and the margin
    available; a unit is always admitted when none runs. While the host has
    less than the margin available, nothing new is admitted, and running
    workers are left to finish.

    {b Protocol.} Content-Length framed JSON over the worker's standard
    input and output ({!Graded_host.Worker_process}): the worker sends
    [hello] (protocol, build, kernel, process), is sent one [check] (unit,
    theories), sends [progress] (theory, event) and [memory] (footprint,
    peak) messages, then [done] (unit, checked, failed, seconds, peak) once
    its images are in the store, and exits when sent [exit] or at the end
    of its input. Messages name theories, never paths or objects, so that
    another transport could carry them. *)

type event = Checking | Checked
(** What a worker reports of a theory for the progress display. *)

type summary = {
  units : int;  (** The units formed, each checked by one worker. *)
  current : int;  (** Theories sent to no worker, since they and all they import had images of their sources. *)
  workers_started : int;  (** Worker processes started. *)
  ended : int;  (** Units whose worker reported them done. *)
  lost : int;  (** Units whose worker ended without reporting them done. *)
  skipped : int;  (** Theories sent to no worker, since a theory they import failed or was lost. *)
  most_at_once : int;  (** The most units that ran at once. *)
  peak_combined : int;  (** The largest sum of the workers' reported footprints, in bytes. *)
  budget : int;  (** The memory budget units were admitted under, in bytes. *)
  held_for_memory : int;  (** Times a ready unit waited because its estimate did not fit. *)
  estimates : (int * int) list;  (** Each ended unit's estimate and the peak footprint its worker reported, in bytes. *)
  reported : Graded.Theory_name.t -> bool;  (** Whether a worker reported the theory checked. *)
}

val coordinate : workers:int -> budget:int option -> jobs:int -> fork_proofs:bool -> Runtime_options.t ->
  Runtime_options.setup -> Graded.Theory_name.t list -> print:(event -> Graded.Theory_name.t -> unit) -> summary
(** Check the closure of the named theories, less the theories themselves,
    in at most [workers] worker processes at once, each with [jobs] places,
    under [budget] bytes ({!default_budget} when [None]). [print] is called
    on the calling domain for each theory a worker begins or checks. Every
    worker has ended, or been killed with its process group, before this
    returns or raises. *)

val default_budget : unit -> int
(** Three fifths of physical memory, or four fifths of what the host has
    available now, whichever is less. *)

val report : summary -> unit
(** One line on standard error saying what the workers did. *)

val serve : fork_proofs:bool -> Runtime_options.t -> int
(** The worker's side ([graded_cli worker]): serve one coordinator's [check]
    over standard input and output, then exit with the status returned.
    For the tests, a worker sent a unit holding the theory that
    [GRADED_TEST_WORKER_CRASH] names exits at once, without a word. *)
