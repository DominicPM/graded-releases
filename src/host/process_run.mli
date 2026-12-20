(** Bounded execution of a child program, such as the OCaml compiler, without
    a shell or protocol codec. *)
type result = { status : Unix.process_status; output : string }

exception Error of string

exception Cancelled

type refusal_reason = Timeout | Output_limit
type refusal = {
  reason : refusal_reason;
  message : string;
  output : string;
  status : Unix.process_status option;
}

type limit
(** How long a child may run before the run is refused as stuck, with
    reason [Timeout]. *)

val elapsed : Deadline.t -> limit
(** Refuse the run once the deadline passes on the monotonic clock, however
    little processor time the child has had. This is for a caller whose own
    bound is genuinely in elapsed time, such as an editor request's deadline
    or a user's per-invocation timeout. On a heavily loaded machine such a
    run can be refused before the child has done its work. *)

val processor : float -> limit
(** [processor seconds] refuses the run once the child's process group has
    used more than [seconds] of processor time, user and system, as
    {!Process_group.processor_time} measures it every tenth of a second. The
    decision that a computing child is stuck therefore does not depend on how
    many other processes compete for the processor. A child blocked without
    computing, such as one waiting on a pipe or a lock, never exhausts that
    limit, so as a safety net the run is also refused after [10 *. seconds]
    of elapsed time: a working child must receive at least a tenth of a
    processor on average to avoid it. Raises [Invalid_argument] unless
    [seconds] is positive and finite; a run under this limit raises
    [Unix.Unix_error] on a platform where the group cannot be measured. *)

val run_recorded : ?max_output:int -> ?cancelled:(unit -> bool) -> limit:limit ->
  description:string -> program:string -> arguments:string list -> unit -> (result, refusal) Stdlib.result
(** Like {!run}, retaining the bounded prefix already read when timeout or
    output overflow refuses a run. [status] is the status observed before the
    refusal, if any; it does not describe the subsequent forced cleanup.
    Overflow retains at most [max_output] bytes. A timeout prefix need not
    contain every byte emitted by the child. Cancellation and callback
    exceptions propagate after terminating the child process group and
    reaping the owned child. Descendants that leave the group are not covered. *)

val run : ?max_output:int -> ?cancelled:(unit -> bool) -> limit:limit ->
  description:string -> program:string -> arguments:string list -> unit -> result
(** Drain merged stdout/stderr while waiting. Input is closed. Cancellation,
    output overflow and an exhausted [limit] terminate the child process group
    and reap the owned child. Descendants that leave the group are not
    covered. The [description] names the run for the author, as in [OCaml
    compilation]: {!Error} reports an overflow or timeout as that run's, an
    elapsed deadline as [OCaml compilation timed out] and an exhausted
    processor limit as [OCaml compilation exceeded its processor-time limit
    of 30 seconds]. *)
