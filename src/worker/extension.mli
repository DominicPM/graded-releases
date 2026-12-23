(** Explicit, named proof-method registration inside an extension worker. *)
type t

type argument = Term of Kernel.term | Facts of Kernel.thm list
(** Host-elaborated method arguments, in source order. Each name supplies one
    fact bundle; a parenthesised expression supplies one term. References are
    imported with remote kind checks before the method is called. *)

type goal = {
  arguments : argument list;
  context : Kernel.term list;
  assumptions : (string * Kernel.thm) list;
  conclusion : Kernel.term;
  bound : Graded.World.t;
}

type method_ = Connection.t -> goal -> Kernel.thm
(** Objects a method obtains are valid only during its invocation; the host
    withdraws them when it completes. Objects obtained by module initialisers,
    including antiquotations, remain valid for the worker's lifetime. *)

val create : unit -> t

val register : t -> Graded.Ident.t -> method_ -> unit
(** Duplicate names fail. Registration is frozen while serving proof requests. *)

val serve : Connection.t -> t -> unit
(** Advertise the registered methods, then serve invocations until stopped.
    Any exception a method raises becomes that invocation's failure, reported
    by its message ([Printexc.to_string] for exceptions other than [Failure],
    {!Refusal.Refused} and {!Connection.Error}); the worker keeps serving.
    A result is only a reference: the host independently checks the actual
    theorem against the original proposition, context, assumptions and grade. *)

exception Stopped
(** A staged driver must stop initialising modules after the host closes it. *)

val checkpoint : stage:int -> Connection.t -> t -> unit
(** Serve methods while paused before a source command. Return only when the
    host advances this exact stage; registration then becomes available again.
    [Stop] raises [Stopped], preventing subsequent initialisers from running. *)

val initialiser_failed : Connection.t -> t -> exn -> unit
(** Report to the host that the initialiser of the most recently advanced
    stage raised [exn]. The generated driver calls this and then exits; before
    any stage has been advanced the exception is re-raised. *)

val quote_type : Connection.t -> int -> Kernel.simple_type

val quote_term : Connection.t -> int -> Kernel.term

val quote_theorem : Connection.t -> int -> Kernel.thm

val quote_theorems : Connection.t -> int -> Kernel.thm list
(** Fetch pre-resolved quotation references by their source identity. Imports
    still check the reference's session and object kind remotely. *)
