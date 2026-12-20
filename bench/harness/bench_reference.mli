(** Reference solvers, used when they are installed.

    A reference answer is only a comparison point: it never decides whether
    a Graded answer is accepted, which is the kernel's job. *)

type language = Dimacs | Smtlib

val available : string -> bool
(** Whether a supported reference solver of that name is on [PATH]. Only
    ["z3"] is supported so far; another solver is added by its command line
    and output convention. *)

val run : solver:string -> language:language -> timeout:float -> path:string -> Graded_wire.Json.t
(** [run ~solver ~language ~timeout ~path] runs the solver on the instance
    file [path] under the solver's own time limit, and reports
    [{"solver", "answer", "seconds"}] with [answer] one of ["sat"], ["unsat"],
    ["unknown"] or ["error"]. *)
