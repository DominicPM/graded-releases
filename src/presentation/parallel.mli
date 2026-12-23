(** Work shared among domains while a site is written. *)

val map : jobs:int -> ?budget:int * ('a -> int) -> 'a Seq.t -> ('a -> 'b) -> 'b list
(** [f] applied to every item on up to [jobs] domains, the calling domain
    among them, keeping the items' order. The sequence is forced once, an
    item at a time, as domains become free, one domain at a time, so it may
    be read from a file as it goes and holds no more items than are being
    worked on. While memory is pressured ({!Graded.Runtime_memory.pressured})
    no item starts beside one under way, so that what each holds is not
    multiplied. With [budget = (total, weight)], no item starts while
    those under way weigh so much that it would take them beyond [total],
    so that a few heavy items are worked on alone; an item always starts
    when none is under way. Items start in order. [f] must be safe to run
    on several domains at once. Once an
    item fails no further item is started, and the first failure is raised;
    so is a failure forcing the sequence, and a failure to spawn a domain,
    after which the domains already spawned take no further item. The results
    are the value returned, so all are held until every item has finished.
    Every spawned domain is joined before returning or propagating a
    failure. *)

type pool
(** Domains running tasks as they are submitted, from any domain. *)

val pool : workers:int -> capacity:int -> ?budget:int -> unit -> pool
(** Start [workers] domains, with room for [capacity] tasks waiting; both
    are at least one. Tasks start in the order they were submitted. While
    memory is pressured ({!Graded.Runtime_memory.pressured}) no task starts
    beside one running, while one always may. With a [budget], no task
    starts while those running weigh so much that it would take them beyond
    it, so that a few heavy tasks run alone. *)

val submit : pool -> ?weight:int -> (unit -> unit) -> unit
(** Queue a task of a [weight] (default 0) against the pool's budget,
    waiting while [capacity] tasks already wait: a producer faster than
    the workers is held back rather than piling up work. Once a task has
    failed, the tasks still waiting are dropped unrun, and [submit] queues
    nothing and raises that first failure, so that the producer stops at
    once rather than when it finishes. Raise [Invalid_argument] once the
    pool is finished or abandoned. *)

val finish : pool -> unit
(** Run every waiting task, join the workers and raise the first failure
    of any task. *)

val abandon : pool -> unit
(** Drop the waiting tasks, let those running end, and join the workers,
    raising nothing. *)
