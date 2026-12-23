(** The refusal to publish: an input that is missing, changed, malformed or
    unsafe to publish, or a tool that publication needs and cannot run.

    It is distinct from [Failure], which any library may raise for reasons
    that have nothing to do with publication, so that a handler of this
    exception catches exactly the refusals the presentation layer makes and
    no fault of Graded itself. *)

exception Failed of string
(** Publication cannot proceed. The message names the input, path or tool at
    fault and says what is wrong with it. *)

val fail : string -> 'a
(** [fail message] raises {!Failed}. *)
