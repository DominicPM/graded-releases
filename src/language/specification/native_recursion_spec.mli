(** The vocabulary of a recursion model, as a [native_mapping] declaration
    writes it: the law facts it names for each role. Nothing here is checked;
    {!Native_recursion_package} checks the model's constants and laws. *)

type role =
  | Return  (** [return]: evaluating [Return value] gives exactly [value]. *)
  | Recur
      (** [recur]: evaluating [Recur input continuation] evaluates one call
          and applies the continuation to its result. *)
  | Calls
      (** [calls]: evaluating [Calls input inputs continuation] evaluates the
          first call and the ordered list of the others. *)
  | Results_nil  (** The first [results] law: no calls have no results. *)
  | Results_cons
      (** The second [results] law: the results of a call followed by others. *)
  | Settle  (** [settle]: evaluating [Settle value] gives exactly [value]. *)
  | Branch
      (** [branch]: evaluating [Branch inputs continuation] evaluates a call
          at every member of the family [inputs] and applies the
          continuation to the family of results. *)
  | Bind
      (** [bind]: evaluate the recursive input, then evaluate the computation
          produced by the continuation at that actual result. *)

val role_keyword : role -> string
(** The declaration keyword of a role: [return], [recur], [calls], [bind],
    [settle], [branch], or [results] for both results laws. *)
