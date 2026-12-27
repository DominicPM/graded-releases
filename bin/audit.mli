(** Mutation audit of a checked library: which statements ask for more than
    their proofs need.

    Each statement is rechecked against the theory state just before it, with
    one change at a time, using the same proof text. A change that still
    checks proves a stronger theorem by the same argument, so the statement
    was weaker than it could be stated. Each recheck has a budget of search
    steps, and a change that exhausts it was needed; a recheck that a
    wall-clock watchdog stops instead is reported as inconclusive. Nothing is
    edited: the audit reports a worklist, and every change it suggests is made
    and checked by hand. *)

type mode =
  | Premises
      (** Each premise of a statement is replaced, in turn, by [⊤], keeping
          its label so that [assms] and its numbering are unchanged. *)
  | Context
      (** Each class of a [fixes α : {…}] constraint is replaced, in turn, by
          the direct superclasses it extends, singly and together, and dropped
          where other classes remain. *)
  | Imports
      (** Each import that is not re-exported is deleted, in turn, and its
          theory reloaded alone under its own search allowance: one that
          still checks did not need it. A reload one of whose commands runs
          past the watchdog is reported as inconclusive. *)
  | Tags
      (** The notable-result tags of the documentation, as {!Tag_audit.run}
          reports them. *)

val run : ?against:string -> Runtime_options.t -> mode -> Graded.Theory_name.t list -> int
(** [run options mode names] loads the theories [names] and their imports,
    audits each and the theories it re-exports, transitively, so that a directory
    theory audits its directory and [Standard] the library, prints one line
    per finding on standard output, in {!Check_output.finding}'s form, as
    [File.grd:line: warning: lemma: finding] or
    [File.grd:line: warning: import X is not needed], with a [note] for one
    the watchdog left inconclusive, and returns the exit status: 0 when it
    found nothing; 1 when it found something, or when a statement's changes
    could not be made, which is reported on standard error as an [error] and
    is a defect of the audit, never a finding; but for [Tags],
    {!Tag_audit.run}'s, which [against] names the list for. That list is
    read, with {!Tag_audit.read_list}, before any theory is loaded. *)
