(** Applying prepared source edits: the checks repeated under the workspace's
    commit lock, the installation of each destination and removal of each
    source, and the record by which an application is replayed. Preparing
    them is {!Research_edits}. *)

val apply : ?hint_scope:Research_edits.Hint_scope.t -> Research_environment.t -> token:string -> key:string -> Research_edits.edit -> Graded_wire.Json.t
(** Apply a standalone edit under the idempotency key, replacing its
    destination and, for a move, then removing its digest-checked source, or
    removing the digest-checked file it deletes and synchronising its
    directory; an
    edit already applied under the key is answered with its status, and a
    fresh application's receipt adds [refreshed], whether it rechecked the
    edit. Its hints are those [hint_scope] selects, as
    {!Research_edits.status} lists them.

    Before waiting for the workspace's commit lock
    ({!Research_commit.with_application}), the edit's dependencies are
    verified, reading only the files whose stamps changed since preparation,
    and the importer index is brought up to date. Under the lock the same
    checks read only the files changed meanwhile, and one scan of the root
    serves both importer guards.

    A stale edit, one whose dependency or importer closure has changed since
    its check, is checked again, as {!Research_edits.refresh} checks it, with its importers
    when they were checked before: first before waiting for the lock, unless
    another application of it is under way, so that other applications go
    on meanwhile, and then, if what that check read has changed by the time
    the lock is held, again under the lock, where no other application can
    change it before the edit is published. The edit is published only on a
    check whose every observation still holds under the lock, and adopts
    that check's {!Research_edits.verdict}; the receipt then adds [dependantsChecked] and
    the importers' report as [dependants], as preparing reports them. A
    recheck that fails refuses the application with the code and
    diagnostics preparing gives, such as [commit.breaks], having changed
    nothing, and leaves the edit stale; [commit.dependency_changed] remains
    only for a file changed by a writer outside the lock during the recheck
    under it. A recheck does not loosen the soundness criterion: a
    dependency changed in any way, however unrelated to the edit it seems,
    is checked again, since an added declaration, notation, instance or
    simplification rule can change how the edit's text elaborates. While the
    recheck holds the lock, other applications wait for it in arrival order;
    preparation, experiments and reads do not take the lock. A recheck
    spends the call's time limit as preparing does.

    The wait for the lock polls the request's control, so its time limit and cancellation
    stop it with nothing changed. An application resuming an edit that
    already changed a file guards only the files it still changes: its
    dependencies and importer closure, which other applications may have
    changed since, are not checked again. A
    destination or move source with unsaved changes in the editor is refused
    with [commit.unsaved], identifying the affected source URI or URIs in
    the error text. A service no editor is attached to asks the
    language server serving the root, if any, through
    {!Research_buffers.unsaved}, and refuses with [commit.editor] only when
    that server cannot answer. *)

val apply_batch : ?hint_scope:Research_edits.Hint_scope.t -> Research_environment.t -> token:string -> key:string -> (string * Research_edits.edit) list -> Graded_wire.Json.t
(** Apply a batch's members, each under its token, checked, refused and
    rechecked together as {!apply} is, and resumed as it is
    once any member has changed a file,
    in two phases:
    every pending destination is staged, and a file that cannot be staged
    refuses the batch with nothing replaced; then each destination is
    installed and its move source removed in order. A failure part-way,
    such as a destination or move source that changed after the checks
    under the lock ({!Research_commit.Refused}), refuses that file and
    leaves the later ones prepared, and the call
    fails with [commit.refused] (retryable), whose errors are the members'
    receipts, the earlier ones applied. The receipt of a batch applied whole
    lists the destinations replaced and sources removed, and each member's
    hints as {!apply} lists them. A fault other than a
    refusal is raised once the files already changed are recorded. *)

val replay : Research_environment.t -> token:string -> key:string -> unknown:exn -> Graded_wire.Json.t
(** The outcome of an application recorded on disk under the key for this
    token, as after a dropped connection or a restart. A key recorded for
    another token is refused with [commit.key_conflict]; a key never
    recorded raises [unknown]. Holding the commit lock, it settles the
    intent of an application interrupted before its end was recorded by the
    files' current content ({!Research_commit.recorded}): replayed as
    [applied] or [partial] when every file is applied or not applied and
    some are applied, raising [unknown] with the key freed when none is,
    and refused with [commit.indeterminate] when a file's outcome is
    unknown. *)
