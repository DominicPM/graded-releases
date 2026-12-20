(** Persistent forward proof contexts. Context extensions are hypothetical;
    exporting a result reverses them through derived kernel inferences. *)
type t

val create : ?control:Search_control.t -> ?base:t -> ?values:(string * Fact_value.t list) list ->
  ?shadowable:string list -> Kernel.signature -> Tactics.goal -> t
(** Import the variables, labelled facts and allowance of an obligation. Every
    imported theorem is validated, polling [control] once per theorem.

    A [base] is the context the obligation was built from with {!goal}. When
    the obligation's assumptions still end with exactly that goal's labelled
    facts, under the same signature and allowance and within its variables,
    those facts are inherited already validated and only the assumptions in
    front of them are imported, so a nested claim costs what it adds. Scanning
    this prefix charges the active work budget and polls [control]. Otherwise
    [base] is ignored. Either way the result is a root context.

    The labels in [shadowable] are bound but not local: a fact the proof
    labels alike shadows them, as it would a theory's fact, where a
    repeated local label is refused. *)

val variables : t -> Kernel.term list

val bound : t -> World.t
(** The grade allowance every theorem and term in this context respects. *)

val parameters : t -> Kernel.term list
(** The variables introduced by {!fix} since the root context, in order,
    which the enclosing goal quantifies. Defined and obtained variables are
    local constants, and variables fixed inside a {!detach}ed block are
    unrelated to the goal; neither is a parameter. *)

val hypotheses : t -> Kernel.term list
(** The propositions the context assumes: the hypotheses of every bound
    fact, including shadowed ones. *)

val facts : t -> (string * Kernel.thm list) list
(** Visible fact bundles. Shadowed outer bundles retain their proofs under an
    empty label, so logical assumptions survive without ambiguous name lookup. *)

val find : t -> string -> Kernel.thm list option
val locally_bound : t -> string -> bool
(** Whether a name is already bound in the current lexical scope. Lookup
    charges the active work budget. *)

val current : t -> Kernel.thm list

val root : t -> t
(** The imported obligation context at the root of this extension chain. *)

val enter : t -> t
(** Enter a lexical fact scope. Bindings may shadow inherited names; duplicate
    bindings within this scope remain errors. Export restores the outer scope. *)

val detach : t -> t
(** Enter a free-standing hypothetical block: a lexical scope, as {!enter},
    whose fixed variables are fresh and unrelated to the enclosing goal, so
    they are not {!parameters}. Export generalises them as usual. *)

val detached : t -> bool
(** Whether this context lies inside a {!detach}ed block. *)

val set_current : ?control:Search_control.t -> t -> Kernel.thm list -> t
val goal : t -> Kernel.term -> Tactics.goal
(** Construct an obligation in this context; it is not a proof. *)

val fix : t -> Kernel.term -> t
(** Introduce a fresh variable. Its type and support must be permitted.
    Checking existing names charges the active work budget. *)

val assume : t -> string -> Kernel.term -> t

val note : ?control:Search_control.t -> t -> string -> Kernel.thm list -> t
(** Bind a nonempty bundle of actual proofs, checking scope and allowance.
    Duplicate names in the same context are rejected. A theorem may depend only
    on the conclusions and hypotheses of facts already bound here. Validation
    is incremental and polls [control] once per theorem. *)

val define : t -> string -> Kernel.term -> Kernel.term -> t
(** [define context label variable value] introduces a fresh variable and its
    defining equation. Export substitutes [value], never declares a constant. *)

val obtain : t -> Kernel.term -> string -> Kernel.thm -> t
(** Eliminate an existential theorem using a fresh witness. Export uses
    {!Logic.choose}; a witness cannot escape in the result or its hypotheses. *)

val obtain_many : t -> Kernel.term list -> string -> Kernel.thm -> t
(** Eliminate nested existential quantifiers together. The witnesses are fresh
    and are discharged in reverse order on export, retaining every dependency. *)

val export : control:Search_control.t -> t -> t -> Kernel.thm -> Kernel.thm
(** [export ~control inner outer theorem] requires [outer] to be an ancestor.
    Discharge assumptions, substitute definitions, eliminate witnesses and
    universally quantify fixed parameters in reverse extension order. Variable
    contexts, including empty-type dependencies, are never pruned syntactically.
    The result is validated in [outer], including nominal signature and grade. *)

val values : t -> (string * Fact_value.t list) list

val find_values : t -> string -> Fact_value.t list option
(** Find the most recent visible binding, or the current facts for [this].
    Lookup charges the active work budget. *)

val current_values : t -> Fact_value.t list
val set_current_values : ?control:Search_control.t -> t -> Fact_value.t list -> t
val note_values : ?control:Search_control.t -> t -> string -> Fact_value.t list -> t
(** Annotated counterparts of the theorem operations, with the same lexical
    scope and proof validation. [create ~values] restores annotations only for
    matching labels and actual theorems present in the imported obligation. *)
