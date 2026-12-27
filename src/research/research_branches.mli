(** The branch algebra of private research: pinned contexts, extended with
    checked declarations, and immutable proof branches, formulated in a
    context or as a scoped claim of another branch, advanced by experiments,
    composed with proved helpers, rendered as source, and saved as
    replayable checkpoints. Every operation returns a new value; none
    changes a source file.

    Operations that check text run under the request on the calling domain
    ({!Research_environment.active_control}). Text an operation checks is
    located, in a failure's diagnostic, in the argument it came from. *)

(** How a context was opened, which decides the theory a checkpoint of it is
    restored at. *)
type kind =
  | Foundation  (** The foundation alone, without the prelude. *)
  | Pinned of string  (** A theory of the workspace, as the loader checked it. *)
  | Combined  (** A private theory joining its imports over the prelude, even none or one. *)
  | Captured  (** A position of a live source. *)

type pin = {
  name : Graded.Theory_name.t;
  uri : string;
  digest : string;  (** The content digest of the source as it was read ({!Workspace.digest}). *)
}
(** A source a context was checked against, named by its digest rather than
    kept: what a checkpoint records, and what tells a later import that the
    source has changed since. *)

type context = {
  kind : kind;
  theory : Graded.Theory.t;
  anchor : Graded.Theory.t;  (** The theory the context was opened at, before its declarations. *)
  imports : string list;  (** The theories it opened, besides the foundation. *)
  sources : pin list;  (** The sources it was checked against. *)
  declarations : string list;  (** The declarations that extended it, in order. *)
  origin : (Graded.Source.t * int) option;  (** The live source and offset it was captured at. *)
  warnings : Graded.Diagnostic.t list;  (** Warnings about the declarations that last extended it, as source checking reports them. *)
  footprint : Research_handles.share list;
  (** Estimates of what its theory retains beyond the authority's checked
      theories, as a handle retaining it is charged: the theory it was
      opened at, which contexts combining the same checks share
      ({!Research_environment.combine}), and each extension since, by the
      facts it joined, the text it checked and the reflections it
      registered. A context extended from another shares its parts. *)
}

type branch = private {
  context : context;
  declaration : string;  (** The declaration it proves, without its proof. *)
  prepared : Graded.Theory_document.prepared option;  (** A declaration's prepared obligation. *)
  local_claim : (Graded.Proof_check.claim * string option * branch) option;
  (** A scoped claim, the handle of the branch it was forked from, unless that
      branch was restored without one, and that branch. *)
  resume : (Graded.Source.range * string) option;  (** A captured proof block, and the text that opens it. *)
  state : Graded.Proof_check.continuation;
  commands : string list;  (** The commands executed, in order. *)
  theorem : Graded.Kernel.thm option;  (** The reconstructed theorem, once proved. *)
  result : context option;  (** A proved declaration's context, extended by it. *)
  parent : string option;  (** The handle of the branch it was derived from. *)
  trace : Graded.Search_control.event list;
  profile : Graded_wire.Json.t option;  (** The structured trace and profile a [trace] request recorded. *)
  warnings : Graded.Diagnostic.t list;
  (** Warnings about the statement it was formulated with or the step that
      derived it, as checking it in source reports them, such as a name read
      as a variable although a theory that no import makes visible, or the
      workspace has not loaded with it, declares it as a constant
      ([term.hidden_constant]). *)
  lineage : Graded.Diagnostic.t list;
  (** The warnings of its statement and of every step that led to it, which
      the proof search it is given may be defeated by; an experiment on the
      branch reports them as soon as it starts ({!Research_environment.warn}). *)
}

val outcome : branch -> context
(** The context a branch's handle stands for: its result once proved,
    otherwise its own. *)

(** {1 Contexts} *)

val open_context : Research_environment.t -> ?theory:string -> ?imports:string list -> ?declarations:string -> unit -> context
(** A context at one theory of the workspace (by default the foundation), or
    one combining [imports], each opened as [open import] opens it;
    extended by [declarations]. Raises {!Tool_failure.Failed} with
    [argument.invalid] for both [theory] and [imports]. *)

val extend : Research_environment.t -> ?argument:string -> context -> string -> context
(** Check declarations as the continuation of a source file: an import among
    them joins its theory into the context before the import command itself
    opens or aliases it. A source changed since the context was opened
    refuses an import with [context.stale]. *)

val capture_live : Research_environment.t -> ?version:int -> uri:string -> line:int -> character:int -> unit ->
  int * context * branch option
(** The version of a live source as the editor numbers it, the context at a
    position of it, and the resumable proof block there, if any. A document
    not open in an editor is at version 0. With [version], the document must
    be at exactly that version, not merely no later: any other raises
    {!Tool_failure.Failed} with [source.version], naming the current one.
    Without it the capture is of the current version. After the last
    command, outside any proof, the context is the theory importers hold,
    preserving its nominal identities, even where the source was checked
    again since. A warm image without command contexts supplies only that
    final context: an interior position of it fails with
    [source.context_unavailable]. *)

(** {1 Branches} *)

val formulate : ?argument:string -> context -> string -> branch
(** A branch proving one declaration, given without its proof, in the
    context. *)

val formulate_local : ?argument:string -> ?handle:string -> branch -> string -> branch
(** A branch proving a scoped claim ([have], [show], [obtain] or
    [consider]) of an open branch, the branch of [handle]. Raises {!Tool_failure.Failed} with
    [branch.claim_limit] at the nested claim bound. *)

type step =
  | Commands of string  (** Structured proof commands. *)
  | Method of string  (** One method script, applied as [apply (...)]. *)

val experiment : parent:string -> branch -> step -> branch
(** The branch after the step, derived from the branch of handle [parent].
    Raises {!Tool_failure.Failed} with [branch.proved] for a proved branch. *)

val claim_limit : int
(** At most 128 nested scoped claims, matching the replay/checkpoint bound.
    Forking beyond it refuses with [branch.claim_limit] before checking text;
    existing branches remain usable. *)

val retained_text_bytes : branch -> int
(** Replay text retained by the branch and every ancestor it owns, including
    list-entry overhead and captured proof prefixes. Its context's
    declarations are not counted: the context's [footprint] charges
    them. This is a payload reservation, not a
    measurement of the retained kernel proof graph. Traversal polls the
    enclosing work budget; cancellation and exhaustion propagate. *)

val retained_bytes : branch -> int
(** What the branch retains of its own, beyond its context's
    [footprint] and the footprint of the result it proved: its
    {!retained_text_bytes}, its trace and profile, and an estimate of its
    proof state, by its pending goals. Polls as {!retained_text_bytes}
    does. *)

val claim_parent : branch -> (string option * branch) option
(** The branch a scoped claim was forked from, with its handle, if it has
    one. *)

type composition =
  | Show  (** Discharge the pending goal. *)
  | Have of string  (** Introduce a local fact of that name. *)

val compose : ?mode:composition -> ?parent:string -> proof:branch -> branch -> branch
(** [compose ?mode ?parent ~proof destination] uses the proved helper
    [proof] in [destination], the branch of handle [parent], if it has one: a scoped claim
    joins its checked certificate, retaining its own command, so it takes
    no [mode]; an independent declaration replays in the destination's
    lexical context, by default discharging the goal. *)

(** {1 Rendering} *)

val receipt : string -> branch -> Graded_wire.Json.t
(** A branch's handle, scope, status, goal count and, once proved, grade and
    hypothesis count. *)

val summary : ?full:bool -> string -> branch -> Graded_wire.Json.t
(** The receipt with the trace and profile; [~full:true] gives the goals,
    proof context and hypotheses instead of counts. *)

val describe_context : string -> context -> Graded_wire.Json.t
(** A context's handle, theory and counts of declarations and facts. *)

val compare : left:string * branch -> right:string * branch -> Graded_wire.Json.t
(** Whether two branches prove the same target within the same allowance,
    and how their grades compare. *)

type format = Source | Document

val materialize : ?theory:string -> format -> branch -> Graded_wire.Json.t
(** A proved branch as source with its scratch declarations, relocated into
    [theory] when given; [Document] renders a whole theory file, which needs
    a destination theory and a standalone declaration. Raises
    {!Tool_failure.Failed} with [branch.open] for an unproved branch. *)

val language : branch -> Graded.Theory.t
(** The theory a branch's proof state is checked in. *)

(** {1 Checkpoints} *)

val checkpoint : branch -> Graded_wire.Json.t
(** A replayable recipe of the branch, naming its sources by digest and its
    context's {!kind} as [kind]: ["foundation"], ["pinned"] with the theory
    as [theory], ["combined"] or ["captured"]. *)

val restore : Research_environment.t -> Graded_wire.Json.t -> branch
(** Replay a recipe against the workspace, provided each source it names is
    unchanged ([checkpoint.source_changed] otherwise), at the context its
    [kind] names. A recipe saved before kinds were recorded is read by its
    imports: one names a pinned theory, several a combination, and none the
    foundation, unless it has an [origin], which marks a capture. *)
