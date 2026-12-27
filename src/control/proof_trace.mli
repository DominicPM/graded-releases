(** Structured tracing and profiling of proof automation.

    A {e recorder} watches the automation run on one domain: a nested tree
    of spans (a declaration, the methods of its proof, the engines and
    phases they run, and at the finer level every rewrite, condition and
    search event), the deterministic search steps and engine work each span
    cost, its wall time kept apart from those counts, statistics for recorded
    rewrite and reasoner rules, and the rewrite cycles seen.

    Engines report through the hooks below at their existing decision
    points. With no recorder installed on any domain a hook is one atomic
    read, so tracing costs next to nothing when it is off. A hook only
    reads: it never charges a budget, polls cancellation or changes what an
    engine does, so a traced proof takes the same steps to the same result.

    What is kept is bounded: at most [max_nodes] spans and events per
    recorder, beyond which a span counts what it left out; at most
    [max_nodes] rule-statistics entries, with at most sixteen side-condition
    failure categories per rule; at most {!max_cycles} cycles; summaries of
    terms truncated. Total step counts stay complete. The dropped count also
    includes attempts whose new rule entry would exceed its bound. *)

(** {1 Levels, spans and outcomes} *)

type level =
  | Spans  (** Declarations, methods, engines, phases and search depths. *)
  | Events  (** Also every rewrite, condition, split, congruence and search event. *)

val level_of_string : string -> level option
(** ["1"] or ["spans"], and ["2"] or ["events"]. *)

val level_name : level -> string

type kind =
  | Declaration
  | Method
  | Engine
  | Phase
  | Depth  (** One round of an iterative deepening. *)
  | Branch  (** One alternative a search tried. *)
  | Conversion  (** One run of the simplifier on a term. *)
  | Condition  (** A side condition of a conditional rewrite. *)
  | Congruence
  | Event

val kind_name : kind -> string

type outcome =
  | Running
  | Succeeded
  | Failed of string
  | Exhausted of string  (** A budget ran out inside the span. *)
  | Cancelled

(** {1 Locations} *)

type place = ..
(** Where traced work comes from.  Tracing keeps a place and hands it back
    in reports without looking inside it: the layer that knows sources adds
    a constructor for its own positions. *)

type location = { place : place; display : unit -> string }
(** A place with its short display form, such as [File.grd:12], computed
    only when a span or the live view shows it. *)

type span = {
  kind : kind;
  label : string;
  detail : unit -> string;
      (** A bounded summary, such as the goal or term, printed on first demand
          with the printer in force when the span opened. *)
  location : string;  (** The display form of its location, where one is known. *)
  start_steps : int;
  start_time : float;
  mutable steps : int;  (** Search steps charged while the span was open, children included. *)
  mutable work : int;  (** Engine work units: rule attempts and search nodes, this span alone. *)
  mutable seconds : float;
  mutable depth : int;  (** The greatest search depth reached in it. *)
  mutable children : span list;  (** Most recent first. *)
  mutable omitted : int;  (** Children not kept because of the node bound. *)
  mutable outcome : outcome;
}

(** {1 Rule statistics and cycles} *)

type origin =
  | Fact  (** A rewrite rule from a theory fact or a supplied theorem. *)
  | Assumption  (** A rewrite rule resting on a local assumption. *)
  | Procedure  (** A simplification procedure, reflexivity or a split. *)
  | Intro  (** A reasoner introduction rule. *)
  | Elim  (** A reasoner elimination or destruction rule. *)
  | Separation  (** A law or [[sep]] rule of the separation entailment method. *)
  | Weakest_precondition  (** A [[wp]] introduction for a program assertion. *)
  | Specification  (** A [[spec]] contract used with its remaining frame. *)

val origin_name : origin -> string

type rule_key = Theorem of Kernel.thm | Named of string

type rule = {
  key : rule_key;
  origin : origin;
  show : unit -> string;  (** The rule's statement, printed on demand. *)
  mutable attempts : int;
  mutable matches : int;  (** Attempts whose pattern matched. *)
  mutable successes : int;
  mutable failed_conditions : int;
  mutable condition_steps : int;  (** Steps spent discharging its side conditions. *)
  mutable growing : int;  (** Successes whose capped result size exceeds the capped redex size. *)
  mutable largest : int;  (** The largest result it produced, in term nodes, capped at 20,000. *)
  mutable reasons : (string * int) list;  (** Why its side conditions failed, counted. *)
}

type cycle_kind =
  | Loop  (** A rewrite led back to a term whose normalisation was in progress. *)
  | Growth  (** A long rewrite chain of few rules with growing terms. *)

type cycle = {
  cycle_kind : cycle_kind;
  rules : string list;  (** The rules around the cycle, in order. *)
  mutable occurrences : int;
  example : string;  (** The term the cycle returned to or grew from. *)
}

val max_cycles : int

(** {1 Reports} *)

type report = {
  root : span;
  level : level;
  rules : rule list;
  cycles : cycle list;
  recorded : int;  (** Spans and events kept. *)
  dropped : int;
      (** Spans, events and attempts without a new rule slot, left out by their bounds. *)
  hang : string list;  (** The span stack when the work was cancelled, if it was. *)
  location : location option;
}

(** {1 Hooks for engines}

    Every hook does nothing unless a recorder is installed on the calling
    domain. *)

val on : unit -> bool
(** A recorder is installed on this domain. *)

val events : unit -> bool
(** A recorder at level {!Events} is installed and still has room for events:
    worth building an event's text. *)

val span : kind -> string -> ?detail:(unit -> string) -> ?location:location -> (unit -> 'a) -> 'a
(** Run in a new span. An exception closes the span with the outcome it
    means and propagates unchanged. *)

val event : kind -> string -> (unit -> string) -> unit
(** A leaf event, kept only at level {!Events} within the node bound. *)

val steps : int -> unit
(** [steps n] records [n] search steps charged together, as [n] separate
    charges would; {!Search_control.charge} calls it. *)

val work : int -> unit
(** Engine work done in the innermost span. *)

val depth : int -> unit
(** The search in the innermost span reached this depth. *)

val classify : (exn -> outcome option) -> unit
(** Register how an exception that escapes a span ends it: budgets and
    cancellation are defined above this module. *)

(** {2 Rules} *)

val attempt : rule_key -> origin -> (unit -> string) -> fallback:(Kernel.term -> string) -> Kernel.term -> rule option
(** A rule is tried on a term, which becomes the live view's current activity,
    printed as {!print} prints it with [fallback]. [None] when
    no recorder is installed. *)

val matched : rule option -> unit

val condition_failure : string -> unit
(** Why the side condition being discharged failed: a short fixed class,
    such as ["depth limit"]. Read by the next {!conditions_failed}. *)

val conditions_failed : rule option -> steps:int -> unit
(** The rule's side conditions failed after [steps] steps. *)

val conditions_steps : rule option -> steps:int -> unit
(** The rule's side conditions held, after [steps] steps. *)

val rewritten : rule option -> show:(Kernel.term -> string) -> Kernel.term -> Kernel.term -> unit
(** The rule rewrote the redex to the result. Detects cycles against the
    rewrites whose results are being normalised. *)

val chained : fallback:(Kernel.term -> string) -> Kernel.term -> (unit -> 'a) -> 'a
(** Normalise the result of the latest rewrite of the given redex; a growing
    chain's example is printed as {!print} prints it with [fallback]. *)

val used : rule option -> unit
(** A reasoner rule applied. *)

val steps_now : unit -> int
(** The steps charged on this domain so far, while a recorder is installed. *)

(** {1 Installing recorders} *)

type request = {
  request_level : level;
  max_nodes : int;
  select : name:string -> location:location -> bool;
  deliver : report -> unit;
      (** Called on the checking domain; it must be safe to call concurrently. *)
}

val configure : request option -> unit
(** Set the process-wide request that {!declaration} consults. *)

val requested : unit -> bool
(** Whether a process-wide declaration trace is configured or this domain
    already has a recorder. Optional certificate work uses the ordinary source
    path while tracing, preserving the work measured by that trace. *)

val declaration : ?outcome:('a -> outcome) -> name:string -> location:location -> (unit -> 'a) -> 'a
(** Run a declaration's check, recorded if the configured request selects it
    and no recorder is installed on this domain already. [outcome] classifies
    returned values for checkers that return diagnostics instead of raising;
    without it a normal return is successful. Escaping exceptions retain their
    registered failure, exhaustion or cancellation classification. *)

val record : ?level:level -> ?max_nodes:int -> kind -> string -> ?location:location -> (unit -> 'a) ->
  ('a, exn * Printexc.raw_backtrace) result * report
(** Record one computation unconditionally, for the editor and research
    tools; its exception, if it raised one, is returned rather than raised.
    Another recorder already installed sees the computation as one span.
    Domain-local and global live-view ownership is removed before returning
    a report; removal itself does not allocate a filtered registry list. *)

val local : label:string -> location:location -> (unit -> 'a) -> 'a
(** A proof's own request for a trace, as the method modifier [(trace)]
    makes one: record at level {!Events} unless a recorder is installed,
    keeping the report for {!take_local}. *)

val take_local : unit -> report list
(** The reports {!local} kept on this domain since the last call, oldest first.
    Detaches the domain's roots before allocating the returned list. *)

val clear_local : unit -> unit
(** Discard local reports without copying or reversing them. After the first
    domain-state initialization this allocates nothing, so request cleanup can
    drop report/source graphs under memory pressure. No active recorder changes. *)

(** {1 The live view} *)

val watch_source : ?report:(kind -> label:string -> location:string -> seconds:float -> unit) -> bool -> unit
(** Enable the lightweight source view. It records only open declaration and
    method locations, independently of full proof profiling. The optional
    reporter runs on the checking domain after each scope returns normally,
    with the live view already restored. *)

val source_scope : kind -> string -> location:location -> (unit -> 'a) -> 'a
(** Publish a source location while the action runs, restoring the preceding
    location on success or exception. A single atomic read when disabled,
    besides the domain-local read that makes the location that of every
    {!warn} within it while warnings are collected. *)

(** {1 Warnings}

    What checking a proof tells its author although nothing failed: that
    automation took a slower route than the one expected, and why, as the
    kernel's evaluation of a search in place of its native provider, or
    that a claim states what its author is unlikely to have meant. The
    front end reports each with the diagnostic code of its concern, where
    it was given. A warning is delivered at once, so that a proof still
    running, or stopped by its deadline, has already reported it. *)

(** What a warning is about. *)
type concern =
  | Fallback  (** Automation took a slower route: [proof.fallback]. *)
  | Variable_conclusion
      (** A claim's whole conclusion is a proposition variable the claim
          generalises and no premise mentions, so that it claims every
          proposition: [proof.variable_conclusion]. *)

type warning = {
  at : location option;
      (** The location it was given at, else the innermost {!source_scope}
          open when it was given, such as the method's. *)
  concern : concern;
  message : string;
}

val collect_warnings : (warning -> unit) -> (unit -> 'a) -> 'a
(** Run an action delivering every {!warn} on this domain within it, at
    the innermost source scope open, to the given function, which must not
    raise. The collector in force before is restored on every exit. *)

val warn : ?at:location -> concern -> string -> unit
(** Warn the author of the proof running on this domain, at [at] if given,
    through the collector installed ({!collect_warnings}), and in the
    trace, as an event. With no collector installed the warning is never
    dropped: it is written as one line on the standard error, as
    [warning [proof.fallback] at LOCATION: MESSAGE], with the diagnostic
    code of its concern and the location only where [at] gives one. *)

val source_snapshot : unit -> string list
(** Open source scopes across all domains, outermost first, with elapsed time.
    Safe to call from a signal handler; no terms or rules are rendered. *)

val in_cancellation_snapshot : unit -> bool
(** Whether the current domain is rendering a best-effort cancellation snapshot.
    Search observers use this to avoid interrupting that snapshot a second time. *)

val snapshot : unit -> string list
(** Every installed recorder's open spans, outermost first, with the steps
    and time spent in each so far and the rewrite being tried: where the
    automation is now. Safe to call from any domain or a signal handler. *)

val use_printer : (Kernel.term -> string) -> unit
(** Print terms in this domain's recorder with the given printer, such as
    one with the theory's notation, from now on. *)

val print : fallback:(Kernel.term -> string) -> Kernel.term -> string
(** Print a term with the printer a summary being forced was captured with,
    or else this domain's recorder's printer, or else [fallback]. *)

val show_term : fallback:(Kernel.term -> string) -> Kernel.term -> string
(** A bounded summary of a term printed as {!print} prints it. *)

val summary : string -> string
(** Collapse white space and truncate to a bounded length, marking the cut. *)

module For_test : sig
  type installed = Recorder | Source | Deferred | Cancellation | Span | Chained
  val with_installed : (installed -> unit) -> (unit -> 'a) -> 'a
  (** Scoped internal checkpoints immediately after publishing trace ownership.
      No process-global request callback registry or protocol setting. *)

  val chain_usage : unit -> int * int
  (** Active chain frames and distinct pending redexes in the current recorder. *)
end
