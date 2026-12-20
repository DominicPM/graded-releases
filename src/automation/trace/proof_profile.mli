(** Profiles and readable reports from {!Proof_trace} recordings.

    A profile says where a proof step's search steps and time went: per
    method, engine, phase and search depth; per rewrite and reasoner rule,
    with the rules tried most and those that cycled; the most expensive and
    deepest search branches; and, when a budget ran out or the work was
    cancelled, the path and rules that consumed it and the span stack at
    the time. Every rendering is bounded, with truncation marked. *)

type names = Kernel.thm -> string option
(** The fact a rule's theorem was made from, where one is known. *)

val no_names : names

val names : (string * Kernel.thm list) list -> names
(** Name rules after the facts that make them, as the simplifier reads a
    fact: [names facts] is built on its first use. *)

type aggregate = { kind : Proof_trace.kind; label : string; calls : int; steps : int; seconds : float }
(** One method, engine, phase or depth: how often it ran and the steps and
    time of its outermost runs, so recursion is not counted twice. *)

val aggregates : Proof_trace.report -> aggregate list
(** Most steps first. *)

val hot_path : Proof_trace.span -> Proof_trace.span list
(** From the span down through the child that cost the most steps each time. *)

val exhausted : Proof_trace.report -> Proof_trace.span option
(** The outermost span a budget ran out in, if one did. *)

val text : ?names:names -> ?tree:bool -> ?max_lines:int -> Proof_trace.report -> string
(** A readable report: the headline, where the steps went, the rules, the
    cycles, the budget, the searches and the hang snapshot. With [tree]
    (default false), also the span tree in execution order. At most
    [max_lines] lines (default 200); a cut is marked. *)

val headline : Proof_trace.report -> string
(** One line: what was recorded, its outcome, steps and time. *)

val json : ?names:names -> Proof_trace.report -> Graded_wire.Json.t
(** The report as structured data: headline fields, the span tree (at most
    40 levels and 64 children a span, with omissions counted), the
    aggregates, the top rules, the cycles, the budget and the hang
    snapshot. *)
