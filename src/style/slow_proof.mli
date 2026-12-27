(** Slow declarations and slow theories: what a check measured, and what to do.

    Checking times every command and the method calls of its proofs
    ({!Theory_document.timing}). This module reads those measurements. A
    declaration that took long to check is reported with the evidence of where
    the time went and a remedy chosen from that evidence, not a fixed
    sentence; a theory that is slow as a whole, or has many slow
    declarations, is reported with the sections it can be split along. The
    report is advice only: it never refuses an edit, and it measures nothing
    itself. Its diagnostics, {!diagnostics}, are what the research server
    returns as hints and the editor shows. *)

(** {1 Limits} *)

type limits = {
  warn : float;  (** Seconds from which a declaration is slow. *)
  strong : float;  (** Seconds from which it is very slow; at least [warn]. *)
  theory : float;  (** Seconds of checking from which a theory is slow as a whole. *)
  many : int;  (** How many slow declarations make a theory worth splitting. *)
}

val default_limits : limits
(** Five seconds to warn, thirty to warn strongly, sixty for a whole theory, and
    five slow declarations. *)

val limits_of : lookup:(string -> string option) -> limits
(** The default limits, with [GRADED_SLOW_PROOF_WARN_SECONDS],
    [GRADED_SLOW_PROOF_STRONG_SECONDS] and [GRADED_SLOW_THEORY_SECONDS]
    read through [lookup] as positive numbers of seconds, and
    [GRADED_SLOW_THEORY_DECLARATIONS] as a positive count. A value that is
    not one is ignored, so that a misconfigured server still checks: advice
    never fails a check. A strong limit below the warning limit is raised
    to it. *)

val limits : unit -> limits
(** {!limits_of} the process environment. *)

(** {1 Measurements} *)

type kind =
  | Heading of Theory_syntax.section_level * string
      (** A [section], [subsection] or [subsubsection], with its title. *)
  | Other  (** Every other command. *)

type command = {
  kind : kind;
  range : Source.range;
  seconds : float;  (** Zero for a command no check here ran. *)
  calls : Proof_method.timed_calls;
  methods : string list;
  (** The methods its proofs called and the engines they entered, as
      {!Theory_document.timing.methods} names them. *)
}
(** One command of a checked theory, with what checking it cost. *)

val commands : Theory_syntax.t -> Theory_document.result list -> command list
(** The commands of a document that have results, in order, each with its
    result's timing. *)

(** {1 Reports} *)

type severity =
  | Slow  (** At least the warning limit. *)
  | Very_slow  (** At least the strong limit. *)

type advice =
  | Closing_call of { call : Proof_method.timed_call; share : float }
      (** One method call took [share] (at least 70%) of the declaration's
          time: split the goal around it, cite fewer facts, or prove helper
          lemmas. *)
  | Spread of { slowest : Proof_method.timed_call; share : float; calls : int }
      (** The time is spread over [calls] method calls, the slowest taking
          [share]: extract the slow steps into helper lemmas. *)
  | Outside_methods of { methods : float }
      (** Only [methods] seconds were in method calls, under 30% of the
          declaration: the time went into reading the statement, a
          definition's package, or reconstructing proofs. *)

val advice_code : advice -> string
(** [closing_call], [spread] or [outside_methods]. *)

type declaration = {
  range : Source.range;  (** The declaration, from its first word to its end. *)
  line : int;  (** Its first line, from one. *)
  heading : string;  (** Its first line, truncated. *)
  seconds : float;
  share : float;  (** Of the theory's total, between zero and one. *)
  severity : severity;
  advice : advice;
  methods : string list;  (** As its command's {!command.methods}. *)
}

type section = { title : string; first_line : int; last_line : int; seconds : float }
(** A stretch of the theory between headings, lines counted from one. *)

type theory = {
  slow : int;  (** The declarations at least [warn]. *)
  sections : section list;  (** In source order; those taking no time are left out. *)
  headed : bool;  (** Whether the theory has headings to split along. *)
}

type report = {
  total : float;  (** Seconds spent checking the theory's commands. *)
  declarations : declaration list;  (** The slow ones, slowest first. *)
  theory : theory option;
      (** Set when the theory as a whole is slow ([theory]) or has
          [many] slow declarations. *)
}

val analyse : limits -> command list -> report
(** Judge the commands against the limits. Pure: no clock and no I/O. *)

val of_checked : ?limits:limits -> Theory_document.checked -> report
(** {!analyse} of {!commands}, with the limits of the environment by default. *)

val of_prefix : ?limits:limits -> Theory_document.prefix -> report
(** The same for the commands checked before a failure. *)

(** {1 Diagnostics} *)

val declaration_message : report -> declaration -> string
(** The message of a declaration's hint: its seconds and share of the
    theory's total, the methods its proofs called and the engines they
    entered, where the time went, and what to do. *)

val theory_message : limits -> report -> theory -> string
(** The message of a theory's hint: its total, why it is slow, and the
    sections to split it along with their seconds. *)

val diagnostics : ?limits:limits -> Source.t -> report -> Diagnostic.t list
(** A [performance.slow_proof] hint at the first line of each slow
    declaration, relating the slowest call, and a [performance.slow_theory]
    hint at the theory's first line, in source order. A slow declaration is
    information, and a very slow one a warning; neither is an error, and
    {!Diagnostic.presentation} shows them among an edit's hints. *)
