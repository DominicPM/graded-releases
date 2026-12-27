(** Shared diagnostics for batch checking and editor clients. No diagnostic
    can establish a theorem or certify a declaration. *)
type severity = Error | Warning | Information

type phase = Lexing | Parsing | Elaboration | Declaration | Proof | Extension | Internal

type related = { range : Source.range; message : string }

type edit = { range : Source.range; replacement : string }

type suggestion = { title : string; edits : edit list }

(** Rendered proof obligations for clients, including unfinished proofs.
    These values are observations and carry no logical authority. *)
type goal = {
  variables : (string * string) list;
  assumptions : (string * string) list;
  conclusion : string;
  grade : string;
}

type detail =
  | Expected_actual of { expected : string; actual : string }
  | Candidates of (string * Source.range option) list
      (** Declarations a name could have meant, with where each is declared. *)
  | Goals of string list
  | Proof_state of goal list
  | Explanation of string

(** What a diagnostic reports, by the stable name clients see. {!code_name}
    gives the name; a code added here breaks every exhaustive consumer. *)
type code =
  | Check_timeout
  | Datatype_non_regular
      (** A recursive occurrence of a type being declared at arguments other
          than its declared parameters, as [seq (α × α)] in a declaration of
          [seq α]: a non-regular datatype, which needs polymorphic recursion
          and is not supported. *)
  | Declaration_failed
  | Declaration_resource
  | Declaration_unavailable
  | Document_encoding
  | Document_open
  | Document_size
  | Document_sync
  | Documentation_ambiguous
  | Documentation_asset
  | Documentation_bodies
  | Documentation_diagram
  | Documentation_link
  | Documentation_member
  | Documentation_missing
  | Documentation_tag
  | Documentation_tex
  | Documentation_unattached
  | Documentation_unnecessary_allow
  | Elaboration_ambiguous
  | Elaboration_application
  | Elaboration_dictionary
  | Elaboration_failed
  | Elaboration_type
  | Elaboration_unknown
  | Extension_antiquotation
  | Extension_compile
  | Extension_declaration
  | Extension_execution
  | Extension_host_required
  | Extension_reserved
  | Extension_start
  | Extension_warning
  | Fact_unknown
  | Import_conflict
  | Import_boundary
  | Import_cycle
  | Import_name
  | Import_reserved
  | Import_resource
  | Import_source
  | Import_unused_alias
      (** A hint that an import binds an alias the theory never uses. *)
  | Instance_missing_superclass
  | Internal_exception
  | Lex_antiquotation
  | Lex_backtick
  | Lex_character
  | Lex_documentation
  | Lex_escape
  | Lex_invisible
  | Lex_nesting
  | Lex_numeral
  | Lex_ocaml
  | Lex_precomposed
  | Lex_tokens
  | Lex_unterminated
  | Locale_declaration
  | Locale_unknown
  | Name_shorter
  | Notation_available
  | Notation_invalid
  | Notation_unused
  | Parse_ambiguity
  | Parse_associativity
  | Parse_capture
  | Parse_claimed_letter
  | Parse_cyclic
  | Parse_expected
  | Parse_greek_term_variable
  | Parse_input
  | Parse_numeral
  | Parse_placeholder
  | Parse_resource
  | Parse_section
  | Parse_translation
  | Performance_slow_proof
      (** Information or a warning that a declaration took long to check,
          with the evidence of where the time went and what to do about it;
          never raised by the checker, which only measures. *)
  | Performance_slow_theory
      (** Information or a warning that a theory as a whole takes long to
          check, naming the sections it can be split along. *)
  | Pragma_member
  | Pragma_syntax
  | Pragma_unknown
  | Proof_ambiguous
  | Proof_argument
  | Proof_duplicate_fact
  | Proof_fact_syntax
  | Proof_fact_transformation
  | Proof_failed
  | Proof_fallback
      (** A warning that automation took a slower route than the one expected,
          such as the kernel's evaluation of a search whose native provider
          proposed no certificate the checker accepts. *)
  | Proof_fix_type
  | Proof_incomplete
  | Proof_macro_literal
  | Proof_method
  | Proof_missing_qed
  | Proof_no_goal
  | Proof_notepad
  | Proof_obtain_type
  | Proof_resource
  | Proof_resume
  | Proof_statement
  | Proof_structured
  | Proof_syntax
  | Proof_trace
  | Proof_unknown_method
  | Proof_unreached_method
  | Proof_variable_conclusion
      (** A warning that a claim's whole conclusion is a proposition variable
          the claim generalises and none of its premises mentions, as
          [False] is where it names no constant: the claim then claims every
          proposition, which is seldom meant. *)
  | Recursion_unnecessary_termination
  | Reflection_context
  | Reflection_equations
  | Reflection_fact
  | Reflection_fact_arity
  | Reflection_interface
  | Reflection_oracle
  | Reflection_source
  | Research_finalise
  | Research_no_claim
  | Research_no_obligation
  | Statement_excess_grade
  | Statement_redundant_grade
  | Statement_unused_premise
  | Style_advice
  | Syntax_redundant_parentheses
  | Term_hidden_constant
  | Term_locale_name
  | Term_resembles_constant
  | Theory_missing_end
  | Theory_syntax
  | Type_hidden_type
  | Type_resembles_name
  | Workspace_name
  | Named of string
      (** A code supplied at run time: a resource exhaustion, or an extension's
          own error code. *)

type t = {
  code : code;
  severity : severity;
  phase : phase;
  primary : Source.range;
  message : string;
  related : related list;
  details : detail list;
  suggestions : suggestion list;
  causes : t list;
  exhausted : bool;
      (** Checking ran out of a resource budget before it could decide the
          input. Another budget or schedule may decide it, so the failure is
          not a verdict on the input and is never retained as one. *)
}

val code_name : code -> string
(** The stable name of a code, as clients and stored diagnostics see it. *)

(** How a client presents a warning of a code. *)
type presentation =
  | Advice  (** About text that is needed but could be written otherwise: a hint. *)
  | Unnecessary  (** About text nothing needs: a hint, its range faded. *)
  | Performance
      (** About the cost of checking, not the text: shown with its severity,
          among an edit's hints, and never refusing it. *)
  | Plain  (** As its severity says. *)

val presentation : code -> presentation
(** The presentation of a code: {!Advice} for [name.shorter],
    [notation.available], [style.advice] and
    [syntax.redundant_parentheses], {!Unnecessary} for
    [import.unused_alias], [proof.unreached_method] and
    [statement.unused_premise], {!Performance} for [performance.slow_proof]
    and [performance.slow_theory], and {!Plain} for every other. Editors and
    research receipts both follow it. *)

val code_of_name : string -> code
(** The code with that stable name: a constructor's if it names one, and
    otherwise {!Named}. *)

val error : code:code -> phase:phase -> Source.range -> string -> t

val exhaustion : code:code -> phase:phase -> Source.range -> string -> t
(** An error for a resource budget that ran out: [exhausted] is set. *)

val warning : code:code -> phase:phase -> Source.range -> string -> t
(** A warning never prevents checking; the checked result stands. *)

val information : code:code -> phase:phase -> Source.range -> string -> t
(** A hint, as {!warning} but of {!Information} severity: advice about text
    that is correct as written, which an editor shows without a warning's
    emphasis. *)

val internal_exception : Source.range -> exn -> t
(** The error for an exception that escaped the checking of the command or
    theory at the range: a defect of Graded rather than of the source, with
    code {!Internal_exception}, in the {!Internal} phase. Containing it there
    fails only that command, and so that theory and its importers. *)

val map_ranges : (Source.range -> Source.range) -> t -> t
(** Relocate the primary range, related locations, suggested edits and causes. *)

val equal : t -> t -> bool
(** Structural equality of diagnostics, with every range compared by
    {!Source.equal_range}: its cost is that of the diagnostics' own fields,
    never that of the source snapshots their ranges point into, which
    polymorphic equality would walk in full for every range. *)

exception Rejected of t
(** Rejected input, reported where it was found. Code beneath a source
    boundary raises it when it knows a more precise location or structure
    than the message of another refusal ({!Refusal}) can carry. *)

val protect : code:code -> phase:phase -> Source.range -> (unit -> 'a) -> ('a, t) result
(** Annotate expected errors at a known source boundary. By convention code
    beneath a declaration reports rejected input by raising {!Rejected},
    which is returned unchanged, or another refusal, {!Refusal.Refused}, whose message becomes a diagnostic at
    the boundary. Other exceptions, [Invalid_argument] among them, are
    defects rather than rejected input: they propagate, as does
    cancellation, and are not disguised as ordinary input errors. *)

val pp : ?uri:(string -> string) -> Format.formatter -> t -> unit
(** Render the stable plain-text diagnostic format used by logs and tests.
    Lines and columns are one-based, and a column counts code points, as a
    terminal shows them, rather than an editor's UTF-16 code units. *)

val pp_pretty : ?uri:(string -> string) -> ?color:bool -> Format.formatter -> t -> unit
(** Render a CLI source frame with the affected line and caret. [uri]
    rewrites source URIs for display. [color] enables ANSI severity and
    location styling; it is off by default. *)

val to_string : t -> string
