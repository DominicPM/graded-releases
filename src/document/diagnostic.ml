(** Diagnostics retain source snapshots rather than mutable editor offsets. *)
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
  | Goals of string list
  | Proof_state of goal list
  | Explanation of string

(** What a diagnostic reports, by the stable name clients see. {!code_name}
    gives the name; a code added here breaks every exhaustive consumer. *)
type code =
  | Check_timeout
  | Datatype_non_regular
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
  | Performance_slow_theory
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

type presentation = Advice | Unnecessary | Performance | Plain

let presentation = function[@warning "-4"]
  | Name_shorter | Notation_available | Style_advice | Syntax_redundant_parentheses -> Advice
  | Import_unused_alias | Proof_unreached_method | Statement_unused_premise -> Unnecessary
  | Performance_slow_proof | Performance_slow_theory -> Performance
  | _ -> Plain

let code_name = function
  | Check_timeout -> "check.timeout"
  | Datatype_non_regular -> "datatype.non_regular"
  | Declaration_failed -> "declaration.failed"
  | Declaration_resource -> "declaration.resource"
  | Declaration_unavailable -> "declaration.unavailable"
  | Document_encoding -> "document.encoding"
  | Document_open -> "document.open"
  | Document_size -> "document.size"
  | Document_sync -> "document.sync"
  | Documentation_ambiguous -> "documentation.ambiguous"
  | Documentation_asset -> "documentation.asset"
  | Documentation_bodies -> "documentation.bodies"
  | Documentation_diagram -> "documentation.diagram"
  | Documentation_link -> "documentation.link"
  | Documentation_member -> "documentation.member"
  | Documentation_missing -> "documentation.missing"
  | Documentation_tag -> "documentation.tag"
  | Documentation_tex -> "documentation.tex"
  | Documentation_unattached -> "documentation.unattached"
  | Documentation_unnecessary_allow -> "documentation.unnecessary_allow"
  | Elaboration_ambiguous -> "elaboration.ambiguous"
  | Elaboration_application -> "elaboration.application"
  | Elaboration_dictionary -> "elaboration.dictionary"
  | Elaboration_failed -> "elaboration.failed"
  | Elaboration_type -> "elaboration.type"
  | Elaboration_unknown -> "elaboration.unknown"
  | Extension_antiquotation -> "extension.antiquotation"
  | Extension_compile -> "extension.compile"
  | Extension_declaration -> "extension.declaration"
  | Extension_execution -> "extension.execution"
  | Extension_host_required -> "extension.host_required"
  | Extension_reserved -> "extension.reserved"
  | Extension_start -> "extension.start"
  | Extension_warning -> "extension.warning"
  | Fact_unknown -> "fact.unknown"
  | Import_conflict -> "import.conflict"
  | Import_boundary -> "import.boundary"
  | Import_cycle -> "import.cycle"
  | Import_name -> "import.name"
  | Import_reserved -> "import.reserved"
  | Import_resource -> "import.resource"
  | Import_source -> "import.source"
  | Import_unused_alias -> "import.unused_alias"
  | Instance_missing_superclass -> "instance.missing_superclass"
  | Internal_exception -> "internal.exception"
  | Lex_antiquotation -> "lex.antiquotation"
  | Lex_backtick -> "lex.backtick"
  | Lex_character -> "lex.character"
  | Lex_documentation -> "lex.documentation"
  | Lex_escape -> "lex.escape"
  | Lex_invisible -> "lex.invisible"
  | Lex_nesting -> "lex.nesting"
  | Lex_numeral -> "lex.numeral"
  | Lex_ocaml -> "lex.ocaml"
  | Lex_precomposed -> "lex.precomposed"
  | Lex_tokens -> "lex.tokens"
  | Lex_unterminated -> "lex.unterminated"
  | Locale_declaration -> "locale.declaration"
  | Locale_unknown -> "locale.unknown"
  | Name_shorter -> "name.shorter"
  | Notation_available -> "notation.available"
  | Notation_invalid -> "notation.invalid"
  | Notation_unused -> "notation.unused"
  | Parse_ambiguity -> "parse.ambiguity"
  | Parse_associativity -> "parse.associativity"
  | Parse_capture -> "parse.capture"
  | Parse_claimed_letter -> "parse.claimed_letter"
  | Parse_cyclic -> "parse.cyclic"
  | Parse_expected -> "parse.expected"
  | Parse_greek_term_variable -> "parse.greek_term_variable"
  | Parse_input -> "parse.input"
  | Parse_numeral -> "parse.numeral"
  | Parse_placeholder -> "parse.placeholder"
  | Parse_resource -> "parse.resource"
  | Parse_section -> "parse.section"
  | Parse_translation -> "parse.translation"
  | Performance_slow_proof -> "performance.slow_proof"
  | Performance_slow_theory -> "performance.slow_theory"
  | Pragma_member -> "pragma.member"
  | Pragma_syntax -> "pragma.syntax"
  | Pragma_unknown -> "pragma.unknown"
  | Proof_ambiguous -> "proof.ambiguous"
  | Proof_argument -> "proof.argument"
  | Proof_duplicate_fact -> "proof.duplicate_fact"
  | Proof_fact_syntax -> "proof.fact_syntax"
  | Proof_fact_transformation -> "proof.fact_transformation"
  | Proof_failed -> "proof.failed"
  | Proof_fallback -> "proof.fallback"
  | Proof_fix_type -> "proof.fix_type"
  | Proof_incomplete -> "proof.incomplete"
  | Proof_macro_literal -> "proof.macro_literal"
  | Proof_method -> "proof.method"
  | Proof_missing_qed -> "proof.missing_qed"
  | Proof_no_goal -> "proof.no_goal"
  | Proof_notepad -> "proof.notepad"
  | Proof_obtain_type -> "proof.obtain_type"
  | Proof_resource -> "proof.resource"
  | Proof_resume -> "proof.resume"
  | Proof_statement -> "proof.statement"
  | Proof_structured -> "proof.structured"
  | Proof_syntax -> "proof.syntax"
  | Proof_trace -> "proof.trace"
  | Proof_unknown_method -> "proof.unknown_method"
  | Proof_unreached_method -> "proof.unreached_method"
  | Proof_variable_conclusion -> "proof.variable_conclusion"
  | Recursion_unnecessary_termination -> "recursion.unnecessary_termination"
  | Reflection_context -> "reflection.context"
  | Reflection_equations -> "reflection.equations"
  | Reflection_fact -> "reflection.fact"
  | Reflection_fact_arity -> "reflection.fact_arity"
  | Reflection_interface -> "reflection.interface"
  | Reflection_oracle -> "reflection.oracle"
  | Reflection_source -> "reflection.source"
  | Research_finalise -> "research.finalise"
  | Research_no_claim -> "research.no_claim"
  | Research_no_obligation -> "research.no_obligation"
  | Statement_excess_grade -> "statement.excess_grade"
  | Statement_redundant_grade -> "statement.redundant_grade"
  | Statement_unused_premise -> "statement.unused_premise"
  | Style_advice -> "style.advice"
  | Syntax_redundant_parentheses -> "syntax.redundant_parentheses"
  | Term_hidden_constant -> "term.hidden_constant"
  | Term_locale_name -> "term.locale_name"
  | Term_resembles_constant -> "term.resembles_constant"
  | Theory_missing_end -> "theory.missing_end"
  | Theory_syntax -> "theory.syntax"
  | Type_hidden_type -> "type.hidden_type"
  | Type_resembles_name -> "type.resembles_name"
  | Workspace_name -> "workspace.name"
  | Named name -> name

(** Every code named by a constructor; a name read back that is none of
    these remains {!Named}. *)
let named_codes = [
  Check_timeout;
  Datatype_non_regular;
  Declaration_failed;
  Declaration_resource;
  Declaration_unavailable;
  Document_encoding;
  Document_open;
  Document_size;
  Document_sync;
  Documentation_ambiguous;
  Documentation_asset;
  Documentation_bodies;
  Documentation_diagram;
  Documentation_link;
  Documentation_member;
  Documentation_missing;
  Documentation_tag;
  Documentation_tex;
  Documentation_unattached;
  Documentation_unnecessary_allow;
  Elaboration_ambiguous;
  Elaboration_application;
  Elaboration_dictionary;
  Elaboration_failed;
  Elaboration_type;
  Elaboration_unknown;
  Extension_antiquotation;
  Extension_compile;
  Extension_declaration;
  Extension_execution;
  Extension_host_required;
  Extension_reserved;
  Extension_start;
  Extension_warning;
  Fact_unknown;
  Import_conflict;
  Import_boundary;
  Import_cycle;
  Import_name;
  Import_reserved;
  Import_resource;
  Import_source;
  Import_unused_alias;
  Instance_missing_superclass;
  Internal_exception;
  Lex_antiquotation;
  Lex_backtick;
  Lex_character;
  Lex_documentation;
  Lex_escape;
  Lex_invisible;
  Lex_nesting;
  Lex_numeral;
  Lex_ocaml;
  Lex_precomposed;
  Lex_tokens;
  Lex_unterminated;
  Locale_declaration;
  Locale_unknown;
  Name_shorter;
  Notation_available;
  Notation_invalid;
  Notation_unused;
  Parse_ambiguity;
  Parse_associativity;
  Parse_capture;
  Parse_claimed_letter;
  Parse_cyclic;
  Parse_expected;
  Parse_greek_term_variable;
  Parse_input;
  Parse_numeral;
  Parse_placeholder;
  Parse_resource;
  Parse_section;
  Parse_translation;
  Performance_slow_proof;
  Performance_slow_theory;
  Pragma_member;
  Pragma_syntax;
  Pragma_unknown;
  Proof_ambiguous;
  Proof_argument;
  Proof_duplicate_fact;
  Proof_fact_syntax;
  Proof_fact_transformation;
  Proof_failed;
  Proof_fallback;
  Proof_fix_type;
  Proof_incomplete;
  Proof_macro_literal;
  Proof_method;
  Proof_missing_qed;
  Proof_no_goal;
  Proof_notepad;
  Proof_obtain_type;
  Proof_resource;
  Proof_resume;
  Proof_statement;
  Proof_structured;
  Proof_syntax;
  Proof_trace;
  Proof_unknown_method;
  Proof_unreached_method;
  Proof_variable_conclusion;
  Recursion_unnecessary_termination;
  Reflection_context;
  Reflection_equations;
  Reflection_fact;
  Reflection_fact_arity;
  Reflection_interface;
  Reflection_oracle;
  Reflection_source;
  Research_finalise;
  Research_no_claim;
  Research_no_obligation;
  Statement_excess_grade;
  Statement_redundant_grade;
  Statement_unused_premise;
  Style_advice;
  Syntax_redundant_parentheses;
  Term_hidden_constant;
  Term_locale_name;
  Term_resembles_constant;
  Theory_missing_end;
  Theory_syntax;
  Type_hidden_type;
  Type_resembles_name;
  Workspace_name;
]

let code_table =
  let table = Hashtbl.create 256 in
  List.iter (fun code -> Hashtbl.replace table (code_name code) code) named_codes;
  table

let code_of_name name = match Hashtbl.find_opt code_table name with
  | Some code -> code
  | None -> Named name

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
}

let error ~code ~phase primary message =
  let message = if String.length message <= 8192 then message else
      Text.truncate ~bytes:8192 message ^ "\n[diagnostic message truncated]" in
  { code; severity = Error; phase; primary; message; related = [];
    details = []; suggestions = []; causes = []; exhausted = false }

let exhaustion ~code ~phase primary message = {(error ~code ~phase primary message) with exhausted = true}

let warning ~code ~phase primary message = {(error ~code ~phase primary message) with severity = Warning}

let information ~code ~phase primary message = {(error ~code ~phase primary message) with severity = Information}

let internal_exception primary exn =
  error ~code:Internal_exception ~phase:Internal primary
    ("Graded failed internally while checking this: " ^ Internal_error.describe exn
     ^ ". This is a defect of the checker, not of the source; please report it.")

let rec map_ranges f diagnostic =
  {diagnostic with primary = f diagnostic.primary;
                   related = List.map (fun (related : related) -> {related with range = f related.range}) diagnostic.related;
                   suggestions = List.map (fun suggestion -> {suggestion with edits = List.map (fun (edit : edit) ->
                       {edit with range = f edit.range}) suggestion.edits}) diagnostic.suggestions;
                   causes = List.map (map_ranges f) diagnostic.causes}

let equal_detail left right =
  match left, right with
  | Candidates left, Candidates right ->
      List.equal (fun (name, range) (name', range') ->
          String.equal name name' && Option.equal Source.equal_range range range') left right
  | Expected_actual left, Expected_actual right -> String.equal left.expected right.expected && String.equal left.actual right.actual
  | Goals left, Goals right -> List.equal String.equal left right
  | Proof_state left, Proof_state right -> left = right
  | Explanation left, Explanation right -> String.equal left right
  | (Expected_actual _ | Candidates _ | Goals _ | Proof_state _ | Explanation _), _ -> false

let rec equal left right =
  left == right
  || left.code = right.code && left.severity = right.severity && left.phase = right.phase
     && left.exhausted = right.exhausted
     && Source.equal_range left.primary right.primary && String.equal left.message right.message
     && List.equal (fun (left : related) (right : related) ->
         Source.equal_range left.range right.range && String.equal left.message right.message) left.related right.related
     && List.equal equal_detail left.details right.details
     && List.equal (fun left right ->
         String.equal left.title right.title
         && List.equal (fun (left : edit) (right : edit) ->
             Source.equal_range left.range right.range && String.equal left.replacement right.replacement)
           left.edits right.edits) left.suggestions right.suggestions
     && List.equal equal left.causes right.causes

exception Rejected of t

let protect ~code ~phase range f =
  try Ok (f ()) with
  | Rejected diagnostic -> Error diagnostic
  | Refusal.Refused {reason = message; _} -> Error (error ~code ~phase range message)

(** The zero-based line and column of a byte offset as a terminal shows
    them: the column counts code points, where an editor's counts UTF-16
    code units. *)
let terminal_position source byte =
  let line = (Source.position source byte).line in
  let first = Source.offset source {line; character = 0} in
  let stop = min byte (first + String.length (Source.line source line)) in
  let text = Source.text source in
  let rec count index columns =
    if index >= stop then columns
    else count (index + Uchar.utf_decode_length (String.get_utf_8_uchar text index)) (columns + 1) in
  line, count first 0

(** The columns a terminal draws the bytes [first] to [stop] of [text] in:
    one for each code point but a combining mark, which it draws over the
    character before it, as the bar of [x̄]. *)
let drawn_columns text first stop =
  let rec count index columns =
    if index >= stop then columns
    else count (index + Uchar.utf_decode_length (String.get_utf_8_uchar text index))
        (if Ident.mark text index > 0 then columns else columns + 1) in
  count first 0

let location uri fmt (range : Source.range) =
  let line, column = terminal_position range.source range.start in
  Format.fprintf fmt "%s:%d:%d" (uri (Source.uri range.source)) (line + 1) (column + 1)

let rec pp_pretty ?(uri = Fun.id) ?(color = false) fmt diagnostic =
  let paint code text = if color then "\027[" ^ code ^ "m" ^ text ^ "\027[0m" else text in
  let severity = match diagnostic.severity with Error -> "error", "31" | Warning -> "warning", "33" | Information -> "note", "36" in
  let label, tint = severity in
  let location = location uri in
  let line = (Source.position diagnostic.primary.source diagnostic.primary.start).line in
  Format.fprintf fmt "%s%s: %s@\n" (paint tint label) (paint "2" ("[" ^ code_name diagnostic.code ^ "]")) diagnostic.message;
  Format.fprintf fmt "  %s %a@\n" (paint "36" "-->") location diagnostic.primary;
  let excerpt = Source.line diagnostic.primary.source line in
  let text = Source.text diagnostic.primary.source in
  let line_start = Source.offset diagnostic.primary.source {line; character = 0} in
  let line_stop = line_start + String.length excerpt in
  let number = string_of_int (line + 1) in
  let gutter = String.make (String.length number) ' ' in
  Format.fprintf fmt " %s %s@\n" gutter (paint "2" "|");
  Format.fprintf fmt " %s %s %s@\n" (paint "2" number) (paint "2" "|") excerpt;
  (* The carets sit under the text drawn, so they count the columns it is
     drawn in, which a combining mark adds none to. *)
  let start = min diagnostic.primary.start line_stop in
  let indent = drawn_columns text line_start start in
  let width = max 1 (drawn_columns text start (min diagnostic.primary.stop line_stop)) in
  Format.fprintf fmt " %s %s %s%s@\n" gutter (paint "2" "|")
    (String.make indent ' ') (paint tint (String.make (min width 200) '^'));
  List.iter (fun (item : related) ->
      Format.fprintf fmt "  %a: %s@\n" location item.range item.message) diagnostic.related;
  List.iter (function
      | Expected_actual { expected; actual } ->
          Format.fprintf fmt "  Expected: %s@\n  Actual: %s@\n" expected actual
      | Candidates candidates -> List.iter (fun (name, where) ->
          match where with
          | None -> Format.fprintf fmt "  Candidate: %s@\n" name
          | Some range -> Format.fprintf fmt "  Candidate: %s (%a)@\n" name location range) candidates
      | Goals goals -> List.iteri (fun i goal -> Format.fprintf fmt "  Goal %d: %s@\n" (i + 1) goal) goals
      | Proof_state goals -> List.iteri (fun i goal ->
          List.iter (fun (name, ty) -> Format.fprintf fmt "  %s : %s@\n" name ty) goal.variables;
          List.iter (fun (name, proposition) -> Format.fprintf fmt "  %s : %s@\n" name proposition) goal.assumptions;
          Format.fprintf fmt "  Goal %d: %s [%s]@\n" (i + 1) goal.conclusion goal.grade) goals
      | Explanation text -> Format.fprintf fmt "  %s@\n" text) diagnostic.details;
  (* Each cause is rendered in full, indented beneath the diagnostic it explains. *)
  List.iter (fun cause ->
      let lines = String.split_on_char '\n' (String.trim (Format.asprintf "%a" (pp_pretty ~uri ~color) cause)) in
      List.iteri (fun index line ->
          Format.fprintf fmt "  %s%s@\n" (if index = 0 then "Caused by: " else "") line) lines)
    diagnostic.causes

let rec pp ?(uri = Fun.id) fmt diagnostic =
  let location = location uri in
  let p = Source.position diagnostic.primary.source diagnostic.primary.start in
  Format.fprintf fmt "%a: %s [%s]@\n" location diagnostic.primary diagnostic.message (code_name diagnostic.code);
  let excerpt = Source.line diagnostic.primary.source p.line in
  if String.trim excerpt <> "" then Format.fprintf fmt "  %s@\n" excerpt;
  List.iter (fun (item : related) ->
      Format.fprintf fmt "  %a: %s@\n" location item.range item.message) diagnostic.related;
  List.iter (function
      | Expected_actual { expected; actual } ->
          Format.fprintf fmt "  Expected: %s@\n  Actual: %s@\n" expected actual
      | Candidates candidates -> List.iter (fun (name, where) ->
          match where with
          | None -> Format.fprintf fmt "  Candidate: %s@\n" name
          | Some range -> Format.fprintf fmt "  Candidate: %s (%a)@\n" name location range) candidates
      | Goals goals -> List.iteri (fun i goal -> Format.fprintf fmt "  Goal %d: %s@\n" (i + 1) goal) goals
      | Proof_state goals -> List.iteri (fun i goal ->
          List.iter (fun (name, ty) -> Format.fprintf fmt "  %s : %s@\n" name ty) goal.variables;
          List.iter (fun (name, proposition) -> Format.fprintf fmt "  %s : %s@\n" name proposition) goal.assumptions;
          Format.fprintf fmt "  Goal %d: %s [%s]@\n" (i + 1) goal.conclusion goal.grade) goals
      | Explanation text -> Format.fprintf fmt "  %s@\n" text) diagnostic.details;
  (* Each cause is rendered in full, indented beneath the diagnostic it explains. *)
  List.iter (fun cause ->
      let lines = String.split_on_char '\n' (String.trim (Format.asprintf "%a" (pp ~uri) cause)) in
      List.iteri (fun index line ->
          Format.fprintf fmt "  %s%s@\n" (if index = 0 then "Caused by: " else "") line) lines)
    diagnostic.causes

let to_string diagnostic = Format.asprintf "%a" (pp ~uri:Fun.id) diagnostic
