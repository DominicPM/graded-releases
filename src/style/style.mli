(** Mechanical text-level style checks. These supplement mathematical review. *)

val line_rule_names : string list
(** Names of the registered text rules, in evaluation order. *)

val command_rule_names : string list
(** Names of checks run at each parsed theory command. *)

val document_rule_names : string list
(** Names of checks run once for each parsed theory. The directory umbrella
    rules recognise a directory's umbrella [D.D] by its name and do not judge
    a theory at the workspace root, whose text cannot say whether it owns the
    root; the library wiring audit checks the library root's umbrella. *)

val proof_step_rule_names : string list
(** Names of checks run at each structured proof step. *)

val proof_rule_names : string list
(** Names of checks run at each proof, including nested proofs. *)

val tactic_rule_names : string list
(** Names of checks run at each tactic expression. *)

val obtained_rule_names : string list
(** Names of checks run at each notation-resolved witness alternative. *)

val check_text : string -> (int * string) list
(** The established text rules used by the whole-library regression. *)

val check_file : string -> (int * string) list
(** Check the text rules and parsed declaration documentation and proof-step
    indentation. Parse failures are diagnostics. Notation-dependent witness
    alternative layout requires the actual theory context, which
    {!check_checked} reads. Generated member documentation and
    semantic style require the checked-library validator and review. *)

val whole_text_measures : string -> (string * int) list
(** The findings of {!check_file} that judge the whole text rather than
    one line, each by its message with the measure past which it is
    reported: a qualifier written three times or more outside imports, with
    the number of times. Each is reported at its first occurrence, which is
    no part of its identity: an edit that moves or rewrites that line keeps
    the finding, and one that raises the measure worsens it. A text that
    does not lex has none. *)

val advice : string -> (int * string) list
(** Advice on a text, by line: measures past which a proof is usually
    clearer split, named or restated, which never make a text fail its
    check: a line over 120 characters, a [using] clause or [from], [with]
    or [note] step citing over 8 facts, a method given over 10 facts, a
    method script combining 4 methods or more, [OF] transformations nested
    3 deep, a proof over 150 lines and proofs nested 6 deep. A text that
    does not parse gets advice on its lines alone. *)

val fix : string -> (string, string) result
(** The text with each finding of {!check_file} that the source determines
    corrected. Layout: statement, locale and local clause alignment; one
    assumption, fixed group or obtained fact to a clause line; blank lines
    between declarations, after the header and imports and before
    documentation, none doubled or between imports; one import to a line;
    the indentation of declarations in scopes, bundles and instances, of
    proof steps, justifications, [using] clauses and continuations; the
    alignment of documentation, [proof], [qed], [next], [end] and closing
    braces; a justification on the line after its step; no trailing
    whitespace; a documentation exemption on a line of its own. Beyond
    layout: a method with arguments parenthesised and an
    argument-less one not; a block that only shows the thesis, as
    [?thesis] or as the claim's own conclusion written again, replaced by
    its justification: a method, [using] facts and a method, with the
    facts of a [from] before the [show] used first, or a structured proof
    moved out to the block's place; a lower-case word of documentation
    prose spelt the American way, outside code, mathematics, link targets
    and lines that may hold LaTeX or TikZ (with a backslash, an equals sign,
    a brace or square brackets other than a link's), respelt the British
    way (a capitalised one may be a name and is left); a proof whose every
    case only shows its goal by one method, a name or one parenthesised
    group, written as the initial method followed by that method, as [by (induct n) simp]; a repeated [fix] or [assume]
    joined with [and] to the step of its kind just before it; consecutive
    fixed groups of one type merged; imports sorted by theory name; a quoted heading
    unquoted; an import of a prelude theory that binds no alias, which
    the prelude supplies, removed; and a lemma's assumption cited in its
    proof by position, as [assms(2)], cited instead by its label, unless
    the proof binds that label again, as [assms] when it is the lemma's only
    assumption, and otherwise by its statement on one line, as [‹0 < n›].
    A conclusion [A ⇒ B] that quantifies nothing, whose premises and
    conclusion hold outside brackets only names, numerals and operators
    binding more tightly than [⇒], becomes the assumption [A] and the
    conclusion [B], without brackets that enclosed it whole unless an
    implication within them would then read as more premises, with the
    assumptions chained into the proof by [using], as [assms] when they are
    the lemma's only ones and otherwise by their statements. The label of
    a [have], [obtain] or [assume] step's fact, or of a further [and] or
    [if] clause of its statement, that the lemma writes nowhere else is
    removed. A local clause beginning its line moves
    to its group's head with the continuation lines indented past it. That
    a citation names the same fact, and that the proof still holds, is
    established by checking the fixed theory, not here.

    Findings that need judgement remain for the report: missing
    documentation, a qualifier of three or more components written three
    times or more, [auto] followed by another tactic, a [let] in a theorem
    conclusion, a [fix] or [assume] repeated after one of the other kind,
    a field separator comma out of place, a positional citation of no
    assumption, of one whose statement holds a comment or literal, or of an
    unlabelled one with an attribute after it at any of its citations, and
    a finding whose correction would cross a comment or literal.

    Each round of repairs must keep the parsed theory, read without its
    layout and with each rewrite above read as what it rewrites (a method
    as its call tree, documentation as it is respelt, a block that only
    shows its thesis as its justification, a proof of uniform cases as its
    two methods, consecutive [fix] steps as one list of typed parameters,
    consecutive [assume] steps as one list of named clauses, a [fixes]
    clause likewise, the imports as a set without those the prelude
    supplies, a positional citation as the citation that replaces it,
    premises in a conclusion as the assumptions they become, chained into
    the proof, and a label written once as removed); a round of layout
    repairs must keep every token. [Error]
    says a round would not, or that the repairs do not settle. The repairs
    are applied until none remains, so fixing a fixed text changes nothing. *)

val check_checked : Theory_document.checked -> (int * string) list
(** The rules that need a theory's checked commands, in order of line: each
    data, codata, structure and class member documented, its documentation
    aligned with the member and not empty, unless an exemption covers it; each
    instance definition documented likewise; and the witness layout of each
    [obtains] statement, read with the notation of the
    theory as checked before it. *)
