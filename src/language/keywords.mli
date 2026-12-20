(** Keywords reserved by the outer theory language. *)
val statements : string list
(** [lemma], [theorem], [proposition], [corollary] and [example]: one command,
    whose keyword says how the result ranks in its theory. *)

val commands : string list

val continuing : string list
(** [.], [+] and [=]: a command word right after one of these continues the
    command in progress, as a fact's member component ([twice.def]), the
    continuation of a world's name ([grade C+Cc]) or a right-hand side
    ([notation type arrow : infixr "⇝" at 0 = fun]), and does not start a
    new command. *)

val proof_steps : string list

val separators : string list
(** The reserved words that divide a command or a proof step into its
    parts, such as [where], [shows], [and], [by] and [qed]: the outer syntax
    takes one for a division wherever it stands outside brackets. A
    notation cannot spell a literal with one, unless it is also one of the
    {!term_keywords}. *)

val reserved : string list
(** The words the outer syntax reserves: the {!commands}, the
    {!proof_steps} and the {!separators}. None is a local name. A notation
    may spell a literal with a command or proof-step word that is no
    separator, as [fun] or [with]: the outer syntax takes such a word for
    a command or a step only where one may begin, and elsewhere hands it to
    the term parser. *)

val term_keywords : string list
(** [if], [then], [else], [case], [of], [let] and [in]: words that notation
    may use to open and continue a term, as [if c then a else b],
    [case n of …] and [let x = a in b]. *)

val is_command : string -> bool
val is_statement : string -> bool
val is_continuing : string -> bool
val is_proof_step : string -> bool
val is_reserved : string -> bool
val is_term_keyword : string -> bool
val is_separator : string -> bool
(** Membership of {!commands}, {!statements}, {!continuing}, {!proof_steps},
    {!reserved}, {!term_keywords} and {!separators}, in constant time, as the command
    splitters ask of nearly every token. *)

type bracket =
  | Opens of string  (** opens a bracket, closed by the given spelling *)
  | Closes  (** closes the innermost bracket, if it is the right one *)
  | Plain  (** is an ordinary token *)

val bracket : ?squares:bool -> string list -> string -> bracket
(** [bracket ~squares enclosing spelling]: how the token [spelling] acts on
    the brackets open around it, given by their closing spellings
    [enclosing], innermost first. Parentheses and braces pair in every
    notation, so they always delimit. Square brackets need not: notation may
    leave them unpaired, as the interval [\]a, b\[] does, so they are ordinary
    tokens unless [squares] is set, where the outer syntax spells with them
    (fact transformations, method scripts), and even there only outside
    parentheses and braces, inside which they are once more the term's. *)

val close : string list -> string -> string list option
(** [close enclosing spelling]: the brackets left open once the closing
    [spelling] is read, or [None] when it closes none of [enclosing]. A
    closing parenthesis or brace closes past square brackets still open
    inside it, which were the notation's own, as in [(cases x ∈ \[a, b\[)]. *)

val construct_end : (int -> string option) -> int -> int option
(** [construct_end word index]: where the word at [index] opens a term
    construct, the index just after its last keyword. A conditional needs
    [then] and [else], a case expression [of], and a [let] not followed by
    [?] (which is the proof step) [in], each at the construct's own bracket
    depth; the search gives up at a closing bracket of the enclosing
    text or a reserved word that cannot be inside a term. [word i] is the
    spelling of the [i]th token. Splitters pass over the construct, so its
    words belong to the term, and after [case … of] the arms' bars do too. *)

val contextual : string list
(** Command words that begin a
    command only in their declaration form, which the command splitter tells
    by that form. Every other reserved word names nothing; these may label a
    fact, a case or an assumption, and name a lemma, but not a local
    variable, where a term could be mistaken for a declaration header.
    [reflection] instead has a complete unambiguous header and is not in
    {!reserved}; it also remains available for local mathematical names. *)

val is_contextual : string -> bool
(** Membership of {!contextual}. *)

val reserved_label : string -> bool
(** Whether a word is reserved and may name no lemma, label or case: every
    reserved word but the {!contextual} ones. *)

val misuse : string -> string -> string
(** [misuse word role]: the diagnostic for a reserved [word] written where a
    name stands, such as [“next” is a reserved word and cannot label an
    assumption] for [role] ["label an assumption"]. *)

val local_name : Lexer.token option -> (string, string) result
(** The name a token gives a local, such as a [fix]ed variable or a
    case parameter, or the message saying why it gives none: a local name is
    a simple name and no reserved word. [None] is the end of the input. *)

val fact_name : Lexer.token option -> (string, string) result
(** A simple local fact or case label: any simple name that is no reserved
    word but may be a {!contextual} one, which labels facts as it labels
    assumptions; bound variables still obey {!local_name}. *)
