(** Reading terms and types from tokens, including deciding which bars separate
    alternatives and which are notation, and the preference among the
    meanings of ambiguous notation. Internal to {!Parser}. *)

open Kernel
open Parse_session

val rules_rest : session -> state -> int -> bool
(** Whether the tokens after a separating bar read as remaining relation rules, including their optional labels. *)

val clauses_rest : session -> state -> int -> bool
(** Whether the tokens from an index read as further equations. *)

val obtains_rest : session -> state -> int -> bool
(** Whether the tokens from an index read as a further [obtains] alternative. *)

val take_type_atom : session -> state -> Source.range
(** The source of one atomic type. *)

val select : session -> state -> range:Source.range -> equal:('a -> 'a -> bool) -> ?hidden:('a -> bool) -> (Math_syntax.tree -> 'b * 'a) -> Math_syntax.tree list -> 'b
(** Elaborate each candidate reading, from the same state, by
    [elaborate], which gives a value and a key that [equal] compares.
    Exactly one meaning must be well typed, or exactly one of them read
    through a preferred notation: the first reading with it is taken,
    and its state kept. A reading whose key is [hidden], as one resting on
    an instance no import makes visible ({!Parse_inference.rests_on_hidden}),
    counts only when every reading is; by default none is. *)

val syntax : session -> state -> Math_syntax.category -> Source.range -> Math_syntax.tree list
(** Every reading of a range in a grammatical category. *)

val type_fragment : session -> state -> Math_syntax.category -> Source.range -> pretype
(** Elaborate the one type a range reads as in a category. *)

val parse_ty : session -> state -> pretype
(** Read a type up to [where] or a closing parenthesis. *)

val parse_header_ty : session -> state -> pretype
(** A declaration's type, which a [default] clause may follow. *)

val read_defaults : session -> state -> (string * pretype) list
(** [default γ = α + β, δ = ℕ]: defaults for type variables of the type
    just read, or nothing where no such clause follows it. *)

val declare_defaults : session -> Ident.t -> pretype -> (string * pretype) list -> unit
(** Record the defaults a declaration of [id] at [signature] gives, checked
    against it, for {!defaulted}. *)

val defaulted : session -> Command.t -> Command.t
(** The command read, carrying the defaults its header gave. *)

val parse_tyatom : session -> state -> pretype
(** Read one atomic type. *)

val default_dictionaries : session -> state -> preterm -> unit
(** A constraint inference has not pinned down, with exactly one dictionary
    of its class in scope, can only mean that one. This is how a class's own
    laws are read: they are written of the operations they are about, and
    nothing else in them names the type. Defaulting waits until the whole
    fragment has been elaborated, so that what the term itself determines
    wins over what the scope merely offers. *)

val term_fragment : session -> state -> ?expected:pretype -> ?lhs:bool -> ?default:bool -> Source.range -> preterm
(** Elaborate a term fragment at the type [expected]. A definition's left
    side, whose arguments are patterns, is elaborated one reading at a
    time; any other term's readings are chosen among as
    {!select_packed} describes. A fragment that is one of several typed
    together, as a statement's assumptions and conclusion are, is elaborated
    with [~default:false], and its dictionaries are defaulted once all of
    them have been. *)

val parse_term : session -> state -> ?expected:pretype -> ?rest:(int -> bool) -> ?stops:token list -> ?default:bool -> unit -> preterm
(** Read and elaborate a term that ends at a bar or one of [stops]. [rest]
    says whether what follows a bar reads as the command's remaining
    alternatives; by default nothing does, and a bar can only be the
    term's own. The term itself must also elaborate, at the type
    [expected]: as with ambiguous notation, the types decide between
    readings the grammar alone allows, so in [bounded |n| | bounded m] the
    first rule is not [bounded] alone, which is no proposition. Each trial
    leaves no trace in the inference state, and the term that ends where
    a trial chose is not elaborated again: its trial's result and state
    are kept. When no end qualifies, the first end whose syntax reads and
    after which the command's alternatives read is the one whose failure
    is reported, as an ambiguity or a type error there; a term with no
    such end ends at the first bar, where reading it reports what is
    wrong. *)

val diagnose : state -> (unit -> 'a) -> 'a
(** Declaration framing errors use the cursor; mathematical errors already
    carry the more precise offending syntax range. *)

val parse_type_in : session -> ?scope:Namespace.t -> (string * simple_type list * simple_type) list -> Source.range -> simple_type
(** Read a whole range as one type, with the types being declared in scope. *)

val parse_types_in : session -> ?scope:Namespace.t -> (string * simple_type list * simple_type) list -> Source.range -> simple_type list
(** Read a whole range as a sequence of atomic types, with the types being declared in scope. *)

val read_term : session -> ?scope:Namespace.t -> ?fixed:term list -> ?assumptions:term list -> ?abbreviations:(string * term) list -> ?expected:simple_type -> Source.range -> term
(** Read a whole range as a term, by type inference over each reading. *)

val read_local : session -> ?scope:Namespace.t -> ?fixed:term list -> ?assumptions:term list -> ?thesis:term -> ?abbreviations:(string * term) list -> Proof_statement.t -> Source.range -> Statement.local
(** Read the statement of a claim made within a proof. *)
