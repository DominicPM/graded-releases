(** Backend-local unsigned bit storage using OCaml [Int32], immediate [int]
    and [Int64].
    Requests have no source identity or proof authority; no Graded operation
    is admitted or selected by this module. *)
type narrowing = Exact | Mask
type storage
val storage : logical_bits:int -> storage_bits:int -> narrowing:narrowing ->
  (storage, Problem.t list) result
(** Storage of 32 bits is [Int32], 63 bits is the immediate [int] and 64 bits
    is [Int64]. [Exact] requires equal logical and physical widths of 32 or 64
    bits. [Mask] requires a positive, strictly smaller logical width; for [int]
    it is required and the logical width is at most 62 bits, so every stored
    value is nonnegative and ordinary integer operators observe unsigned order.
    Unsupported requests fail rather than silently changing representation. *)

val capacity : storage_bits:int -> int option
(** The widest logical width that [storage] accepts in this container: [Exact]
    when the widths agree and [Mask] otherwise. [None] means the container is
    unsupported. A mapping family chooses its container by this bound. *)

val logical_bits : storage -> int
val storage_bits : storage -> int
val narrowing : storage -> narrowing
val ocaml_type : ?spell:(Target_path.path -> string) -> storage -> string
(** The storage type, [int32], [int] or [int64]. Every standard-library path
    the renderers below write is spelt by [spell], by default as a unit that
    declares none of its names would spell it. *)

val capabilities : storage -> string list
(** Backend capabilities, not a source refinement or compiler certificate. *)

val storage_request : Graded.Native_mapping_registry.entry ->
  Graded.Native_mapping_registry.target -> (storage, Problem.t list) result
(** Adapt an [ocaml] request, preserving its source location in diagnostics.
    This admits no source evidence or operation; first validate the checked
    package, exact target and containing [Mapping.t] in the current source
    signature and world. *)

type expression
val expression_storage : expression -> storage
val input : storage -> name:string -> (expression, Problem.t list) result
(** Normalize a valid OCaml local identifier's raw stored bits. The private
    prefix [__graded_word_] is reserved for serializer-generated locals. *)

val operand : storage -> index:int -> (expression, Problem.t list) result
(** A slot for an operand that the caller renders separately and supplies to
    [render]. The caller guarantees that the operand already holds a normalized
    value of this storage, such as a parameter normalized on entry or the result
    of a generated function or another word expression; it is not normalized
    again. Slots are numbered from 0 to 1023. *)

val operand_count : expression -> int
(** One more than the largest operand slot used, or zero. *)

val literal : storage -> decimal:string -> (expression, Problem.t list) result
(** Reduce between 1 and 4096 ASCII decimal digits modulo the logical power
    of two, without a bounded host decimal conversion. *)

type unary = Complement | Negate_modulo
type binary = Add_modulo | Subtract_modulo | Multiply_modulo | Bit_and | Bit_or | Bit_xor
  | Divide_zero_is_zero | Remainder_zero_is_dividend
  | Shift_left_zero_if_large | Shift_right_zero_if_large
val unary : unary -> expression -> (expression, Problem.t list) result
val binary : binary -> expression -> expression -> (expression, Problem.t list) result
(** Operands must have the same logical width and OCaml storage plan. Every
    result is normalized. Shifts take a normalized word count and return zero
    when it is at least the logical width; they do not model unbounded source
    Nat counts. Division by zero returns zero; remainder by zero returns its
    dividend. These are explicit target AST conventions, not source receipts.
    Expanded trees are bounded to 1024 nodes and depth 64. *)

type comparison = Equal | Less | Less_equal
type predicate
val compare : comparison -> expression -> expression -> (predicate, Problem.t list) result
val render_predicate : ?spell:(Target_path.path -> string) -> ?operands:(int * string) list -> predicate -> string
(** Comparisons observe normalized word operands and produce an OCaml Boolean:
    [equal] and [unsigned_compare] for [Int32] and [Int64], and the ordinary
    comparison operators for [int]. *)

val render_ranked : ?spell:(Target_path.path -> string) -> ?operands:(int * string) list -> expression -> int * string
(** Serialize a target expression with explicit fixed-width integer types and
    as few parentheses as OCaml precedence and readability allow, returning its
    precedence: 100 for names, literals and parenthesized forms; 90 for
    applications; 85 for prefix negation; 80 for shifts; 70 for [*], [/],
    [mod] and the bitwise operators; 60 for [+] and [-]; 40 for comparisons;
    and 10 for [if] and [let]. [int] storage uses the ordinary infix integer
    operators. [operands] supplies each slot's rendered native operand with its
    precedence on the same scale; a slot without an operand is an
    [Invalid_argument]. A repeated operand that is not a name or literal is
    bound once to a private local. Native semantics and final bytes remain
    external obligations. *)

val render : ?spell:(Target_path.path -> string) -> ?operands:(int * string) list -> expression -> string
(** [render_ranked] without the precedence, for a context that accepts any
    expression, such as a definition body or a parenthesized argument. *)
