(** Backend-local unsigned Rust storage and expressions. These are untrusted
    target capability requests, with no Graded source identity or proof
    authority. No source operation is selected or admitted by this module. *)
type narrowing = Exact | Mask
type storage
val storage : logical_bits:int -> storage_bits:int -> narrowing:narrowing ->
  (storage, Problem.t list) result
(** Only [u8], [u16], [u32] and [u64] are supported. [Exact] requires equal logical and
    storage widths; [Mask] requires a positive, strictly smaller logical width.
    Unsupported widths fail rather than silently changing representation. *)

val capacity : storage_bits:int -> int option
(** The widest logical width that [storage] accepts in this container: [Exact]
    when the widths agree and [Mask] otherwise. [None] means the container is
    unsupported. A mapping family chooses its container by this bound. *)

val logical_bits : storage -> int
val storage_bits : storage -> int
val narrowing : storage -> narrowing
val rust_type : storage -> string
(** Absolute [::core::primitive] path, immune to configured type names. *)

val capabilities : storage -> string list
(** Target serialization capabilities, not source refinement certificates. *)

val storage_request : Graded.Native_mapping_registry.entry ->
  Graded.Native_mapping_registry.target -> (storage, Problem.t list) result
(** Adapt a [rust] storage request to this backend's capabilities, retaining
    the request's source location in diagnostics. This does not admit source
    evidence or any operation: the caller must first validate the actual source
    package and selected request in the current signature and world. *)

type expression
val expression_storage : expression -> storage
val input : storage -> name:string -> (expression, Problem.t list) result
(** Read one Rust local identifier, normalizing all unused high bits. The
    private helper-name prefix [__graded_word_] is reserved for serialization. *)

val operand : storage -> index:int -> (expression, Problem.t list) result
(** A slot for an operand that the caller renders separately and supplies to
    [render]. The caller guarantees that the operand already holds a normalized
    value of this storage, such as a parameter normalized on entry or the result
    of a generated function or another word expression; it is not normalized
    again. Slots are numbered from 0 to 1023. *)

val operand_count : expression -> int
(** One more than the largest operand slot used, or zero. *)

val literal : storage -> decimal:string -> (expression, Problem.t list) result
(** A nonnegative decimal literal, reduced modulo the logical power of two.
    Parsing is bounded to 4096 digits and does not use machine-sized decimal
    conversion. No source-language numeric interpretation is inferred. *)

type unary = Complement | Negate_modulo
type binary = Add_modulo | Subtract_modulo | Multiply_modulo | Bit_and | Bit_or | Bit_xor
  | Divide_zero_is_zero | Remainder_zero_is_dividend
  | Shift_left_zero_if_large | Shift_right_zero_if_large
val unary : unary -> expression -> (expression, Problem.t list) result
val binary : binary -> expression -> expression -> (expression, Problem.t list) result
(** Operands must have the same logical width and Rust storage plan. Every
    result is normalized. Shifts take a normalized word count and return zero
    when it is at least the logical width; they do not model unbounded source
    Nat counts. Division by zero returns zero; remainder by zero returns its
    dividend. These are explicit target AST conventions, not source receipts.
    Expanded trees are bounded to 1024 nodes and depth 64. *)

type comparison = Equal | Less | Less_equal
type predicate
val compare : comparison -> expression -> expression -> (predicate, Problem.t list) result
val render_predicate : ?operands:(int * string) list -> predicate -> string
(** Comparisons observe normalized word operands and produce a Rust Boolean.
    Operands that are not atoms or prefix expressions are parenthesized. *)

val render_ranked : ?operands:(int * string) list -> expression -> int * string
(** Serialize the private target expression with as few parentheses as Rust
    precedence and readability allow, returning its precedence: 100 for paths,
    literals, calls and method calls; 90 for prefix operators; 50 for shifts;
    40, 30 and 20 for [&], [^] and [|]; 10 for comparisons; and 0 for
    block-like expressions, which must be parenthesized before any operator or
    method. [operands] supplies each slot's rendered native operand with its
    precedence on the same scale; a slot without an operand is an
    [Invalid_argument]. A repeated operand that is not a path or literal is
    bound once to a private local. Native semantics and final bytes remain
    external obligations. *)

val render : ?operands:(int * string) list -> expression -> string
(** [render_ranked] without the precedence, for a context that accepts any
    expression, such as a function body, argument or initializer. *)
