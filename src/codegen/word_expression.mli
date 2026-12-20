(** The unsigned word expressions both native backends build before each
    renders them in its own language: storage plans, bounded expression trees
    and comparisons. The trees and their limits are shared; what a target can
    store, which local names it accepts and how a tree is written are each
    backend's. Requests have no source identity or proof authority; no Graded
    operation is admitted or selected here. *)

type narrowing = Exact | Mask
type unary = Complement | Negate_modulo
type binary = Add_modulo | Subtract_modulo | Multiply_modulo | Bit_and | Bit_or | Bit_xor
  | Divide_zero_is_zero | Remainder_zero_is_dividend
  | Shift_left_zero_if_large | Shift_right_zero_if_large
type comparison = Equal | Less | Less_equal

(** The problem each kind of refusal is reported with, by target. *)
type codes = {
  backend : Problem.code;  (** A request for another backend. *)
  storage : Problem.code;  (** An unsupported container. *)
  width : Problem.code;  (** A logical width that does not fit its container. *)
  narrowing : Problem.code;  (** A narrowing the container or widths contradict. *)
  operand : Problem.code;  (** An operand slot out of range, or operands of different storage. *)
  input : Problem.code;  (** An input that is not a nonreserved local name. *)
  literal : Problem.code;  (** A literal that is not 1 to 4096 decimal digits. *)
  expression_limit : Problem.code;  (** A tree past depth 64 or 1024 nodes. *)
}

(** What a backend's words are stored in, and how it names a local. *)
module type Target = sig
  val name : string
  (** The language, as messages name it: [OCaml] or [Rust]. *)

  val backend : string
  (** The backend a mapping request names for this target. *)

  val codes : codes

  val container : storage_bits:int -> string option
  (** Why a container of [storage_bits] is unsupported, if it is. *)

  val plan : logical_bits:int -> storage_bits:int -> narrowing:narrowing -> string option
  (** Why the target refuses a narrowing of a supported container and a
      fitting width, before the shared rule that [Exact] needs equal widths
      and [Mask] a strictly smaller logical width. *)

  val identifier : string -> bool
  (** Whether a name is a local identifier of the target that it does not
      reserve. *)
end

(** One target's storage and expressions. *)
module type S = sig
  type storage
  val storage : logical_bits:int -> storage_bits:int -> narrowing:narrowing -> (storage, Problem.t list) result
  (** The container must be the target's, the logical width positive and no
      wider than it, and the narrowing as the target and the shared rule
      require. *)

  val capacity : storage_bits:int -> int option
  (** The widest logical width that [storage] accepts in this container:
      [Exact] when the widths agree and [Mask] otherwise. [None] means the
      container is unsupported. *)

  val logical_bits : storage -> int
  val storage_bits : storage -> int
  val narrowing : storage -> narrowing

  val mask : storage -> int64
  (** The logical width's bits set, as an unsigned 64-bit pattern. *)

  val storage_request : Graded.Native_mapping_registry.entry ->
    Graded.Native_mapping_registry.target -> (storage, Problem.t list) result
  (** A mapping request's storage, for this target's backend only, with the
      request's source location in every diagnostic. This admits no source
      evidence or operation. *)

  type expression
  val expression_storage : expression -> storage
  val input : storage -> name:string -> (expression, Problem.t list) result
  (** A local's raw stored bits, normalised when rendered. The prefix
      [__graded_word_] is reserved for renderers' own locals. *)

  val operand : storage -> index:int -> (expression, Problem.t list) result
  (** A slot, numbered from 0 to 1023, for an operand rendered separately
      that already holds a normalised value of this storage. *)

  val operand_count : expression -> int
  (** One more than the largest operand slot used, or zero. *)

  val literal : storage -> decimal:string -> (expression, Problem.t list) result
  (** Between 1 and 4096 ASCII decimal digits, reduced modulo the logical
      power of two without a bounded host decimal conversion. *)

  val unary : unary -> expression -> (expression, Problem.t list) result
  val binary : binary -> expression -> expression -> (expression, Problem.t list) result
  (** Operands must have the same logical width and storage plan. A tree is
      bounded to depth 64 and 1024 expanded nodes. *)

  type predicate
  val compare : comparison -> expression -> expression -> (predicate, Problem.t list) result
  (** A comparison of operands of the same storage, within the same bounds. *)

  (** An expression's outermost operation, for a renderer. *)
  type view = Input of string | Operand of int | Literal of int64 | Unary of unary * expression
    | Binary of binary * expression * expression

  val view : expression -> view
  val comparison : predicate -> comparison * expression * expression
end

module Make (_ : Target) : S
