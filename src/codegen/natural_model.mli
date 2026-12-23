(** An explicitly contracted target implementation of checked naturals. *)
type role = Literal | Small_literal | Successor | Add | Subtract | Multiply | Equal | Compare | Divide_remainder | Predecessor
  | Low_bits | Index | Of_index | Slot | Decimal | Is_small | To_small

(** How a target's naturals reach their operations. *)
type representation =
  | External  (** Every operation is a call of its role's path. *)
  | Hybrid
      (** The target type holds a natural that fits a native integer as
          that integer itself, unboxed, and every unboxed value of the type
          is such a natural, as Zarith's integers are in OCaml. Generated
          code computes on two such naturals natively, inline, wherever the
          result cannot overflow, and calls the role's path otherwise. The
          model supplies the [Is_small], [To_small] and [Small_literal]
          roles that say whether a natural is that unboxed integer, read it
          and make one, so generated code never reinterprets the type. *)

type t = {
  target_type : string list;
  operations : (role * string list) list;
  representation : representation;
  contract : Mapping.contract;
}
(** [Literal] consumes a nonempty decimal digit string and returns the exact
    natural. [Small_literal], when supplied, consumes a nonnegative native
    integer no larger than the backend's bound and returns the exact natural,
    so that a small literal is not parsed from text. [Successor] and [Predecessor] are unary; arithmetic and comparison
    operations are binary. Subtraction and predecessor truncate at zero;
    division by zero follows the selected source laws. [Equal] and [Compare]
    return the selected native Boolean, and [Divide_remainder] its selected
    native pair. [Low_bits] consumes a natural and returns its residue modulo
    two to the 64 as the target's unsigned 64-bit integer: [u64] in Rust and
    the bit pattern of an [Int64.t] in OCaml. [Index] borrows a natural and
    returns it as the target's index into its arrays, or nothing when it is
    too large to be one: [Option<usize>] in Rust. [Of_index] returns the
    natural an index denotes. [Slot], when supplied, borrows a natural and
    returns it as the target's index, or as an index no array reaches when
    it is too large to be one: [max_int] in OCaml, so that a read or update
    tests the index against the length alone. [Decimal], when supplied,
    consumes a natural and returns its decimal digits as the target's
    string, as {!Literal} reads them, so that a term codec writes the
    natural as a numeral. [Is_small] borrows a natural and says whether it
    fits a native integer, and [To_small] reads such a natural as that
    integer; a hybrid representation requires both. Target code, precision and failure behavior remain external
    obligations. *)

val path : t -> role -> string list option

(** The profile key that selects a role's operation, such as ["divrem"]. *)
val role_name : role -> string

(** The profile value that selects a representation, ["external"] or
    ["hybrid"]. *)
val representation_name : representation -> string
val validate : t -> (unit, Problem.t list) result
(** Refuse duplicate roles and structurally invalid paths or contracts.
    Target-specific syntax and use of every required operation remain backend
    checks. *)
