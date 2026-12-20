(** Terms as the term codecs of generated code read and write them.

    An OCaml export with the [term_codec] option ends with a functor
    [Term_codec (T : Term_view.S)]. For each type its roots reach it gives a
    {!codec}, which reads a native value from a term of the type and writes a
    native value as a term; for each root it gives a {!root}, which reads the
    root's arguments from terms, calls the root natively and writes its result
    as a term. A host, such as a prover, implements {!S} over its own terms.

    Nothing here carries authority. A term a codec writes is a proposal, which
    the host must check, and a codec reads a term only as far as the host's
    {!S.evaluate} exposes it. A codec that meets a term it cannot read, or a
    value it cannot write, raises {!Refused} with the reason ({!refuse}). *)

module type S = sig
  type ty
  (** A type of the host. *)

  type term
  (** A closed term of the host. *)

  val type_constructor : string -> ty list -> ty
  (** The type constructor of a qualified source name, such as
      ["Data.List.Basic.list"], applied to its arguments. *)

  val function_type : ty -> ty -> ty
  (** The type of the functions from the first type to the second. *)

  val constant : string -> ty -> term
  (** The constant of a qualified source name, such as a constructor, at an
      instance of its type. *)

  val apply : term -> term -> term
  (** The application of a function to an argument. *)

  val numeral : ty -> string -> term
  (** The numeral of a numeric type, such as the naturals or the integers,
      that denotes a decimal: digits, after a minus sign when negative, and
      after them a slash and the digits of a positive denominator for a
      fraction in lowest terms. *)

  val evaluate : term -> term
  (** The value of a closed term, as far as its head: a constructor applied to
      its fields, a numeral, or a function. Fields are evaluated when they are
      read in turn. *)

  val head : term -> (string * term list) option
  (** The qualified name of the constant a value applies, and the arguments
      it is applied to, in order; [None] for any other term. *)

  val decimal : term -> string option
  (** The decimal, in the form {!numeral} takes, that a numeral value denotes;
      [None] for any other term. *)

  val note : string -> unit
  (** A remark on how a codec read a term, such as whether it read a function
      argument whole or point by point, for the host to report. It asserts
      nothing and changes no reading. *)
end

exception Refused of string
(** A term a codec cannot read, or a value it cannot write, with the reason.
    It is the codec's refusal of its input, apart from a fault of the
    generated code or of the host. *)

val refuse : string -> 'a
(** Refuse a term a codec cannot read or a value it cannot write, raising
    {!Refused} with the reason. *)

type ('ty, 'term, 'value) codec = {
  ty : 'ty;  (** The host type of the terms. *)
  read : 'term -> 'value;  (** The native value a term of the type denotes. *)
  write : 'value -> 'term;  (** The term denoting a native value. *)
}
(** The reading and writing of one source type's values. A function type's
    codec reads a term as a native function that writes its argument, applies
    the term to it and reads the result, and writes no function. A root's
    function argument whose value is another root of the export applied to
    data, such as a distance table read by a root, is instead read whole:
    its data once, as the native root applied to it. *)

type 'term root = {
  name : string;  (** The qualified source name of the root. *)
  digest : string;
      (** The BLAKE2b-256 digest, in hexadecimal, of the root's source term,
          a constant at its type applied to any dictionaries, with the
          equations of every constant it reaches, when it was generated. *)
  run : 'term list -> 'term;
      (** Read the terms of the root's arguments, call it natively and write
          its result. Refuses another number of arguments. *)
}
(** An exported root, called on terms. *)
