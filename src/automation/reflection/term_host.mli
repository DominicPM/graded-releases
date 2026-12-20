(** Kernel terms as the host of generated term codecs.

    An OCaml export with term codecs ends with a functor over [Term_view.S]
    ([runtimes/ocaml/term_view.mli]). This module implements that signature
    over the kernel's types and terms, so that a native search can read a
    problem from a kernel term and write its certificate back as one. Types
    and constants are those of a signature; numerals are the numeral
    evaluator's values ({!Evaluation.numeral_term}); a term is read as far as
    the given evaluation exposes it. Nothing here asserts an equation: a term
    written is a proposal for the kernel to check. *)

type t = (module Term_view.S with type ty = Kernel.simple_type and type term = Kernel.term)

val make : note:(string -> unit) -> signature:Kernel.signature -> numerals:Evaluation.numerals ->
  evaluate:(Kernel.term -> Kernel.term) -> t
(** The host writing constants of [signature] and numerals of [numerals],
    reading a term after [evaluate] takes it to its head: a constructor
    applied to its fields, a numeral, or a function. A codec that only writes
    may pass the identity. The codecs' remarks on their reading go to [note];
    a host with no report for them passes [ignore]. A constant or type the signature does not declare
    at the type asked for, or a numeral no carrier has, is refused with
    {!Term_view.Refused}. *)
