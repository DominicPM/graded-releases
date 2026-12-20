(** The OCaml lowering of a selected unsigned view's own operations: its
    checked additions, each revalidated once per lowering against the
    complete mapping selection and its original source choices, and the
    conversions between a view and the natural model. *)

open Graded

type t
(** The additions admitted so far, and whether a conversion was lowered. *)

val create : control:Search_control.t -> Functional_native.input -> t

val addition : t -> Functional_operation.t -> Ocaml_word.storage -> Ocaml_word.expression
(** The native addition of two words of the storage, admitted once for each
    selected operation. *)

val encode_natural : t -> Natural_model.t -> Ocaml_word.storage -> Ocaml_ir.expression -> Ocaml_ir.expression
(** A view's own encode: its normalised native bits read as the natural
    model's value, through the small literal when every value of the
    logical width is a nonnegative [int], and otherwise from its unsigned
    decimal digits. *)

val decode_natural : t -> Ocaml_word.storage -> Functional_ir.expression -> Ocaml_ir.expression
(** A view's own decode of a natural literal: the native literal of its
    residue. A computed natural has no native reading in the model and is
    refused. *)

val arithmetic : t -> bool
(** Whether any addition was admitted. *)

val conversions : t -> bool
(** Whether any encode or decode was lowered. *)
