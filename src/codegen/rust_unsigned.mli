(** The Rust lowering of a selected unsigned view's own operations: its
    checked additions, each revalidated once per lowering against the
    complete mapping selection and its original source choices, and the
    conversions between a view and the natural model. *)

open Graded

type t
(** The additions admitted so far, and whether a conversion was lowered. *)

val create : control:Search_control.t -> natural_path:(Natural_model.t -> string list -> string) ->
  Functional_native.input -> t
(** [natural_path] spells a validated path of the natural model. *)

val addition : t -> Functional_operation.t -> Rust_word.storage -> Rust_word.expression
(** The native addition of two words of the storage, admitted once for each
    selected operation. *)

val encode_natural : t -> Natural_model.t -> Rust_word.storage -> Rust_ir.expression -> Rust_ir.expression
(** A view's own encode: its normalised native bits read as the natural
    model's value, through the small literal, which takes a [u64], or
    otherwise from its decimal digits. *)

val decode_natural : t -> Rust_word.storage -> Functional_ir.expression -> Rust_ir.expression
(** A view's own decode of a natural literal: the native literal of its
    residue. A computed natural has no native reading in the model and is
    refused. *)

val arithmetic : t -> bool
(** Whether any addition was admitted. *)

val conversions : t -> bool
(** Whether any encode or decode was lowered. *)
