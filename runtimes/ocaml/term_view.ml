module type S = sig
  type ty
  type term
  val type_constructor : string -> ty list -> ty
  val function_type : ty -> ty -> ty
  val constant : string -> ty -> term
  val apply : term -> term -> term
  val numeral : ty -> string -> term
  val evaluate : term -> term
  val head : term -> (string * term list) option
  val decimal : term -> string option
  val note : string -> unit
end

exception Refused of string

let refuse reason = raise (Refused ("term codec: " ^ reason))

type ('ty, 'term, 'value) codec = {ty : 'ty; read : 'term -> 'value; write : 'value -> 'term}

type 'term root = {name : string; digest : string; run : 'term list -> 'term}
