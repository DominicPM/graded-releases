open Libsail

(** The single unguarded argument and body of a generated bitfield getter.
    Other clause and pattern shapes are not admitted for reconstruction. *)
val argument_body : 'a Ast.fundef -> (Ast.id * 'a Ast.exp) option
