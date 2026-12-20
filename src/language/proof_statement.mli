(** Located local claims, before mathematical elaboration. *)
type t = {
  conclusions : (string * Source.range) list;
  assumptions : (string * Source.range) list;
  parameters : (string * Source.range option) list;
}

val parse : ?name:string -> ?cancelled:(unit -> bool) -> Source.range -> (t, Diagnostic.t) result
(** Read [P and result: Q if premise: A and B for x y : ty and z].
    Clauses split only at unqualified keywords outside balanced parentheses
    and braces ({!Keywords.bracket}).
    Mathematical fragments keep their original source positions. [cancelled]
    is checked during lexing, fragment scanning and parameter groups. *)
