(** Locate a braced embedded OCaml fragment without interpreting its code.
    Strings, character literals, quoted strings and nested OCaml comments do
    not contribute braces to the surrounding theory syntax. *)
val block : ?max_nesting:int -> ?poll:(unit -> unit) -> Source.range -> start:int ->
  (Source.range * int, Diagnostic.t) result
(** [start] must point to an opening brace. Return the original interior range
    and the byte offset immediately after the matching closing brace. [poll]
    is called periodically; exceptions from it propagate. *)

type quotation_kind = Term | Type | Theorem | Theorems

type quotation = { kind : quotation_kind; body : Source.range; range : Source.range }

type fragment = Text of Source.range | Quotation of quotation

val fragments : ?max_nesting:int -> ?poll:(unit -> unit) -> Source.range -> (fragment list, Diagnostic.t) result
(** Extract [@{term ...}], [@{type ...}], [@{thm ...}] and [@{thms ...}]
    outside OCaml literals and comments. Quotation bodies use Rust/C comments
    and retain their original mathematical source ranges. [poll] is called
    periodically during scanning; exceptions from it propagate. *)
