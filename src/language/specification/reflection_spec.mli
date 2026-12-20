(** Located, typed source vocabulary for a checked reflection interface.
    This is a request, not registration or proof authority. *)

val max_roles : int
(** Maximum combined number of explicit term and fact roles. This bounds
    metadata fields; it does not increase syntax, byte or proof-work limits. *)

type binding = { role : string; value : Kernel.term; range : Source.range }
type evidence = { role : string; name : Ident.t; range : Source.range }
type t = {
  name : Ident.t;
  carrier : Kernel.simple_type;
  handler : string;
  checker : Kernel.term * Source.range;
  interpretation : Kernel.term * Source.range;
  soundness : Ident.t * Source.range;
  terms : binding list;
  facts : evidence list;
  equations : (Ident.t * Source.range) list;
  origin : Source.range;
}
(** [reflection name : carrier by handler where { checker = term,
    interpretation = term, soundness = fact, term role = term,
    fact role = fact, equations = (packet, ...), ... }]. The three core fields occur exactly once.
    Vocabulary roles are explicit, bounded and distinct within each kind.
    Terms and fact references are resolved in the current source scope.
    Optional equation packets expand to at most 128 closed theorems of unconditional
    equations in source order; named fact roles still name exactly one theorem. *)
