[@@@warning "+4"]

let max_roles = 128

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
