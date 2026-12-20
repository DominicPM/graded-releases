[@@@warning "+4"]

type clause = {
  left : Kernel.term;
  right : Kernel.term;
  patterns : Match_spec.pattern list;
  guard : Kernel.term option;
}
type t = { name : Ident.t; signature : Kernel.simple_type; clauses : clause list }
