[@@@warning "+4"]

type binding = { role : string; value : Kernel.term; origin : Source.range option }

type registration = {
  name : Ident.t;
  type_class : Ident.t option;
  handler : string;
  bindings : binding list;
  facts : (Ident.t * Source.range option) list;
  origin : Source.range option;
}

type request = {
  derivations : (Ident.t * Source.range option) list;
  datatype : Ident.t;
  bound : World.t option;
  bindings : binding list;
  facts : (Ident.t * Source.range option) list;
  clause : bool;
  origin : Source.range option;
}

type vocabulary = {
  handler : string;
  bindings : binding list;
  facts : (Ident.t * Source.range option) list;
  origin : Source.range option;
}
