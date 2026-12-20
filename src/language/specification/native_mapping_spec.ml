[@@@warning "+4"]

type request = {backend : string; containers : int list; origin : Source.range option}
type width = Bits of int | Term of Kernel.term
type unsigned = {
  name : Ident.t;
  source_type : Kernel.simple_type;
  dictionaries : Kernel.term list;
  width : width;
  encode : Kernel.term;
  decode : Kernel.term;
  model : Ident.t;
  model_source : Source.range;
  evaluation : (Ident.t * Source.range) option;
  certificate : Ident.t;
  certificate_source : Source.range;
  requests : request list;
}
type datatype = {
  name : Ident.t;
  source_type : Kernel.simple_type;
  presentation : Native_datatype_spec.presentation;
  laws : (Native_datatype_spec.operation * Ident.t * Source.range) list;
  presentation_source : Source.range;
  targets : Native_datatype_spec.target list;
}
type natural = {
  name : Ident.t;
  source_type : Kernel.simple_type;
  laws : (Native_natural_spec.role * Ident.t * Source.range) list;
  presentation_source : Source.range;
  targets : Native_datatype_spec.target list;
}
type recursion = {
  name : Ident.t;
  source_type : Kernel.simple_type;
  relation : Kernel.term;
  laws : (Native_recursion_spec.role * Ident.t * Source.range) list;
  presentation_source : Source.range;
}
type array = {
  name : Ident.t;
  source_type : Kernel.simple_type;
  wrap : Kernel.term;
  laws : (Native_array_spec.role * Ident.t * Source.range) list;
  presentation_source : Source.range;
  targets : Native_datatype_spec.target list;
}
type t = Unsigned of unsigned | Datatype of datatype | Natural of natural | Recursion of recursion | Array of array
let name = function
  | Unsigned {name; _} | Datatype {name; _} | Natural {name; _} | Recursion {name; _} | Array {name; _} -> name
