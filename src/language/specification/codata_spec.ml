[@@@warning "+4"]

type result = Value of Kernel.simple_type | Recursive of Kernel.simple_type list
  | Nested of { parameter : Kernel.simple_type; body : Kernel.simple_type }
type observation = { name : Ident.t; result : result }
type t = { name : Ident.t; parameters : string list; observations : observation list }
type field = Field of Kernel.simple_type | Self
type alternative = { constructor : Ident.t; fields : field list }
type view = { name : Ident.t; parameters : string list; alternatives : alternative list }

let nested_parameter = function
  | Nested {parameter; _} -> Some parameter
  | Value _ | Recursive _ -> None

let is_nested result = Option.is_some (nested_parameter result)
