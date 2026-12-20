[@@@warning "+4"]

(** A group of datatypes declared together, independent of concrete syntax. *)
type argument = Field of Kernel.simple_type | Rec of int | Nested of nested

and nested = { body : Kernel.simple_type; hole : Kernel.simple_type; sort : int }

type constructor = { name : Ident.t; arguments : argument list }

type sort = { name : Ident.t; constructors : constructor list }

type t = { parameters : string list; sorts : sort list }
