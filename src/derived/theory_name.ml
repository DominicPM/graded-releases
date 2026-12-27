[@@@warning "+4"]

(** A theory's name is a checked hierarchical name of its own kind. *)
type t = Ident.t

let of_ident name = name

let to_ident name = name

let of_string = Ident.of_string

let of_string_opt = Ident.of_string_opt

let make = Ident.make

let namespace = Ident.namespace

let to_string = Ident.to_string

let components = Ident.components

let equal = Ident.equal

let compare = Ident.compare

let compare_spelling = Ident.compare_spelling
