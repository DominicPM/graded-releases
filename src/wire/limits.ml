[@@@warning "+4"]

(** The transport limits of each protocol; see the interface. *)

type t = { max_bytes : int; max_depth : int; max_nodes : int }

let mebibytes count = count * 1024 * 1024

let worker = {max_bytes = mebibytes 2; max_depth = 128; max_nodes = 100_000}

let editor = {max_bytes = mebibytes 16; max_depth = 128; max_nodes = 100_000}

let agent = {max_bytes = mebibytes 16; max_depth = 128; max_nodes = 100_000}

let parse limits text =
  Json.parse ~max_bytes:limits.max_bytes ~max_depth:limits.max_depth ~max_nodes:limits.max_nodes text

let encode limits json = Json.encode ~max_bytes:limits.max_bytes ~max_depth:limits.max_depth json

let decoder ?on_oversized limits = Framing.create ~max_body:limits.max_bytes ?on_oversized ()
