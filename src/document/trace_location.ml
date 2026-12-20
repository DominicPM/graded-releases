(** Source ranges as trace locations; see the interface. *)

type Proof_trace.place += Range of Source.range

let display ~theory (range : Source.range) () =
  let line = try (Source.position range.source range.start).line + 1 with Invalid_argument _ -> 0 in
  Printf.sprintf "%s:%d" (Theory_name.to_string theory) line

let of_range ~theory range = {Proof_trace.place = Range range; display = display ~theory range}

let range (location : Proof_trace.location) = match location.place with
  | Range range -> Some range
  | _ -> None
