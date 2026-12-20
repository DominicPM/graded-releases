(** Pin the entire generated term, including the source digest and locations. *)
let () =
  let actual = Digest.BLAKE128.(to_hex (file Sys.argv.(1))) in
  if actual <> Sys.argv.(2) then failwith ("unexpected exported digest " ^ actual)
