(* Print an OCaml module binding [digest] to the hexadecimal digest of the
   named files: their paths, in order, and their contents. *)
let () =
  let files = List.sort compare (List.tl (Array.to_list Sys.argv)) in
  let text = String.concat "" (List.map (fun file ->
      file ^ "\000" ^ In_channel.with_open_bin file In_channel.input_all ^ "\000") files) in
  Printf.printf "(** The digest of the sources this build was made from. *)\nlet digest = %S\n"
    (Digest.BLAKE256.to_hex (Digest.BLAKE256.string text))
