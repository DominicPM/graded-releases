(* Print Front_digest: the digest of the sources named on the command line. *)
let () =
  let files = List.tl (Array.to_list Sys.argv) in
  let digest = Digest.string (String.concat "" (List.map (fun file ->
    Filename.basename file ^ "\000" ^ Digest.to_hex (Digest.file file) ^ "\000") files)) in
  Printf.printf "let value = %S\n" (Digest.to_hex digest)
