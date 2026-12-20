let annotation ~allow_no_stdlib cmt source =
  if Sys.ocaml_version <> "5.5.1" then failwith "requires OCaml 5.5.1";
  let info = Cmt_format.read_cmt cmt in
  let digest = Digest.BLAKE128.file source in
  if info.cmt_source_digest <> Some digest then failwith "source digest mismatch";
  let stdlib = Digest.BLAKE128.of_hex "5debf066d2f080eabc33d8b71099252f" in
  begin match List.assoc_opt "Stdlib" info.cmt_imports with
  | Some (Some crc) when crc = stdlib -> ()
  | None when allow_no_stdlib -> ()
  | _ -> failwith "requires the pinned Stdlib interface"
  end;
  info, digest

let export binding cmt source =
  let info, digest = annotation ~allow_no_stdlib:false cmt source in
  match info.cmt_annots with
  | Cmt_format.Implementation structure ->
      let term = Translation.structure ~binding structure in
      Printf.printf "// OCaml %s, source BLAKE128 %s\n%s\n"
        Sys.ocaml_version (Digest.BLAKE128.to_hex digest) term
  | _ -> failwith "expected an implementation annotation"

let rec annotations = function
  | cmt :: source :: rest -> annotation ~allow_no_stdlib:true cmt source :: annotations rest
  | [] -> []
  | _ -> failwith "expected annotation/source pairs"

let () =
  try
    match Array.to_list Sys.argv with
    | _ :: "--dependencies" :: (_ :: _ as args) -> Ledger.print (annotations args)
    | [_; cmt; source] -> export None cmt source
    | [_; "--value"; name; cmt; source] -> export (Some name) cmt source
    | _ -> prerr_endline "usage: cmt_to_graded [--value name] implementation.cmt source.ml | --dependencies (annotation source)+"; exit 2
  with exn -> prerr_endline (Printexc.to_string exn); exit 1
