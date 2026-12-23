let entry path line =
  match String.index_opt line ' ' with
  | Some 64 -> String.sub line 65 (String.length line - 65), String.sub line 0 64
  | Some _ | None -> failwith (Printf.sprintf "%s: not a digest and a constant's name: %s" path line)

let () =
  print_string "let tables = [\n";
  List.iter (fun path ->
      let lines = In_channel.with_open_bin path In_channel.input_all |> String.split_on_char '\n'
                  |> List.filter (fun line -> line <> "") in
      Printf.printf "  %S, [\n" (Filename.remove_extension (Filename.basename path));
      List.iter (fun line -> let name, digest = entry path line in Printf.printf "    %S, %S;\n" name digest) lines;
      print_string "  ];\n") (List.tl (Array.to_list Sys.argv));
  print_string "]\n"
