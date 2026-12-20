(* Write the record of the Arm specification's agreement with its
   translation (Sail_specification), from the repository root, which is the
   current directory. make sail-arm-record runs it once make sail-arm-check
   has found the committed theories equal to the translation, and nothing
   else should. *)
let () =
  if not (Sys.file_exists (Filename.dirname Sail_specification.manifest)) then begin
    prerr_endline "record_sail_specification: run it from the repository root";
    exit 2
  end;
  Out_channel.with_open_bin Sail_specification.manifest (fun channel ->
    output_string channel (Sail_specification.text ~root:"."))
