(** Merge recorded benchmark runs into one summary. *)
module Json = Graded_wire.Json

let () =
  let rec parse timeout label summary statuses files = function
    | "--timeout" :: value :: rest -> parse (Some (float_of_string value)) label summary statuses files rest
    | "--label" :: text :: rest -> parse timeout text summary statuses files rest
    | "--summary" :: path :: rest -> parse timeout label (Some path) statuses files rest
    | "--statuses" :: path :: rest -> parse timeout label summary (Some path) files rest
    | path :: rest -> parse timeout label summary statuses (path :: files) rest
    | [] -> timeout, label, summary, statuses, List.rev files in
  let timeout, label, summary_path, statuses, files =
    parse None "recorded runs" None None [] (List.tl (Array.to_list Sys.argv)) in
  let timeout = match timeout, files with
    | Some timeout, _ :: _ -> timeout
    | _ -> prerr_endline "usage: bench_summary.exe --timeout S [--label TEXT] [--summary FILE] \
                          [--statuses FILE] RECORDS.jsonl ..."; exit 2 in
  let statuses = Option.map Bench_report.read_statuses statuses in
  let records = List.concat_map (fun path ->
      In_channel.with_open_bin path In_channel.input_lines
      |> List.filter (fun line -> String.trim line <> "")
      |> List.map (fun line -> Json.parse ~max_bytes:(1 lsl 24) line)) files in
  let summary = Bench_report.summary ?statuses ~label ~timeout records in
  Option.iter (fun path -> Out_channel.with_open_bin path (fun channel ->
      output_string channel (Json.encode summary ^ "\n"))) summary_path;
  Bench_report.print_table summary
