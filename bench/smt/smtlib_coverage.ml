(** Elaborate SMT-LIB scripts with the generated Graded front end, without
    solving; see smtlib_coverage.mli. *)
module Json = Graded_wire.Json
module Generated = Smt_solve.Generated
module Script = Generated.Logic.SMT.SMTLIB.Elaboration.Script
module Elaboration = Smt_solve.Elaboration
module Responses = Generated.Logic.SMT.SMTLIB.Responses

type options = { seconds : float; jobs : int; output : string option }

let number value = Json.Number (Printf.sprintf "%.6g" value)

(* The logic and family of a script below a root laid out as
   ROOT/LOGIC/FAMILY/.../FILE, or the enclosing directory otherwise. *)
let place root path =
  let prefix = if String.ends_with ~suffix:"/" root then root else root ^ "/" in
  let relative =
    if String.starts_with ~prefix path then
      String.sub path (String.length prefix) (String.length path - String.length prefix)
    else path in
  match String.split_on_char '/' relative with
  | logic :: family :: _ :: _ -> logic, family
  | [logic; _] -> logic, ""
  | _ -> Filename.basename (Filename.dirname path), ""

(* The largest the major heap has been, in bytes. *)
let peak_heap_bytes () = (Gc.quick_stat ()).top_heap_words * (Sys.word_size / 8)

let elaborate options (root, path) =
  let text = In_channel.with_open_bin path In_channel.input_all in
  let logic, family = place root path in
  let deadline = Unix.gettimeofday () +. options.seconds in
  (* The generated code charges the work hook at its loop heads, so even
     building the byte string runs inside the monitored scope. *)
  let result, ticks, seconds = Smt_solve.monitored ~deadline (fun () ->
      let bytes = Smt_solve.bytes_of text in
      match Script.elaborate_script bytes with
      | Inr problem ->
          let facts = List.fold_left (fun most (query : Elaboration.check_query) ->
              max most (List.length query.query_facts)) 0 problem.queries in
          `Elaborated (List.length problem.queries, facts)
      | Inl error ->
          `Refused (error, Smt_solve.text_of (Responses.elaboration_error_text bytes error))) in
  let outcome = match result with
    | Some (`Elaborated (queries, facts)) ->
        ["outcome", Json.String "elaborated"; "queries", Json.integer queries;
         "facts", Json.integer facts]
    | Some (`Refused (error, message)) ->
        let name, offset = Smt_solve.error_name error in
        ["outcome", Json.String "refused"; "error", Json.String name;
         "text", Json.String (String.trim message)] @
        (match offset with
         | Some offset -> ["offset", Json.integer (Smt_solve.small offset)]
         | None -> [])
    | None -> ["outcome", Json.String "timeout"] in
  Json.Object (["file", Json.String path; "logic", Json.String logic; "family", Json.String family;
                "bytes", Json.integer (String.length text)] @ outcome @
               ["seconds", number seconds; "ticks", Json.integer ticks;
                "peak_heap_bytes", Json.integer (peak_heap_bytes ())])

let usage () =
  prerr_endline "usage: smtlib_coverage.exe [--seconds S] [--jobs N] [--output FILE] ROOT ...";
  exit 2

let parse arguments =
  let rec go options = function
    | "--seconds" :: value :: rest -> go {options with seconds = float_of_string value} rest
    | "--jobs" :: value :: rest -> go {options with jobs = int_of_string value} rest
    | "--output" :: path :: rest -> go {options with output = Some path} rest
    | argument :: _ when String.length argument > 1 && argument.[0] = '-' -> usage ()
    | [] -> usage ()
    | roots -> options, roots in
  go {seconds = 10.; jobs = 4; output = None} arguments

let () =
  let options, roots = parse (List.tl (Array.to_list Sys.argv)) in
  let scripts = List.concat_map (fun root ->
      List.filter_map (fun (instance : Bench_corpus.instance) ->
          if String.starts_with ~prefix:"._" (Filename.basename instance.path) then None
          else Some (root, instance.path))
        (Bench_corpus.of_paths ~extension:".smt2" [root])) roots in
  let output = match options.output with Some path -> open_out_bin path | None -> stdout in
  Bench_pool.run ~jobs:options.jobs ~limit:(Bench_pool.Wall (2. *. options.seconds +. 30.))
    ~task:(elaborate options) scripts
    ~on_result:(fun (root, path) record ->
        let record = match record with
          | Json.Object fields when not (List.mem_assoc "file" fields) ->
              let logic, family = place root path in
              Json.Object (["file", Json.String path; "logic", Json.String logic;
                            "family", Json.String family] @ fields)
          | record -> record in
        output_string output (Json.encode record ^ "\n");
        flush output);
  if output != stdout then close_out output
