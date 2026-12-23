(** Batch checking uses the same immutable document and kernel boundaries as
    editor clients. File resolution is explicit and does not depend on cwd opens. *)
open Graded

(* Each command's synopsis; a usage error shows only its command's. *)
let synopsis = function
  | "check" ->
      "graded_cli check [--root DIRECTORY] [--jobs N] [--ml-sdk DIRECTORY] [--ocamlc PROGRAM] [--ml-timeout SECONDS] \
       [--require-documentation] [--format text|json] [--trace[=spans|events]] [--profile] \
       [--lemma NAME | --lemma-basename NAME | --at THEORY.NAME:LINE] [--json FILE] [--trace-nodes N] \
       [--live SECONDS] [--timeout SECONDS] THEORY.NAME..."
  | "book" -> Book_command.synopsis
  | "html" ->
      "graded_cli html [--root DIRECTORY] --output DIRECTORY [--publication-output DIRECTORY] [--jobs N] [--render-jobs N] [--tikz-jobs N] \
       [--require-documentation] [--validate-library] THEORY.NAME..."
  | "audit" -> "graded_cli audit premises|context|imports|tags [--root DIRECTORY] [--jobs N] [--against LIST.tsv] THEORY.NAME..."
  | "style" -> "graded_cli style [--fix] [--root DIRECTORY] [--jobs N] FILE..."
  | "export" -> Export_command.synopsis
  | "evidence" -> Evidence_command.synopsis
  | "sat" -> Sat_command.synopsis
  | "smtlib" -> Smtlib_command.synopsis
  | "publish" -> Site_command.publish_synopsis
  | _ ->
      "graded_cli check|html|book|publish|audit|style|export|evidence|sat|smtlib [OPTION...], \
       and graded_cli COMMAND --help for a command's options"

(** What [--trace], [--profile] and their companions ask for. *)
type tracing = {
  mutable level : Proof_trace.level option;  (** [--trace]: record, and print the span tree. *)
  mutable profile : bool;
  mutable lemma : string option;  (** [--lemma]: a declaration's full name. *)
  mutable basename : string option;  (** [--lemma-basename]: the last component of a declaration's name. *)
  mutable at : (string * int) option;
  mutable json : string option;
  mutable nodes : int;
  mutable live : float option;
  mutable timeout : float option;
}

let tracing = {level = None; profile = false; lemma = None; basename = None; at = None; json = None; nodes = 20_000;
               live = None; timeout = None}

let recording () = Option.is_some tracing.level || tracing.profile

(** What [check] prints: the report for people, or one JSON document for programs. *)
type format = Text | Json

let format = ref Text

(* [--trace] takes its level after [=], which [Arg] cannot express beside
   the bare flag, so it is read off the command line first. *)
let take_trace_flag argv =
  Array.of_list (List.filter (fun argument ->
      if argument = "--trace" then (tracing.level <- Some Proof_trace.Events; false)
      else if String.starts_with ~prefix:"--trace=" argument then (
        let value = String.sub argument 8 (String.length argument - 8) in
        (match Proof_trace.level_of_string value with
         | Some level -> tracing.level <- Some level
         | None -> raise (Runtime_options.Usage (Printf.sprintf "--trace takes spans or events, not %S" value)));
        false)
      else true) (Array.to_list argv))

let at_argument text =
  match String.rindex_opt text ':' with
  | Some index ->
      let theory = String.sub text 0 index and line = String.sub text (index + 1) (String.length text - index - 1) in
      (match int_of_string_opt line with
       | Some line when line >= 1 -> tracing.at <- Some (theory, line)
       | _ -> raise (Runtime_options.Usage "--at takes THEORY.NAME:LINE with a positive line"))
  | None -> raise (Runtime_options.Usage "--at takes THEORY.NAME:LINE")

let dump_snapshot heading =
  Heartbeat.write (String.concat "\n" (heading :: List.map (fun line -> "  " ^ line) (Proof_trace.snapshot ())) ^ "\n")

let style = Check_output.style

let theory_name argument =
  try Theory_name.namespace (Theory_name.of_string argument) with Graded.Refusal.Refused _ ->
    raise (Runtime_options.Usage (Printf.sprintf "invalid theory name %S: a theory name is one or more dot-separated \
                                                   components, each beginning with an uppercase letter, such as Example or Example.Theory" argument))

let print_json json =
  print_endline (Graded_wire.Json.encode ~max_bytes:(256 * 1024 * 1024) ~max_depth:256 json)

let check ~format ~require_documentation (options : Runtime_options.t) names =
  let setup = Runtime_options.setup options in
  let {Runtime_options.workspace; base; read; display; backend; _} = setup in
  let name, read = Runtime_options.roots read names in
  let named theory = List.exists (fun named -> Theory_name.to_string named = Theory_name.to_string theory) names in
  (* The theory several names are loaded through is none of them, and is not shown. *)
  let shown theory = named theory || Theory_name.to_string theory <> Theory_name.to_string name in
  let color = Check_output.use_color () in
  let active = Atomic.make [] in
  (* Times are seconds since the check started, on the monotonic clock. *)
  let heartbeat = Heartbeat.start () in
  let rec update change = let before = Atomic.get active in
    if not (Atomic.compare_and_set active before (change before)) then update change in
  let on_activity (activity : Theory_loader.activity) =
    Heartbeat.reported heartbeat;
    match activity with
    | Checking theory | Checked theory | Commands (theory, _, _) when not (shown theory) -> ()
    | Checking theory ->
        update (List.cons theory);
        Stderr_line.print (style color "36" "checking" ^ " " ^ Graded_editor.Workspace.file theory)
    | Checked theory ->
        update (List.filter (fun other -> Theory_name.to_string other <> Theory_name.to_string theory));
        Stderr_line.print (style color "32" "checked" ^ " " ^ Graded_editor.Workspace.file theory)
    | Finished theory -> update (List.filter (fun other -> Theory_name.to_string other <> Theory_name.to_string theory))
    | Commands (theory, count, _) when count > 0 && count mod 25 = 0 ->
        Stderr_line.print (Printf.sprintf "  %d declarations checked in %s" count (Graded_editor.Workspace.file theory))
    | Discovering _ | Closure _ | Commands _ | Queued _ | Check_failed _ | Surveying _ | Waiting _ | Acquired _ | Awaiting _
    | Warned _ -> () in
  let timed_out = Atomic.make false in
  let reports = ref [] and reports_lock = Mutex.create () in
  let select_theory range =
    match Graded_editor.Workspace.name_of_uri workspace (Source.uri range.Source.source) with
    | theory -> Some theory
    | exception exn when not (Control_exception.is_control exn) -> None in
  let line_of range offset = (Source.position range.Source.source offset).line + 1 in
  let in_named range = Option.fold ~none:false ~some:named (select_theory range) in
  (* A declaration's full name is its theory's followed by its own. *)
  let select_range ~name range = match tracing.lemma, tracing.basename, tracing.at with
    | Some lemma, _, _ ->
        (match select_theory range with
         | Some theory -> named theory && Theory_name.to_string theory ^ "." ^ name = lemma
         | None -> false)
    | None, Some basename, _ ->
        let last = match String.rindex_opt name '.' with
          | Some i -> String.sub name (i + 1) (String.length name - i - 1) | None -> name in
        last = basename && in_named range
    | None, None, Some (theory, line) ->
        (match select_theory range with
         | Some found -> Theory_name.to_string found = theory
                         && line_of range range.start <= line && line <= line_of range range.stop
         | None -> false)
    | None, None, None -> in_named range in
  let select ~name ~location = Option.fold ~none:false ~some:(select_range ~name) (Trace_location.range location) in
  if recording () then
    Proof_trace.configure (Some {
        request_level = Option.value ~default:Proof_trace.Spans tracing.level;
        max_nodes = tracing.nodes; select;
        deliver = (fun report -> Mutex.protect reports_lock (fun () -> reports := report :: !reports))});
  let cancelled () = Atomic.get timed_out in
  let control = Search_control.start {Search_control.default with cancelled} in
  (* Written by the heartbeat's domain. *)
  let last_live = Atomic.make 0. in
  let on_tick now =
    (match tracing.timeout with
     | Some limit when now >= limit && not (Atomic.get timed_out) ->
         dump_snapshot (Printf.sprintf "graded_cli: timed out after %.1f s; the automation was here:" now);
         Atomic.set timed_out true
     | _ -> ());
    match tracing.live with
    | Some interval when now -. Atomic.get last_live >= interval ->
        Atomic.set last_live now;
        dump_snapshot (Printf.sprintf "live trace at %.1f s:" now)
    | _ -> () in
  let quiet _ =
    let work = match Atomic.get active with
      | [] -> "the import closure"
      | [theory] -> Graded_editor.Workspace.file theory
      | theory :: rest -> Printf.sprintf "%s (+%d other theories)" (Graded_editor.Workspace.file theory) (List.length rest) in
    Heartbeat.write (Printf.sprintf "  %s %s; memory: %s\n" (style color "36" "still checking") work (Heartbeat.memory ())) in
  (* A timeout or live view needs a finer tick than the heartbeat's;
     [kill -USR1] shows where the automation is at any moment. *)
  let tick = List.fold_left min 5. (List.filter_map Fun.id [tracing.timeout; tracing.live]) in
  let checked = Fun.protect ~finally:(fun () -> Proof_trace.configure None) @@ fun () ->
    Heartbeat.watch heartbeat ~tick ~on_tick ~quiet
      ~request:(fun now -> dump_snapshot (Printf.sprintf "graded_cli: at %.1f s the automation is here:" now))
      (fun () ->
         try Theory_loader.check ~jobs:options.jobs ~control ~backend:(backend ()) ~on_activity
               (Theory_loader.create ?verifier:(Runtime_options.verifier setup) base) ~read name
         with Search_control.Cancelled ->
           Error (Diagnostic.error ~code:Diagnostic.Check_timeout ~phase:Diagnostic.Internal
                    (Source.whole (Source.make ~uri:(Graded_editor.Workspace.file (List.hd names)) ~version:0 ""))
                    (Printf.sprintf "checking was cancelled after the %.1f s timeout" (Option.value ~default:0. tracing.timeout)))) in
  Runtime_options.report_artefacts setup;
  let title = String.concat ", " (List.map Theory_name.to_string names) in
  (* A selection that matched nothing traced nothing, which fails the run. *)
  let unmatched = ref false in
  let print_reports theory =
    let reports = List.sort (fun (a : Proof_trace.report) (b : Proof_trace.report) ->
        let range (report : Proof_trace.report) = Option.bind report.location Trace_location.range in
        match range a, range b with
        | Some a, Some b -> Source.compare_range a b
        | _ -> 0) !reports in
    if recording () then begin
      let names = match theory with
        | Some theory -> Proof_profile.names (List.map (fun (fact : Theory.fact) ->
            Ident.to_string fact.name, fact.theorems) (Theory.facts theory))
        | None -> Proof_profile.no_names in
      let selected = Option.is_some tracing.lemma || Option.is_some tracing.basename || Option.is_some tracing.at in
      let troubled (report : Proof_trace.report) = match report.root.outcome with
        | Proof_trace.Succeeded -> false | _ -> true in
      let costliest = List.sort (fun (a : Proof_trace.report) (b : Proof_trace.report) ->
          compare b.root.steps a.root.steps) reports in
      if reports = [] then begin
        unmatched := true;
        prerr_endline "graded_cli: no declaration matched the trace selection"
      end
      else if not selected then begin
        Printf.printf "Profile of %d declarations in %s, the costliest first:\n" (List.length reports) title;
        List.iteri (fun i (report : Proof_trace.report) ->
            if i < 20 then Printf.printf "  %9d steps %8.3f s  %s %s%s\n" report.root.steps report.root.seconds
                report.root.label (if report.root.location = "" then "" else "(" ^ report.root.location ^ ")")
                (if troubled report then " — " ^ Proof_profile.headline report else "")) costliest
      end;
      let detailed = if selected then reports
        else List.filteri (fun i _ -> i < 3) costliest
             @ List.filter (fun report -> troubled report && not (List.memq report (List.filteri (fun i _ -> i < 3) costliest))) reports in
      List.iter (fun report ->
          print_newline ();
          print_string (Proof_profile.text ~names ~tree:(tracing.level = Some Proof_trace.Events)
                          ~max_lines:(if selected then 400 else 120) report)) detailed;
      Option.iter (fun path ->
          let json = Graded_wire.Json.Array (List.map (Proof_profile.json ~names) reports) in
          let text = Graded_wire.Json.encode ~max_bytes:(256 * 1024 * 1024) ~max_depth:256 json in
          Atomic_file.write path (text ^ "\n");
          Printf.printf "graded_cli: wrote %d trace reports to %s\n" (List.length reports) path) tracing.json;
      flush stdout
    end in
  match checked with
  | Error diagnostic ->
      print_reports None;
      let status = if Check_output.crashed diagnostic then 3 else 1 in
      (match format with
       | Text -> Format.eprintf "%a@." (Diagnostic.pp_pretty ~uri:display ~color) diagnostic
       | Json -> print_json (Check_output.json_report ~display ~theories:names ~exit_status:status ~checked:0
                               ~diagnostics:[diagnostic] ~blocked:[]));
      status
  | Ok (loader, closure) when format = Json ->
      let checked = List.filter_map (fun (theory, (entry : Theory_loader.entry)) ->
          if shown theory then entry.checked else None) (Theory_loader.entries loader) in
      let collected = List.map (Check_output.collect ~require_documentation) checked in
      let failed, blocked = Check_output.partition (List.filter (fun (theory, _) -> shown theory) closure) in
      let missing = List.fold_left (fun total (_, warned) -> total + warned.Check_output.undocumented) 0 collected in
      let status = if failed <> [] then (if List.exists (fun (_, diagnostic) -> Check_output.crashed diagnostic) failed then 3 else 1)
        else if missing > 0 then 1 else 0 in
      print_json (Check_output.json_report ~display ~theories:names ~exit_status:status ~checked:(List.length checked)
                    ~diagnostics:(List.concat_map fst collected @ List.map snd failed) ~blocked);
      status
  | Ok (loader, closure) ->
      let entries = Theory_loader.entries loader in
      let checked = List.filter_map (fun (theory, (entry : Theory_loader.entry)) ->
          if shown theory then Option.map (fun checked -> theory, checked) entry.checked else None) entries in
      (* The profile names facts from the theory named, when only one is. *)
      print_reports (match names with
          | [only] -> Option.map (fun (_, (checked : Theory_document.checked)) -> checked.theory)
                        (List.find_opt (fun (theory, _) -> Theory_name.to_string theory = Theory_name.to_string only) checked)
          | _ -> None);
      let plural count one many = Printf.sprintf "%d %s" count (if count = 1 then one else many) in
      (* Every theory checked reports its own warnings, in name order; then
         every failure, each independent of the others, and the theories it
         kept from being checked, in canonical order. *)
      let missing = (Check_output.warnings ~display ~color ~require_documentation checked).undocumented in
      let failed, blocked = Check_output.failures ~display ~color (List.filter (fun (theory, _) -> shown theory) closure) in
      let results = List.fold_left (fun count (_, (checked : Theory_document.checked)) ->
          count + List.length (List.filter (fun (result : Theory_document.result) -> Option.is_some result.theorem) checked.results))
          0 checked in
      (* A count of nothing is left out of what is said. *)
      let summary = if checked = [] then None else
          Some (Printf.sprintf "%s: %s checked%s" title (plural (List.length checked) "theory" "theories")
                  (if results = 0 then "" else ", with " ^ plural results "theorem result" "theorem results")) in
      if failed <> [] then (
        Printf.eprintf "graded_cli: %s failed%s%s\n" (plural (List.length failed) "theory" "theories")
          (if blocked = [] then "" else " and " ^ plural (List.length blocked) "theory" "theories" ^ " not checked")
          (Option.fold ~none:"" ~some:(fun summary -> "; " ^ summary) summary);
        if List.exists (fun (_, diagnostic) -> Check_output.crashed diagnostic) failed then 3 else 1)
      else if missing > 0 then (
        Printf.eprintf "graded_cli: %d declaration%s without documentation\n" missing (if missing = 1 then "" else "s");
        1)
      else (Printf.printf "Checked %s.\n" (Option.value ~default:title summary); if !unmatched then 1 else 0)

(* The commands whose own options each option is, beyond those every command
   takes. An option of another command is a usage error, not a setting
   silently ignored. *)
let owners = [
  "--require-documentation", ["check"; "html"]; "--format", ["check"]; "--trace", ["check"]; "--profile", ["check"]; "--lemma", ["check"];
  "--lemma-basename", ["check"]; "--at", ["check"]; "--json", ["check"]; "--trace-nodes", ["check"]; "--live", ["check"];
  "--timeout", ["check"]; "--output", ["html"]; "--publication-output", ["html"]; "--render-jobs", ["html"]; "--tikz-jobs", ["html"];
  "--validate-library", ["html"]; "--against", ["audit"]]

let refuse_others command argv =
  Array.iteri (fun index argument ->
      let key = match String.index_opt argument '=' with Some at -> String.sub argument 0 at | None -> argument in
      match List.assoc_opt key owners with
      | Some commands when index > 0 && not (List.mem command commands) ->
          let owner = if key = "--against" then "audit tags" else String.concat " and " commands in
          raise (Runtime_options.Usage (key ^ " applies only to " ^ owner))
      | _ -> ()) argv

(* Rewrite a file with what [Style.fix] corrects, replacing it whole. *)
let fix_style path =
  let text = In_channel.with_open_bin path In_channel.input_all in
  match Style.fix text with
  | Error message -> Printf.eprintf "%s: cannot fix the style: %s\n" path message; false
  | Ok fixed ->
      if fixed <> text then Atomic_file.write path fixed;
      true

let style_files ~fix (options : Runtime_options.t) files =
  let failed = ref false and wired = ref [] in
  (* Keep each root's checked imports between files, while every target remains
     pinned to the snapshot the style rules read. *)
  let roots = Hashtbl.create 4 in
  let root_state root =
    (* Equivalent spellings and symlinks name the same workspace and must
       share its checked import cache. *)
    let root = Unix.realpath root in
    match Hashtbl.find_opt roots root with
    | Some state -> state
    | None ->
        let setup = Runtime_options.setup {options with root} in
        let state = setup, ref (Theory_loader.create ?verifier:(Runtime_options.verifier setup) setup.base) in
        Hashtbl.add roots root state;
        state in
  List.iter (fun path ->
      if fix && not (fix_style path) then failed := true;
      let absolute = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
      (* [read_path] records its argument as a file URI. Canonicalise first:
         relative or dot-segment paths are not valid workspace URIs. Keep the
         original spelling for diagnostics. *)
      let absolute = try Unix.realpath absolute with Unix.Unix_error _ -> absolute in
      match Graded_editor.Workspace.read_path absolute with
      | Error message -> failed := true; Printf.eprintf "%s: %s\n" path message
      | Ok source ->
          let findings = Style.check_file (Source.text source) in
          List.iter (fun (line, message) -> Printf.eprintf "%s:%d: %s\n" path line message) findings;
          if findings <> [] then failed := true;
          (* Advice is reported and never fails the check. *)
          List.iter (fun (line, message) -> Printf.eprintf "%s:%d: advice: %s\n" path line message)
            (Style.advice (Source.text source));
          (match Theory_syntax.parse source with
           | Error _ -> ()  (* The source-style pass already reported it. *)
           | Ok document ->
               let root = if List.mem "--root" options.given then options.root else
                   let depth = List.length (Theory_name.components document.name) in
                   let rec parent n directory = if n = 0 then directory else parent (n - 1) (Filename.dirname directory) in
                   parent depth absolute in
               try
                 let setup, loader = root_state root in
                 let actual = Graded_editor.Workspace.name_of_uri setup.workspace (Source.uri source) in
                 if Theory_name.to_string actual <> Theory_name.to_string document.name then
                   (failed := true; Printf.eprintf "%s: theory name does not match its path\n" path)
                 else (
                   wired := (Unix.realpath root, Theory_name.to_string actual) :: !wired;
                   let read name = if Theory_name.to_string name = Theory_name.to_string actual then Ok source else setup.read name in
                   let jobs = if List.mem "--jobs" options.given then options.jobs else 2 in
                   (match Theory_loader.load ~jobs ~backend:(setup.backend ()) !loader ~read actual with
                    | Error diagnostic -> failed := true; Printf.eprintf "%s\n" (Diagnostic.to_string diagnostic)
                    | Ok (loaded, entry) ->
                        loader := Theory_loader.retain ~previous:!loader loaded;
                        (match entry.checked with
                         | None -> failed := true; Printf.eprintf "%s: no checked document available\n" path
                         | Some checked ->
                             let findings = Style.check_checked checked in
                             List.iter (fun (line, message) -> Printf.eprintf "%s:%d: %s\n" path line message) findings;
                             if findings <> [] then failed := true)))
               with
               | Invalid_argument message -> failed := true; Printf.eprintf "%s: %s\n" path message
               | Unix.Unix_error (error, _, _) ->
                   failed := true; Printf.eprintf "%s: %s\n" path (Unix.error_message error))) files;
  (* In a library, each file's directory owner must export it, once per
     root however many of its files are named. *)
  List.iter (fun root ->
      if Graded_editor.Library_wiring.is_library root then (
        let tree = Graded_editor.Library_wiring.disk root in
        let names = List.filter_map (fun (other, name) -> if other = root then Some name else None) !wired in
        match Graded_editor.Library_wiring.audit_change ~before:tree ~after:tree names with
        | [] -> ()
        | defects -> failed := true; List.iter (fun defect -> Printf.eprintf "%s: %s\n" root defect) defects))
    (List.sort_uniq String.compare (List.map fst !wired));
  Hashtbl.iter (fun _ (setup, _) -> Runtime_options.report_artefacts setup) roots;
  if !failed then 1 else 0

let () =
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  let command = if Array.length Sys.argv > 1 then Sys.argv.(1) else "" in
  let usage = synopsis command in
  let workload = match command with "sat" | "smtlib" -> Runtime_options.Solving | _ -> Checking in
  Runtime_options.main ~program:"graded_cli" ~workload ~usage (fun () ->
      if String.equal command "book" then Book_command.run ()
      else if String.equal command "export" then Export_command.run ()
      else if String.equal command "evidence" then Evidence_command.run ()
      else if String.equal command "sat" then Sat_command.run ()
      else if String.equal command "smtlib" then Smtlib_command.run ()
      else if String.equal command "publish" then Site_command.publish ()
      else if String.equal command "style" then begin
        let fix = ref false in
        let extra = ["--fix", Arg.Set fix,
                     " First rewrite each file with every finding that its source determines corrected"] in
        let options, arguments = Runtime_options.parse ~extra ~usage () in
        match arguments with
        | "style" :: (_ :: _ as files) -> style_files ~fix:!fix options files
        | _ -> raise (Runtime_options.Usage "style requires at least one file")
      end else begin
      let require_documentation = ref false and validate_library = ref false and output = ref None and publication_output = ref None and against = ref None in
      let render_jobs = ref 1 and tikz_jobs = ref 1 in
      let jobs name cell value =
        if value < 1 then raise (Runtime_options.Usage (name ^ " must be positive"));
        cell := value in
      let positive name value = if not (Float.is_finite value) || value <= 0. then
          raise (Runtime_options.Usage (name ^ " must be positive and finite")); value in
      let known = List.mem command ["check"; "html"; "audit"] in
      (* A misspelt command is named before any option it would not take. *)
      if not known && command <> "" && not (String.starts_with ~prefix:"-" command) then
        raise (Runtime_options.Usage (Printf.sprintf "unknown command %S" command));
      if known then refuse_others command Sys.argv;
      let argv = take_trace_flag Sys.argv in
      let options = [
        "--require-documentation", Arg.Set require_documentation,
        " Fail unless every theory and declaration checked is documented";
        "--validate-library", Arg.Set validate_library,
        " Validate all sources beneath --root, documentation, warnings and statement round trips before publishing";
        "--format", Arg.String (function
          | "text" -> format := Text
          | "json" -> format := Json
          | other -> raise (Runtime_options.Usage (Printf.sprintf "--format takes text or json, not %S" other))),
        "FORMAT Print the result as text (default) or as one JSON document on standard output: every diagnostic as the language server \
         publishes it, with its file, and the theories not checked";
        "--trace[=LEVEL]", Arg.Unit ignore,
        " Trace the automation of the theories' declarations and print the span tree; LEVEL is spans or events (default)";
        "--profile", Arg.Unit (fun () -> tracing.profile <- true),
        " Profile the automation of the theories' declarations: steps and time per method, rule and search";
        "--lemma", Arg.String (fun name -> tracing.lemma <- Some name),
        "NAME Trace or profile only the declaration whose full name is NAME, such as Data.List.Basic.map_identity";
        "--lemma-basename", Arg.String (fun name -> tracing.basename <- Some name),
        "NAME Trace or profile only the declarations whose name ends in the component NAME, such as map_identity";
        "--at", Arg.String at_argument, "THEORY.NAME:LINE Trace or profile only the declaration at LINE of THEORY.NAME";
        "--json", Arg.String (fun path -> tracing.json <- Some path), "FILE Also write the trace reports as JSON to FILE";
        "--trace-nodes", Arg.Int (fun n -> if n < 1 then raise (Runtime_options.Usage "--trace-nodes must be positive");
                                     tracing.nodes <- n), "N Spans and events kept per declaration (default 20000)";
        "--live", Arg.Float (fun value -> tracing.live <- Some (positive "--live" value)),
        "SECONDS Print where the automation is every SECONDS";
        "--timeout", Arg.Float (fun value -> tracing.timeout <- Some (positive "--timeout" value)),
        "SECONDS Cancel the check after SECONDS, printing where the automation was";
        "--output", Arg.String (fun path -> output := Some path), "DIRECTORY Write the site into DIRECTORY";
        "--publication-output", Arg.String (fun path -> publication_output := Some path),
        "DIRECTORY The site's final place, when --output is a stage that is typeset before it is published";
        "--render-jobs", Arg.Int (jobs "--render-jobs" render_jobs),
        "N Maximum concurrent page writers in the renderer, which holds no checked theory (default 1)";
        "--tikz-jobs", Arg.Int (jobs "--tikz-jobs" tikz_jobs),
        "N Maximum concurrent TikZ toolchains during documentation rendering (default 1)";
        "--against", Arg.String (fun path -> against := Some path),
        "LIST.tsv Compare the tags with the list's entries: catalogue key, MSC code, MSC area, theorem name"] in
      (* Each command takes, and its help lists, only its own options. *)
      let extra = List.filter (fun (key, _, _) ->
          known && List.mem command (List.assoc (List.hd (String.split_on_char '[' key)) owners)) options in
      let options, arguments = Runtime_options.parse ~argv ~usage ~extra () in
      let selections = List.filter Fun.id [Option.is_some tracing.lemma; Option.is_some tracing.basename; Option.is_some tracing.at] in
      if List.length selections > 1 then
        raise (Runtime_options.Usage "--lemma, --lemma-basename and --at each select what is traced; give only one");
      if (selections <> [] || Option.is_some tracing.json) && not (recording ()) then tracing.profile <- true;
      if !format = Json && recording () then
        raise (Runtime_options.Usage "--format json cannot be combined with --trace, --profile, --lemma, --lemma-basename, --at or --json, which print their own reports");
      let names theories = List.map theory_name theories in
      (* Which options a command takes is decided by its being first. *)
      (match arguments with
       | first :: _ when not known && List.mem first ["check"; "html"; "audit"] ->
           raise (Runtime_options.Usage (Printf.sprintf "the command %s comes first, before every option" first))
       | _ -> ());
      match arguments with
      | ["check"] -> raise (Runtime_options.Usage "check requires at least one theory name")
      | "check" :: theories -> check ~format:!format ~require_documentation:!require_documentation options (names theories)
      | "html" :: theories ->
          (match !output, theories with
           | None, _ -> raise (Runtime_options.Usage "html requires --output DIRECTORY")
           | Some _, [] -> raise (Runtime_options.Usage "html requires at least one theory name")
           | Some output, theories ->
               Site_command.run options ~output ?publication_output:!publication_output ~require_documentation:!require_documentation
                 ~validate_library:!validate_library ~render_jobs:!render_jobs ~tikz_jobs:!tikz_jobs (names theories))
      | "audit" :: mode :: (_ :: _ as theories) ->
          let mode = match mode with
            | "premises" -> Audit.Premises
            | "context" -> Audit.Context
            | "imports" -> Audit.Imports
            | "tags" -> Audit.Tags
            | _ -> raise (Runtime_options.Usage "audit takes premises, context, imports or tags") in
          if mode <> Audit.Tags && Option.is_some !against then
            raise (Runtime_options.Usage "--against applies only to audit tags");
          Audit.run ?against:!against options mode (names theories)
      | "audit" :: _ -> raise (Runtime_options.Usage "audit takes a mode, premises, context, imports or tags, and theory names")
      | [] ->
          raise (Runtime_options.Usage
                   "a command is required: check, html, book, publish, audit, style, export, \
                    evidence, sat or smtlib")
      | command :: _ -> raise (Runtime_options.Usage (Printf.sprintf "unknown command %S" command))
      end)
