(** Batch checking uses the same immutable document and kernel boundaries as
    editor clients. File resolution is explicit and does not depend on cwd opens. *)
open Graded

(* The commands, in the order the overview lists them: each one's name, its
   synopsis, which a usage error of the command shows, and what it does. *)
type command = { name : string; synopsis : string; summary : string }

let commands = [
  {name = "check"; summary = "Check theories and their imports from source, reporting every failure";
   synopsis =
     "graded_cli check [--root DIRECTORY] [--library-path DIRECTORY] [--jobs N] [--ml-sdk DIRECTORY] [--ocamlc PROGRAM] [--ml-timeout SECONDS] \
      [--workers N] [--worker-memory MIB] [--require-documentation] [--fork-proofs] [--locked] [--format text|json] [--trace[=spans|events]] [--profile] \
      [--lemma NAME | --lemma-basename NAME | --at THEORY.NAME:LINE] [--trace-json FILE] [--trace-nodes N] \
      [--live SECONDS] [--timeout SECONDS] THEORY.NAME..."};
  {name = "html"; summary = "Check theories and write the documentation site of what they export";
   synopsis =
     "graded_cli html [--root DIRECTORY] [--library-path DIRECTORY] --output DIRECTORY [--publication-output DIRECTORY] [--jobs N] [--render-jobs N] [--tikz-jobs N] \
      [--require-documentation] [--validate-library] [--documentation-url LIBRARY=ADDRESS] [THEORY.NAME...]"};
  {name = "book"; synopsis = Book_command.synopsis; summary = "Write the handbook's Markdown chapters as a site, loading no theory"};
  {name = "publish"; synopsis = Site_command.publish_synopsis; summary = "Install a complete staged site in place of a published one"};
  {name = "share"; summary = "Check theories and publish their images, or their library's pack, under an index a builder key signs, into a shared image store or a remote cache";
   synopsis =
     "graded_cli share (--to DIRECTORY [--pack] | --remote [--remote-cache URL]) --signing-key FILE [--root DIRECTORY] [--library-path DIRECTORY] [--jobs N] \
      [--artefacts cache|verify] [--artefact-cache DIRECTORY] [THEORY.NAME...]"};
  {name = "pack"; summary = "Check every theory of a library, reusing current images, and pack their images for loads to read";
   synopsis = "graded_cli pack [--root DIRECTORY] [--library-path DIRECTORY] [--jobs N] [--artefacts cache|verify] [--artefact-cache DIRECTORY]"};
  {name = "fetch"; synopsis = Library_command.fetch_synopsis;
   summary = "Fetch the libraries a library requires from library stores, verify their signed packs and record them in library.lock"};
  {name = "library"; synopsis = Library_command.synopsis;
   summary = "Publish a library's sources into a library store, or list the exports two versions of a library removed or restated"};
  {name = "audit"; summary = "Find premises, contexts or imports a proof does not need, or misshapen documentation tags";
   synopsis = "graded_cli audit premises|context|imports|tags [--root DIRECTORY] [--library-path DIRECTORY] [--jobs N] [--against LIST.tsv] THEORY.NAME..."};
  {name = "style"; synopsis = "graded_cli style [--fix] [--root DIRECTORY] [--jobs N] FILE...";
   summary = "Check theory files against the library's layout and style rules, fixing what their text determines"};
  {name = "export"; synopsis = Export_command.synopsis;
   summary = "Plan, generate or compare the OCaml and Rust export of an export profile's theories"};
  {name = "users"; synopsis = Users_command.synopsis;
   summary = "List the theories whose proofs called given methods, as the store of theory images records it"};
  {name = "evidence"; synopsis = Evidence_command.synopsis;
   summary = "Print, and check with the kernel, a native solver's answer to a registered problem"};
  {name = "sat"; synopsis = Sat_command.synopsis; summary = "Decide a DIMACS problem, writing a checked LRAT refutation on request"};
  {name = "smtlib"; synopsis = Smtlib_command.synopsis; summary = "Answer an SMT-LIB script, checking every answer it calls sat or unsat"}]

let find_command name = List.find_opt (fun command -> command.name = name) commands

let command_names = match List.rev_map (fun command -> command.name) commands with
  | last :: (_ :: _ as others) -> String.concat ", " (List.rev others) ^ " or " ^ last
  | [only] -> only
  | [] -> ""

let overview_synopsis = "graded_cli COMMAND [OPTION...], with graded_cli help COMMAND for a command's options"

(* Each command's synopsis; a usage error shows only its command's. *)
let synopsis name = match find_command name with
  | Some command -> command.synopsis
  | None -> overview_synopsis

(* What [graded_cli help] and [graded_cli --help] print. *)
let overview () =
  let width = List.fold_left (fun width command -> max width (String.length command.name)) 0 commands in
  print_string ("usage: " ^ overview_synopsis ^ "\n\nCommands:\n");
  List.iter (fun command -> Printf.printf "  %-*s  %s\n" width command.name command.summary) commands;
  print_string "\nEvery command also takes --version, which prints the release and build of this executable.\n"

(** What [--trace], [--profile] and their companions ask for. *)
type tracing = {
  mutable level : Proof_trace.level option;  (** [--trace]: record, and print the span tree. *)
  mutable profile : bool;
  mutable lemma : string option;  (** [--lemma]: a declaration's full name. *)
  mutable basename : string option;  (** [--lemma-basename]: the last component of a declaration's name. *)
  mutable at : (string * int) option;
  mutable json : string option;  (** [--trace-json]: where to write the reports as JSON. *)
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

(* Publish the images of a successful check into a shared store, with an
   index signed by the builder's key. *)
let share ~destination ~signing_key setup =
  match setup.Runtime_options.theory_images with
  | None -> raise (Runtime_options.Usage "share publishes theory images, so it needs --artefacts cache or verify")
  | Some images ->
      let publication = Theory_image.publish images ~signing_key ~destination in
      Printf.printf "Published %d images into %s (%d already there)%s%s.\n" publication.published destination publication.unchanged
        (if publication.foreign = 0 then "" else Printf.sprintf "; %d signed by other builders left out" publication.foreign)
        (match publication.index with Some index -> ", signed in " ^ index | None -> "; no index, since no image was ours");
      0

(* Pack the images of every theory of a library, once a successful check
   of them all has made their images current, into this store or, given a
   shared store and a signing key, into that store under the builder's
   signature. *)
let pack_images ?publish ~library ~library_digest names setup =
  match setup.Runtime_options.theory_images with
  | None -> raise (Runtime_options.Usage "a pack is made of theory images, so it needs --artefacts cache or verify")
  | Some images ->
      let wanted = Hashtbl.create (List.length names) in
      List.iter (fun name -> Hashtbl.replace wanted (Theory_name.to_string name) ()) names;
      let member = Hashtbl.mem wanted in
      let packing = match publish with
        | None -> Theory_image.pack images ~library ~library_digest ~member
        | Some (destination, signing_key) ->
            Theory_image.publish_pack images ~library ~library_digest ~member ~signing_key ~destination in
      let theories count = Printf.sprintf "%d theor%s" count (if count = 1 then "y" else "ies") in
      match packing.pack_file with
      | None ->
          let refused why names =
            Printf.eprintf "graded_cli: library %s is not packed: %s %s: %s\n%!" library (theories (List.length names)) why
              (String.concat ", " names) in
          if packing.unpacked <> [] then refused "without a current image" packing.unpacked;
          if packing.foreign_theories <> [] then refused "with only images another builder signed" packing.foreign_theories;
          1
      | Some file ->
          let packed = List.length packing.packed_theories in
          let without = List.length names - packed in
          Printf.printf "%s %d image%s of %s of library %s %s%s.\n"
            (if Option.is_some publish then "Published" else "Packed") packing.pack_members
            (if packing.pack_members = 1 then "" else "s") (theories packed) library
            (if Option.is_some publish then "as the signed pack " ^ file else "into " ^ file)
            (if without = 0 then ""
             else Printf.sprintf "; %s no image, and every load checks %s from source" (theories without)
                 (if without = 1 then "it" else "them"));
          (match packing.library_interface with
           | Some {view; digest} ->
               Printf.printf "Library %s has the interface digest %s over its %s.\n" library (Digest.BLAKE256.to_hex digest) view
           | None ->
               Printf.printf "Library %s has no interface digest, since %s %s none: %s.\n" library
                 (theories (List.length packing.uninterfaced))
                 (if List.length packing.uninterfaced = 1 then "has" else "have")
                 (String.concat ", " packing.uninterfaced));
          0

(* Publish the pack of every theory of a library, once a successful check
   of them all has made their images current, into the remote cache under
   the key of the library's inputs, signed by the builder's key. *)
let remote_pack_images ~cache ~signing_key ~library ~library_digest names setup =
  match setup.Runtime_options.theory_images, Runtime_options.remote_key setup library with
  | None, _ | _, None -> raise (Runtime_options.Usage "a pack is made of theory images, so it needs --artefacts cache or verify")
  | Some images, Some key ->
      let wanted = Hashtbl.create (List.length names) in
      List.iter (fun name -> Hashtbl.replace wanted (Theory_name.to_string name) ()) names;
      let publication = Theory_image.publish_remote images cache ~key ~library ~library_digest ~member:(Hashtbl.mem wanted)
          ~signing_key in
      let packing = publication.packing in
      let theories count = Printf.sprintf "%d theor%s" count (if count = 1 then "y" else "ies") in
      match packing.pack_identity with
      | None ->
          let refused why names =
            Printf.eprintf "graded_cli: library %s is not published: %s %s: %s\n%!" library (theories (List.length names)) why
              (String.concat ", " names) in
          if packing.unpacked <> [] then refused "without a current image" packing.unpacked;
          if packing.foreign_theories <> [] then refused "with only images another builder signed" packing.foreign_theories;
          1
      | Some identity ->
          Printf.printf "Published %d image%s of %s of library %s as the signed pack %s into the remote cache %s under the key %s \
                         (%d files written, %d there already).\n"
            packing.pack_members (if packing.pack_members = 1 then "" else "s") (theories (List.length packing.packed_theories))
            library identity (Remote_cache.to_string cache) key publication.uploaded publication.present;
          0

let check ?finish ?exactness ?setup ?(reported = fun _ -> false) ~format ~require_documentation ~fork_proofs ~locked
    (options : Runtime_options.t) names =
  let given_setup = setup in
  let setup = match setup with
    | Some setup -> setup
    | None -> let setup = Runtime_options.setup options in Runtime_options.lock ~locked setup; setup in
  let {Runtime_options.workspace; base; read; display; backend; _} = setup in
  let name, read, admit = Runtime_options.roots ?admit:setup.admit read names in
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
    | Checking theory | Checked theory | Commands (theory, _, _) when not (shown theory) || reported theory -> ()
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
  (* The work units checking each theory from its source charged, the
     documentSteps of the research theory profile, beside which a profile's
     search steps are reported: those are the automation's own count, which
     its step limits bound, and leave out the kernel's inferences and the
     elaboration the work units include. *)
  let work = Hashtbl.create 16 and work_lock = Mutex.create () and roster = ref [||] in
  let on_profile = if not (recording ()) then None else
      let started = Deadline.start () in
      Some {Theory_loader.now = (fun () -> Deadline.elapsed started);
            report = (fun event -> Mutex.protect work_lock (fun () -> match event with
              | Theory_loader.Profile_roster names -> roster := names
              | Profile_finished (index, {route = Document; document_steps; _}) when index < Array.length !roster ->
                  Hashtbl.replace work (Theory_name.to_string (!roster).(index)) document_steps
              | Profile_finished _ | Profile_closed _ -> ()))} in
  if recording () then
    Proof_trace.configure (Some {
        request_level = Option.value ~default:Proof_trace.Spans tracing.level;
        max_nodes = tracing.nodes; select;
        deliver = (fun report -> Mutex.protect reports_lock (fun () -> reports := report :: !reports))});
  (* What is reported of each theory shown, taken as it checks, so that the
     check keeps of each theory only what its importers read
     ({!Theory_loader.Documents}): its warnings, how many theorem results
     it has and how many lemmas ran ahead, by name, and the theory a profile
     names facts from, when only one is named. *)
  let reported = Hashtbl.create 256 and reported_lock = Mutex.create () and profiled = ref None in
  let on_checked theory (checked : Theory_document.checked) =
    if shown theory then begin
      let collected = Check_output.collect ~require_documentation checked in
      let results = List.length (List.filter (fun (result : Theory_document.result) -> Option.is_some result.theorem) checked.results) in
      let profiled_theory = match names with
        | [only] when recording () && Theory_name.to_string only = Theory_name.to_string theory -> Some checked.theory
        | _ -> None in
      Mutex.protect reported_lock (fun () ->
          Hashtbl.replace reported (Theory_name.to_string theory) (collected, results, checked.forked);
          Option.iter (fun theory -> profiled := Some theory) profiled_theory)
    end in
  (* Requiring documentation reads what each command declared, so an import
     installed from its image has each command's result as the image
     recorded it, over its whole document; so does the check after workers,
     whose imports report the warnings and results their workers' checks
     found. Otherwise one installed from a pack is read by its header alone. *)
  let whole = require_documentation || Option.is_some given_setup in
  let verifier = Runtime_options.verifier ~results:whole ?exactness setup
  and vouched = if whole then None else Runtime_options.vouched setup in
  let cancelled () = Atomic.get timed_out in
  let control = Search_control.start {Search_control.default with cancelled} in
  (* Written by the heartbeat's domain. *)
  let last_live = Atomic.make 0. in
  let on_tick now =
    (match tracing.timeout with
     | Some limit when now >= limit && not (Atomic.get timed_out) ->
         (* Cancelled first: the report may not reach its reader. *)
         Atomic.set timed_out true;
         dump_snapshot (Printf.sprintf "graded_cli: timed out after %.1f s; the automation was here:" now)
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
         try Theory_loader.check ~jobs:options.jobs ~control ~backend:(backend ()) ~on_activity ?on_profile
               ~on_checked ~release:Theory_loader.Documents ~fork_proofs
               (Theory_loader.create ?verifier ?recorded:(Runtime_options.recorded setup) ?admit
                  ?vouched base) ~read name
         with Search_control.Cancelled ->
           Error (Diagnostic.error ~code:Diagnostic.Check_timeout ~phase:Diagnostic.Internal
                    (Source.whole (Source.make ~uri:(Graded_editor.Workspace.file (List.hd names)) ~version:0 ""))
                    (Printf.sprintf "checking was cancelled after the %.1f s timeout" (Option.value ~default:0. tracing.timeout)))) in
  Runtime_options.report_artefacts setup;
  let title = String.concat ", " (List.map Theory_name.to_string names) and requested = names in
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
        List.iter (fun name ->
            Option.iter (Printf.printf "Checking %s from its source charged %d work units; the steps below are search steps.\n"
                           (Theory_name.to_string name))
              (Mutex.protect work_lock (fun () -> Hashtbl.find_opt work (Theory_name.to_string name)))) requested;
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
          let text = Check_output.json_text json in
          Atomic_file.write path (text ^ "\n");
          Printf.printf "graded_cli: wrote %d trace reports to %s\n" (List.length reports) path) tracing.json;
      flush stdout
    end in
  (* In name order, as the loader's entries are. *)
  let reports_by_name () =
    Hashtbl.fold (fun name report reports -> (name, report) :: reports) reported []
    |> List.sort (fun (a, _) (b, _) -> String.compare a b) |> List.map snd in
  let status = match checked with
  | Error diagnostic ->
      print_reports None;
      let status = if Check_output.crashed diagnostic then 3 else 1 in
      (match format with
       | Text -> Format.eprintf "%a@." (Diagnostic.pp_pretty ~uri:display ~color) diagnostic
       | Json -> Check_output.print_json (Check_output.json_report ?forked:(if fork_proofs then Some 0 else None) ~display
                               ~theories:names ~exit_status:status ~checked:0 ~diagnostics:[diagnostic] ~blocked:[] ()));
      status
  | Ok (_, closure) when format = Json ->
      let checked = reports_by_name () in
      let collected = List.map (fun (collected, _, _) -> collected) checked in
      let failed, blocked = Check_output.partition (List.filter (fun (theory, _) -> shown theory) closure) in
      let missing = List.fold_left (fun total (_, warned) -> total + warned.Check_output.undocumented) 0 collected in
      let status = if failed <> [] then (if List.exists (fun (_, diagnostic) -> Check_output.crashed diagnostic) failed then 3 else 1)
        else if missing > 0 then 1 else 0 in
      let forked = List.fold_left (fun count (_, _, forked) -> count + forked) 0 checked in
      Check_output.print_json (Check_output.json_report ?forked:(if fork_proofs then Some forked else None) ~display ~theories:names
                    ~exit_status:status ~checked:(List.length checked)
                    ~diagnostics:(List.concat_map fst collected @ List.map snd failed) ~blocked ());
      status
  | Ok (_, closure) ->
      let checked = reports_by_name () in
      (* The profile names facts from the theory named, when only one is. *)
      print_reports !profiled;
      let plural count one many = Printf.sprintf "%d %s" count (if count = 1 then one else many) in
      (* Every theory checked reports its own warnings, in name order; then
         every failure, each independent of the others, and the theories it
         kept from being checked, in canonical order. *)
      let missing = (Check_output.report ~display ~color (List.map (fun (collected, _, _) -> collected) checked)).undocumented in
      let failed, blocked = Check_output.failures ~display ~color (List.filter (fun (theory, _) -> shown theory) closure) in
      let results = List.fold_left (fun count (_, results, _) -> count + results) 0 checked in
      if fork_proofs then
        Printf.eprintf "graded_cli: %s ran ahead of their theories' ordered checks\n"
          (plural (List.fold_left (fun count (_, _, forked) -> count + forked) 0 checked)
             "lemma proof" "lemma proofs");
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
      else (Printf.printf "Checked %s.\n" (Option.value ~default:title summary); if !unmatched then 1 else 0) in
  (* A signed image that differs from a fresh check is a defect, which fails
     the command whatever else it found. *)
  let status = if Runtime_options.image_defects setup > 0 then max status 1 else status in
  match finish with
  | Some finish when status = 0 -> finish setup
  | Some _ | None -> status

(* Check the closure of [names] in worker processes ({!Check_workers}),
   then the theories named in this process over the images they wrote, so
   that the report and images are those of a check in one process. *)
let check_with_workers ~workers ~worker_memory ~format ~require_documentation ~fork_proofs ~locked
    (options : Runtime_options.t) names =
  if options.cold || options.artefacts <> `Cache then
    raise (Runtime_options.Usage "--workers needs --artefacts cache: the workers hand each other the theories they check \
                                  through the store of theory images");
  if recording () || Option.is_some tracing.timeout || Option.is_some tracing.live then
    raise (Runtime_options.Usage "--workers cannot be combined with --trace, --profile, --lemma, --lemma-basename, --at, \
                                  --trace-json, --live or --timeout, which observe one process");
  let setup = Runtime_options.setup options in
  Runtime_options.lock ~locked setup;
  let color = Check_output.use_color () in
  let print event theory =
    Stderr_line.print ((match event with
        | Check_workers.Checking -> style color "36" "checking"
        | Checked -> style color "32" "checked") ^ " " ^ Graded_editor.Workspace.file theory) in
  let summary = Check_workers.coordinate ~workers ~budget:(Option.map (fun mebibytes -> mebibytes * 1024 * 1024) worker_memory)
      ~jobs:(max 1 (options.jobs / workers)) ~fork_proofs options setup names ~print in
  Check_workers.report summary;
  check ~setup ~reported:summary.reported ~format ~require_documentation ~fork_proofs ~locked options names

(* Check every theory of the library at the root, then pack their images
   with [finish], given the library's name and the digest of its sources. *)
let pack_library (options : Runtime_options.t) ~command finish =
  match Graded_editor.Library.read_manifest options.root with
  | Error message -> raise (Runtime_options.Usage (command ^ " needs a library root: " ^ message))
  | Ok manifest ->
      let names = Graded_editor.Library_lock.theories options.root in
      if names = [] then raise (Runtime_options.Usage ("the library at " ^ options.root ^ " has no theories to pack"));
      let library_digest = Graded_editor.Library_lock.digest options.root in
      (* Each image installed is measured for whether it reads alike over
         its export view, which the pack records. A theory checked from
         source has no measurement, so a check that wrote images is followed
         by a load that installs them, after its own peak. A verifying
         check, which installs none, measures each image as it writes it. *)
      let member = let wanted = Hashtbl.create (List.length names) in
        List.iter (fun name -> Hashtbl.replace wanted (Theory_name.to_string name) ()) names;
        Hashtbl.mem wanted in
      let again = ref false in
      let measured setup =
        match setup.Runtime_options.theory_images with
        | Some images when options.artefacts = `Cache && Theory_image.unmeasured images ~member <> [] -> again := true; 0
        | Some _ | None -> finish ~library:manifest.name ~library_digest names setup in
      let pack options finish = check ~finish ~exactness:true ~format:Text ~require_documentation:false ~fork_proofs:false
          ~locked:false options names in
      match pack options measured with
      | 0 when !again ->
          (* The images the check just made current, read rather than
             checked again. *)
          pack {options with artefacts = `Cache; cold = false; verify_images = false} (finish ~library:manifest.name ~library_digest names)
      | status -> status

(* The commands whose own options each option is, beyond those every command
   takes. An option of another command is a usage error, not a setting
   silently ignored. *)
let owners = [
  "--require-documentation", ["check"; "html"]; "--fork-proofs", ["check"; "worker"]; "--locked", ["check"]; "--format", ["check"]; "--trace", ["check"]; "--profile", ["check"]; "--lemma", ["check"];
  "--lemma-basename", ["check"]; "--at", ["check"]; "--trace-json", ["check"]; "--trace-nodes", ["check"]; "--live", ["check"];
  "--timeout", ["check"]; "--output", ["html"]; "--publication-output", ["html"]; "--render-jobs", ["html"]; "--tikz-jobs", ["html"];
  "--workers", ["check"]; "--worker-memory", ["check"]; "--validate-library", ["html"]; "--documentation-url", ["html"]; "--against", ["audit"]; "--to", ["share"]; "--signing-key", ["share"]; "--pack", ["share"];
  "--remote", ["share"]]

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
  | Error message -> prerr_endline (Check_output.finding ~file:path Error ("cannot fix the style: " ^ message)); false
  | Ok fixed ->
      if fixed <> text then Atomic_file.write path fixed;
      true

let style_files ~fix (options : Runtime_options.t) files =
  let failed = ref false and wired = ref [] in
  let report ?line ?(severity = Check_output.Error) path message =
    prerr_endline (Check_output.finding ~file:path ?line severity message) in
  let findings path = List.iter (fun (line, message) -> report ~line path message) in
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
        let state = setup, ref (Theory_loader.create ?verifier:(Runtime_options.verifier setup) ?recorded:(Runtime_options.recorded setup) ?admit:setup.admit setup.base) in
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
      | Error message -> failed := true; report path message
      | Ok source ->
          let found = Style.check_file (Source.text source) in
          findings path found;
          if found <> [] then failed := true;
          (* Advice is reported and never fails the check. *)
          List.iter (fun (line, message) -> report ~line ~severity:Warning path message) (Style.advice (Source.text source));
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
                   (failed := true; report path "the theory name does not match its path")
                 else (
                   wired := (Unix.realpath root, Theory_name.to_string actual) :: !wired;
                   let read name = if Theory_name.to_string name = Theory_name.to_string actual then Ok source else setup.read name in
                   let jobs = if List.mem "--jobs" options.given then options.jobs else 2 in
                   (match Theory_loader.load ~jobs ~backend:(setup.backend ()) !loader ~read actual with
                    | Error diagnostic ->
                        failed := true;
                        Format.eprintf "%a@." (Diagnostic.pp_pretty ~uri:setup.display ~color:(Check_output.use_color ())) diagnostic
                    | Ok (loaded, entry) ->
                        loader := Theory_loader.retain ~previous:!loader loaded;
                        (match Theory_loader.checked entry with
                         | None -> failed := true; report path "no checked document is available"
                         | Some checked ->
                             let found = Style.check_checked checked in
                             findings path found;
                             if found <> [] then failed := true)))
               with
               | Invalid_argument message -> failed := true; report path message
               | Unix.Unix_error (error, _, _) -> failed := true; report path (Unix.error_message error))) files;
  (* In a library, each file's directory owner must export it, once per
     root however many of its files are named. *)
  List.iter (fun root ->
      let workspace = (fst (Hashtbl.find roots root)).Runtime_options.workspace in
      if Graded_editor.Library_wiring.is_library workspace then (
        let tree = Graded_editor.Library_wiring.disk workspace in
        let names = List.filter_map (fun (other, name) -> if other = root then Some name else None) !wired in
        match Graded_editor.Library_wiring.audit_change ~before:tree ~after:tree names with
        | [] -> ()
        | defects -> failed := true; List.iter (report root) defects))
    (List.sort_uniq String.compare (List.map fst !wired));
  Hashtbl.iter (fun _ (setup, _) -> Runtime_options.report_artefacts setup) roots;
  if !failed then 1 else 0

let () =
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  let command = if Array.length Sys.argv > 1 then Sys.argv.(1) else "" in
  let usage = synopsis command in
  let workload = match command with "sat" | "smtlib" -> Runtime_options.Solving | _ -> Checking in
  Runtime_options.main ~program:"graded_cli" ~workload ~usage (fun () ->
      if List.mem command ["help"; "--help"; "-help"] then
        match Array.to_list Sys.argv with
        | [_; _] -> overview (); 0
        | [program; "help"; name] when Option.is_some (find_command name) ->
            (* Exactly what the command's own --help prints. *)
            Unix.execv Sys.executable_name [|program; name; "--help"|]
        | [_; "help"; name] -> raise (Runtime_options.Usage (Printf.sprintf "unknown command %S; the commands are %s" name command_names))
        | _ -> raise (Runtime_options.Usage "help takes at most one command")
      else if String.equal command "book" then Book_command.run ()
      else if String.equal command "export" then Export_command.run ()
      else if String.equal command "evidence" then Evidence_command.run ()
      else if String.equal command "users" then Users_command.run ()
      else if String.equal command "sat" then Sat_command.run ()
      else if String.equal command "smtlib" then Smtlib_command.run ()
      else if String.equal command "publish" then Site_command.publish ()
      else if String.equal command "fetch" || String.equal command "library" then Library_command.run ()
      else if String.equal command "style" then begin
        let fix = ref false in
        let extra = ["--fix", Arg.Set fix,
                     " First rewrite each file with every finding that its source determines corrected"] in
        let options, arguments = Runtime_options.parse ~extra ~usage () in
        match arguments with
        | "style" :: (_ :: _ as files) -> style_files ~fix:!fix options files
        | _ -> raise (Runtime_options.Usage "style requires at least one file")
      end else begin
      let require_documentation = ref false and fork_proofs = ref false and locked = ref false and validate_library = ref false and output = ref None and publication_output = ref None and against = ref None in
      let render_jobs = ref 1 and tikz_jobs = ref 1 and destination = ref None and signing_key = ref None and share_pack = ref false and documentation = ref []
      and share_remote = ref false in
      let jobs name cell value =
        if value < 1 then raise (Runtime_options.Usage (name ^ " must be positive"));
        cell := value in
      let positive name value = if not (Float.is_finite value) || value <= 0. then
          raise (Runtime_options.Usage (name ^ " must be positive and finite")); value in
      let workers = ref None and worker_memory = ref None in
      let known = List.mem command ["check"; "html"; "audit"; "share"; "pack"; "worker"] in
      (* A misspelt command is named before any option it would not take. *)
      if not known && command <> "" && not (String.starts_with ~prefix:"-" command) then
        raise (Runtime_options.Usage (Printf.sprintf "unknown command %S; the commands are %s" command command_names));
      if known then refuse_others command Sys.argv;
      let argv = take_trace_flag Sys.argv in
      let options = [
        "--require-documentation", Arg.Set require_documentation,
        " Fail unless every theory and declaration checked is documented";
        "--fork-proofs", Arg.Set fork_proofs,
        " Check the proofs of a theory's independent lemmas at once on idle cores; results are those of an ordered check";
        "--workers", Arg.Int (fun value -> if value < 1 then raise (Runtime_options.Usage "--workers must be positive");
                                workers := Some value),
        "N Check the closure in N worker processes at once, sharing the --jobs places, then the theories named in this one; \
         needs --artefacts cache";
        "--worker-memory", Arg.Int (fun value -> if value < 1 then raise (Runtime_options.Usage "--worker-memory must be positive");
                                      worker_memory := Some value),
        "MIB The memory the workers' estimates may fill at once (default the lesser of 60% of physical memory and 80% of what the host has available)";
        "--locked", Arg.Set locked,
        " Refuse to check unless the library's library.lock records this prover and the libraries found, and leave it unchanged";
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
        "--trace-json", Arg.String (fun path -> tracing.json <- Some path), "FILE Also write the trace reports as JSON to FILE";
        "--trace-nodes", Arg.Int (fun n -> if n < 1 then raise (Runtime_options.Usage "--trace-nodes must be positive");
                                     tracing.nodes <- n), "N Spans and events kept per declaration (default 20000)";
        "--live", Arg.Float (fun value -> tracing.live <- Some (positive "--live" value)),
        "SECONDS Print where the automation is every SECONDS";
        "--timeout", Arg.Float (fun value -> tracing.timeout <- Some (positive "--timeout" value)),
        "SECONDS Cancel the check after SECONDS, printing where the automation was";
        "--output", Arg.String (fun path -> output := Some path), "DIRECTORY Write the site into DIRECTORY";
        "--documentation-url", Arg.String (fun value -> match String.index_opt value '=' with
          | Some at when at > 0 && at < String.length value - 1 ->
              documentation := !documentation @ [String.sub value 0 at, String.sub value (at + 1) (String.length value - at - 1)]
          | Some _ | None -> raise (Runtime_options.Usage (Printf.sprintf "--documentation-url takes LIBRARY=ADDRESS, not %S" value))),
        "LIBRARY=ADDRESS Link the declarations of the required library LIBRARY to its documentation published at ADDRESS, \
         rather than publishing its pages here; overrides its manifest's documentation field; may be repeated";
        "--publication-output", Arg.String (fun path -> publication_output := Some path),
        "DIRECTORY The site's final place, when --output is a stage that is typeset before it is published";
        "--render-jobs", Arg.Int (jobs "--render-jobs" render_jobs),
        "N Maximum concurrent page writers in the renderer, which holds no checked theory (default 1)";
        "--tikz-jobs", Arg.Int (jobs "--tikz-jobs" tikz_jobs),
        "N Maximum concurrent TikZ toolchains during documentation rendering (default 1)";
        "--to", Arg.String (fun path -> destination := Some path),
        "DIRECTORY The shared image store to publish into, created if absent";
        "--signing-key", Arg.String (fun path -> signing_key := Some path),
        "FILE The builder's OpenSSH private key, or the public key of one an agent holds, that signs the index of what is published";
        "--pack", Arg.Set share_pack,
        " Publish the pack of every theory of the library at --root, instead of the images of the theories named";
        "--remote", Arg.Set share_remote,
        " Publish the pack of every theory of the library at --root into the remote cache of --remote-cache or GRADED_REMOTE_CACHE, \
         under the key of the library's sources, requirements and this build";
        "--against", Arg.String (fun path -> against := Some path),
        "LIST.tsv Compare the tags with the list's entries: catalogue key, MSC code, MSC area, theorem name"] in
      (* Each command takes, and its help lists, only its own options. *)
      let extra = List.filter (fun (key, _, _) ->
          known && List.mem command (List.assoc (List.hd (String.split_on_char '[' key)) owners)) options in
      let options, arguments = Runtime_options.parse ~argv ~usage ~extra () in
      (* A command that loads theories protects the host it runs on. *)
      if known then Runtime_options.protect_host ();
      let selections = List.filter Fun.id [Option.is_some tracing.lemma; Option.is_some tracing.basename; Option.is_some tracing.at] in
      if List.length selections > 1 then
        raise (Runtime_options.Usage "--lemma, --lemma-basename and --at each select what is traced; give only one");
      if (selections <> [] || Option.is_some tracing.json) && not (recording ()) then tracing.profile <- true;
      if !format = Json && recording () then
        raise (Runtime_options.Usage "--format json cannot be combined with --trace, --profile, --lemma, --lemma-basename, --at or --trace-json, which print their own reports");
      let names theories = List.map theory_name theories in
      (* Which options a command takes is decided by its being first. *)
      (match arguments with
       | first :: _ when not known && List.mem first ["check"; "html"; "audit"; "share"; "pack"] ->
           raise (Runtime_options.Usage (Printf.sprintf "the command %s comes first, before every option" first))
       | _ -> ());
      match arguments with
      | ["check"] -> raise (Runtime_options.Usage "check requires at least one theory name")
      | "check" :: theories ->
          let names = names theories in
          if Option.is_none !workers && Option.is_some !worker_memory then
            raise (Runtime_options.Usage "--worker-memory applies only with --workers");
          let check ~format ~require_documentation ~fork_proofs ~locked options names = match !workers with
            | None -> check ~format ~require_documentation ~fork_proofs ~locked options names
            | Some workers ->
                check_with_workers ~workers ~worker_memory:!worker_memory ~format ~require_documentation ~fork_proofs ~locked options names in
          (match !format with
           | Text -> check ~format:Text ~require_documentation:!require_documentation ~fork_proofs:!fork_proofs ~locked:!locked options names
           | Json ->
               (* A program reading the report gets one whatever stops the check. *)
               try check ~format:Json ~require_documentation:!require_documentation ~fork_proofs:!fork_proofs ~locked:!locked options names with exn ->
                 let status = Runtime_options.report ~program:"graded_cli" ~usage exn in
                 Check_output.print_json (Check_output.json_failure ~theories:names ~exit_status:status (snd (Runtime_options.failure exn)));
                 status)
      | "share" :: theories when !share_remote ->
          (match !destination, !signing_key, options.remote_cache, theories with
           | Some _, _, _, _ -> raise (Runtime_options.Usage "share --remote publishes into the remote cache, and takes no --to")
           | None, None, _, _ -> raise (Runtime_options.Usage "share requires --signing-key FILE")
           | None, Some _, None, _ ->
               raise (Runtime_options.Usage "share --remote needs a remote cache: give --remote-cache URL, or set GRADED_REMOTE_CACHE")
           | None, Some _, Some _, _ :: _ ->
               raise (Runtime_options.Usage "share --remote takes no theory names: it publishes the pack of every theory of the library at --root")
           | None, Some signing_key, Some cache, [] ->
               let options = if List.mem "--artefacts" options.given || options.cold || options.verify_images then options
                 else {options with artefacts = `Verify} in
               pack_library options ~command:"share --remote" (remote_pack_images ~cache ~signing_key))
      | "share" :: theories ->
          (match !destination, !signing_key, theories with
           | None, _, _ -> raise (Runtime_options.Usage "share requires --to DIRECTORY, or --remote")
           | _, None, _ -> raise (Runtime_options.Usage "share requires --signing-key FILE")
           | Some _, Some _, _ :: _ when !share_pack ->
               raise (Runtime_options.Usage "share --pack takes no theory names: it publishes the pack of every theory of the library at --root")
           | Some _, Some _, [] when not !share_pack -> raise (Runtime_options.Usage "share requires at least one theory name, or --pack")
           | Some destination, Some signing_key, theories ->
               (* What is published is checked from source unless the builder
                  asks for its earlier images. *)
               let options = if List.mem "--artefacts" options.given || options.cold || options.verify_images then options
                 else {options with artefacts = `Verify} in
               if !share_pack then
                 pack_library options ~command:"share --pack" (pack_images ~publish:(destination, signing_key))
               else
                 check ~finish:(share ~destination ~signing_key) ~format:Text ~require_documentation:false ~fork_proofs:false ~locked:false
                   options (names theories))
      | ["worker"] -> Check_workers.serve ~fork_proofs:!fork_proofs options
      | "worker" :: _ -> raise (Runtime_options.Usage "worker takes no theory names: its coordinator sends them")
      | ["pack"] ->
          if options.cold then raise (Runtime_options.Usage "pack reads theory images, so it cannot be --cold");
          (* What is packed is what a check reusing current images makes current. *)
          let options = if List.mem "--artefacts" options.given then options else {options with artefacts = `Cache} in
          pack_library options ~command:"pack" (pack_images ?publish:None)
      | "pack" :: _ -> raise (Runtime_options.Usage "pack takes no theory names: it packs every theory of the library at --root")
      | "html" :: theories ->
          (match !output, theories with
           | None, _ -> raise (Runtime_options.Usage "html requires --output DIRECTORY")
           | Some output, theories ->
               Site_command.run options ~output ?publication_output:!publication_output ~documentation:!documentation
                 ~require_documentation:!require_documentation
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
      | [] -> raise (Runtime_options.Usage ("a command is required: " ^ command_names))
      | command :: _ -> raise (Runtime_options.Usage (Printf.sprintf "unknown command %S; the commands are %s" command command_names))
      end)
