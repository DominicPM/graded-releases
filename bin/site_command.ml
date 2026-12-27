(** The documentation site command; see the interface. *)
open Graded

let snapshot_file directory = Filename.concat directory "documentation.snapshot"
let bodies_file directory = Filename.concat directory "documentation.bodies"

(* A phase whose parent has gone reports to no one, and leaves its private
   directory behind: it should neither continue nor publish. *)
let stop_if_abandoned () =
  if Site_process.abandoned () then begin
    Printf.eprintf "graded_cli html: the publication that started this phase has gone; stopping\n%!";
    exit 1
  end

(* A theory whose pictures the TeX toolchain cannot draw, by its source's
   URI, and why. *)
exception Undrawable of string * string

let memory_summary phase =
  Printf.eprintf "graded_cli html: memory after %s: %s, %d major collections\n%!"
    phase (Heartbeat.memory ()) (Gc.quick_stat ()).major_collections

(* How far the checking phase got, for a stop at the memory budget to say:
   the theories of the closure, those checked, and whether their images are
   written for the next run. *)
let closure_size = Atomic.make 0
let checked_theories = Atomic.make 0
let images_written = Atomic.make false

(* What a stop at the memory budget adds to its reason: how far checking
   got, how the next run resumes and how to give it more memory. *)
let memory_stop_advice () =
  let checked = Atomic.get checked_theories and closure = Atomic.get closure_size in
  let progress =
    if closure = 0 then "before discovery had found the theories to check"
    else Printf.sprintf "with %d of the %d theories of the closure checked" checked closure in
  let resume =
    if checked > 0 && Atomic.get images_written then
      ", whose images are written, so that the next run with the same proof cache takes them from their images \
       and checks only the rest"
    else "" in
  Printf.sprintf "; the run stopped %s%s. --memory-limit MIB, or HTML_MEMORY_LIMIT_MB=MIB for make html, sets another \
                  budget, of live data, and 0 sets none; without one the budget is 30%% of physical memory"
    progress resume

(* A check that refuses to write a site, with the exit status, once it has
   said why. *)
exception Refused of int

(* The library validation of every shown theory, validated as each checked,
   its warnings and failures reported; whether the library is valid. *)
let valid_library (report : Library_validation.report) =
  List.iteri (fun index warning -> if index < 50 then Printf.eprintf "  warning: %s\n" warning) report.warnings;
  if List.length report.warnings > 50 then
    Printf.eprintf "  %d further warnings omitted\n" (List.length report.warnings - 50);
  List.iteri (fun index failure -> if index < 50 then Printf.eprintf "  %s\n" failure) report.failures;
  Printf.eprintf "library validation: %d theories, %d theorem statements, %d warnings, %d failures\n%!"
    report.theories report.theorems (List.length report.warnings) (List.length report.failures);
  report.failures = [] && report.warnings = []

(* The libraries a site spans, if its root holds one, and the roots whose
   sources it publishes. *)
let spanned (options : Runtime_options.t) = match Runtime_options.site_libraries options with
  | Some {collection; roots; _} -> Some collection, roots
  | None -> None, [options.root]

(* The address of the site publishing a theory's pages instead of this
   one: that of its library, when the library is a requirement of the
   root's that [documentation] or its own manifest gives one. The root's
   own library is always published here. *)
let linked (options : Runtime_options.t) ~documentation =
  let module Library = Graded_editor.Library in
  match Runtime_options.site_libraries options with
  | None ->
      if documentation <> [] then
        raise (Runtime_options.Usage "--documentation-url names a library's site, so it needs a root holding library.json");
      None
  | Some {collection; _} ->
      let libraries = Library.Collection.libraries collection in
      List.iter (fun (name, _) ->
          if not (List.exists (fun (manifest : Library.manifest) -> String.equal manifest.name name) libraries) then
            raise (Runtime_options.Usage (Printf.sprintf "--documentation-url names the library %s, which the site does not read" name)))
        documentation;
      let own = match Library.read_manifest options.root with Ok manifest -> manifest.name | Error reason -> raise (Runtime_options.Usage reason) in
      let addresses = List.filter_map (fun (manifest : Library.manifest) ->
          let address = match List.assoc_opt manifest.name documentation with
            | Some address -> Some address
            | None -> manifest.documentation in
          match address, Library.Collection.library_root collection manifest.name with
          | Some address, Some root when not (String.equal manifest.name own) -> Some (root, address)
          | (Some _ | None), (Some _ | None) -> None) libraries in
      if addresses = [] then None
      else Some (fun theory -> Option.bind (Library.Collection.root collection theory) (fun root -> List.assoc_opt root addresses))

let check_snapshot (options : Runtime_options.t) ~snapshot_directory ~published ~documentation ~require_documentation
    ~validate_library names =
  let heartbeat = Heartbeat.start () in
  let setup = Runtime_options.setup options in
  let {Runtime_options.base; display; backend; _} = setup in
  (* Each theory is read from the library owning it and admitted as that
     library's own check admits it. *)
  let collection, source_roots = spanned options in
  let read, admit = match collection with
    | Some collection ->
        Graded_editor.Library.Collection.read collection, Some (Graded_editor.Library.Collection.admits collection)
    | None -> setup.read, setup.admit in
  let proof_cache = match setup.theory_images with
    | Some _ -> Printf.sprintf "%S" options.artefact_cache
    | None -> "inactive" in
  Printf.eprintf "graded_cli html: build %s, frontend %s, proof cache %s\n%!"
    Graded_build.Build_identity.digest Frontend_identity.digest proof_cache;
  match Library_validation.snapshot_sources source_roots, Graded_presentation.Library_documentation.capture options.root with
  | exception (Graded_presentation.Publication_error.Failed message
              | Graded.Refusal.Refused {reason = message; _}) ->
      Printf.eprintf "graded_cli html: %s; no site was written\n%!" message;
      1
  | exception Sys_error message ->
      Printf.eprintf "graded_cli html: could not capture the publication source inventory: %s; no site was written\n%!" message;
      1
  | exception Unix.Unix_error (error, operation, path) ->
      Printf.eprintf "graded_cli html: could not capture the publication source inventory: %s %s: %s; no site was written\n%!"
        operation path (Unix.error_message error);
      1
  | source_snapshot, documentation_inputs ->
  let expected = Library_validation.expected_sources source_snapshot in
  let phase = Atomic.make ("checking", Deadline.start ()) in
  let phase_detail = Atomic.make "" in
  let freezing = ref (fun () -> []) in
  let begin_phase name =
    stop_if_abandoned ();
    Atomic.set phase (name, Deadline.start ());
    Atomic.set phase_detail "";
    Heartbeat.reported heartbeat;
    Printf.eprintf "graded_cli html: %s\n%!" name in
  let finish_phase () =
    let name, timer = Atomic.get phase in
    Printf.eprintf "graded_cli html: %s finished in %.1f s\n%!" name (Deadline.elapsed timer);
    memory_summary name in
  (* The first theory read whose documentation draws a TikZ picture: once
     discovery has read the closure, and before any theory is checked, the
     TeX toolchain that will draw it must be ready, so that a missing tool
     is found now rather than after hours of checking. *)
  let pictured = Atomic.make None in
  let read_pictures read name =
    let source = read name in
    (match source with
     | Ok source when Option.is_none (Atomic.get pictured) && Graded_presentation.Tikz.pictured source ->
         Atomic.set pictured (Some source)
     | Ok _ | Error _ -> ());
    source in
  Atomic.set images_written (Option.is_some setup.theory_images);
  let on_activity : Theory_loader.activity -> unit = fun activity ->
    Heartbeat.reported heartbeat;
    match activity with
    | Closure size ->
        Atomic.set closure_size size;
        Option.iter (fun source -> match Graded_presentation.Tikz.ready () with
            | Ok _ -> ()
            | Error reason -> raise (Undrawable (Source.uri source, reason))) (Atomic.get pictured)
    | Checking theory -> Stderr_line.print ("checking " ^ Graded_editor.Workspace.file theory)
    | Checked theory ->
        Atomic.incr checked_theories;
        Stderr_line.print ("checked " ^ Graded_editor.Workspace.file theory)
    | Commands (theory, count, _) when count > 0 && count mod 25 = 0 ->
        Stderr_line.print (Printf.sprintf "  %d declarations checked in %s" count (Graded_editor.Workspace.file theory))
    | Discovering _ | Commands _ | Queued _ | Finished _ | Check_failed _ | Surveying _ | Waiting _ | Acquired _ | Awaiting _
    | Warned _ -> () in
  (* While checking, a report shows where the automation is. *)
  let say name heading =
    let pages = List.map (fun theory -> "  writing pages for " ^ theory) (!freezing ()) in
    let proofs = if name = "checking" then Proof_trace.source_snapshot () else [] in
    Heartbeat.write (String.concat "\n" (heading :: pages @ proofs) ^ "\n") in
  let quiet now =
    let name, timer = Atomic.get phase in
    let detail = match Atomic.get phase_detail with "" -> "" | detail -> " — " ^ detail in
    say name (Printf.sprintf "graded_cli html: still %s%s after %.1f s (%.1f s total); memory: %s%s"
                name detail (Deadline.elapsed timer) now (Heartbeat.memory ())
                (if name = "checking" then ":" else "")) in
  let last_cache_report = ref 0. in
  let report_cache now =
    if now -. !last_cache_report >= 15. then begin
      last_cache_report := now;
      Option.iter (fun images ->
          let stats = Theory_image.usage images in
          let fallback = stats.fallbacks |> List.sort (fun (_, left) (_, right) -> compare right left)
              |> List.to_seq |> Seq.take 3 |> Seq.map (fun (reason, count) ->
                  Printf.sprintf "%s (%d)" reason count) |> List.of_seq |> String.concat ", " in
          let latest = match Theory_image.refusals images with
            | (theory, reason) :: _ -> Printf.sprintf "; latest refusal: %s (%s)" theory reason
            | [] -> "" in
          Stderr_line.print (Printf.sprintf
              "graded_cli html: image cache%s at %.1f s: %d hits, %d misses, %d unusable, %d declined; %d whole, %d replayed, %d partial, %d from source, %d failed restores; %d obligations reused, %d refused, %d missing; %d writes, %d encoding, %d queued%s%s"
              (if Theory_image.reads images then "" else " (verify: none read)")
              now stats.hits stats.misses stats.unusable stats.declined stats.installed stats.from_image
              stats.partial stats.from_source stats.install_failures stats.accepted stats.refused stats.missing
              stats.writes stats.encoding stats.queued
              (if fallback = "" then "" else "; fallbacks: " ^ fallback) latest))
        setup.theory_images
    end in
  (* A checking phase whose publication has gone, as when it was killed
     outright, is cancelled at the heartbeat's next tick, which looks. *)
  let orphaned = Atomic.make false in
  let control = Search_control.start {Search_control.default with cancelled = (fun () -> Atomic.get orphaned)} in
  (* The loader runs the direct target's proofs for source-level queries.
     Publication needs the checked presentation, so import every requested
     theory through one synthetic root and let them all use their images. *)
  let wrap_single = names <> [Theory.name base] in
  let root, read, admit = Runtime_options.roots ~wrap_single ?admit read names in
  let read = read_pictures read in
  let shown theory = theory <> root in
  let report_source kind ~label ~location ~seconds =
    if seconds >= 10. then
      match kind with
      | Proof_trace.Declaration | Method ->
          let kind = if kind = Proof_trace.Declaration then "declaration" else "method" in
          Stderr_line.print (Printf.sprintf "graded_cli html: finished %s %s at %s in %.3f s"
              kind label location seconds)
      | Engine | Phase | Depth | Branch | Conversion | Condition | Congruence | Event -> () in
  let with_progress ?(tick = ignore) name action =
    begin_phase name;
    Proof_trace.watch_source ~report:report_source (name = "checking");
    Fun.protect ~finally:(fun () -> Proof_trace.watch_source false) @@ fun () ->
    Heartbeat.watch heartbeat ~label:"graded_cli html" ~quiet
      ~on_tick:(fun now ->
          if Site_process.abandoned () then Atomic.set orphaned true;
          tick ();
          if name = "checking" || name = "writing theory images" then report_cache now)
      ~request:(fun now ->
          say name (Printf.sprintf "graded_cli html: %s activity at %.1f s: %s; memory: %s%s" name now
                      (Atomic.get phase_detail) (Heartbeat.memory ())
                      (match Runtime_memory.restraint () with
                       | Some restraint -> "; new work is held back: " ^ Runtime_memory.describe_restraint restraint
                       | None -> "")))
      (fun () -> let result = action () in finish_phase (); result) in
  let catalogue_source = Graded_presentation.Library_documentation.path documentation_inputs in
  let areas = Graded_presentation.Library_documentation.catalogue documentation_inputs in
  (* Subjects remain relative to the theory roots, wherever the project keeps
     its catalogue Markdown. A subject that is no directory is found before
     any theory is checked. *)
  match Graded_presentation.Catalogue.unknown_subjects ~roots:source_roots areas with
  | _ :: _ as unknown ->
      List.iter (fun (area : Graded_presentation.Catalogue.area) ->
          Printf.eprintf "%s: the area %s names the subject %s, which is no directory under the theory root %s\n"
            catalogue_source area.title (Option.value ~default:"" area.subject) (String.concat " or " source_roots)) unknown;
      Printf.eprintf "graded_cli html: %s was left as it was\n%!" published;
      1
  | [] ->
  let module Fragment_cache = Graded_presentation.Fragment_cache in
  (* The pages of a theory that could not differ from those an earlier run
     of this program wrote are taken from the user's cache, unless the run
     is cold. *)
  match
    if options.cold then Ok None
    else match Graded_presentation.User_cache.directory "pages" with
      | None -> Ok None
      | Some directory ->
          Result.map Option.some (Fragment_cache.create ~identity:Graded_build.Presentation_identity.digest directory)
  with
  | Error reason ->
      Printf.eprintf "graded_cli html: %s; %s was left as it was\n%!" reason published;
      1
  | Ok cache ->
  (* A theory's figures lie beneath the root of the library owning it. *)
  let asset_root = match collection with
    | Some collection -> Graded_editor.Library.Collection.root collection
    | None -> fun _ -> Some options.root in
  let module Extraction = Graded_presentation.Documentation_snapshot_extraction in
  (* Each theory's pages are frozen as soon as it checks, beside the
     checking, which is held back while every freezing domain is busy:
     freezing takes far less of a theory's time than checking it, so half
     the checking jobs keep pace. A validated library has each theory
     validated as it checks, beside its freezing; then its checked
     document is released. *)
  let extraction = Extraction.start ~jobs:(max 1 (options.jobs / 2)) ~catalogue:areas ?published:(linked options ~documentation)
      ~tags:(Graded_presentation.Library_documentation.tags documentation_inputs)
      ~bodies:(bodies_file snapshot_directory) ~asset_root ?cache ~base ~roots:names
      ~diagnostic_source:catalogue_source ~source_fingerprint:(Library_validation.fingerprint source_snapshot)
      ~documentation_fingerprint:(Graded_presentation.Library_documentation.fingerprint documentation_inputs) () in
  freezing := (fun () -> Extraction.active extraction);
  let abandon status = Extraction.abandon extraction; status in
  (* What is kept of each shown theory once its checked document is gone:
     its warnings, for printing in the loader's order, and the digest of the
     source it consumed. *)
  let seen = Hashtbl.create 1024 and seen_lock = Mutex.create () in
  (* Library validation reports unused notation itself; otherwise what each
     shown theory declares and reads of notation is kept for that report. *)
  let notation = Library_validation.notation_usage () in
  let validation = if validate_library then Some (Library_validation.start ()) else None in
  let on_checked theory checked =
    if shown theory then begin
      (match validation with
       | Some validation -> Library_validation.validate validation theory checked
       | None -> Library_validation.observe_notation notation theory checked);
      let warned = if validate_library then [], {Check_output.warnings = 0; undocumented = 0}
        else Check_output.collect ~require_documentation checked in
      let consumed = Library_validation.consumed theory checked in
      Mutex.protect seen_lock (fun () -> Hashtbl.replace seen (Theory_name.to_string theory) (warned, consumed));
      Extraction.add extraction theory (Theory_document.presentation_of_checked checked)
    end in
  let theory_steps = ref 0 in
  let on_steps steps = theory_steps := !theory_steps + steps in
  let check () =
    (* An unchanged theory is installed whole, with what its pages show
       of each command as its image recorded it. *)
    let verifier = Runtime_options.verifier ~results:true setup in
    let run ?tick ?on_imports ~verifier ~on_steps ~on_activity ~on_checked () =
      with_progress ?tick "checking" (fun () ->
          Theory_loader.check_publication ~jobs:options.jobs ~control ~backend:(backend ())
            ~on_steps ~on_activity ?on_imports ~on_checked ?verifier ?recorded:(Runtime_options.recorded setup) ?admit base ~read root) in
    let proof_cache, image_mode = match setup.theory_images with
      | None -> None, "off"
      | Some images -> Some options.artefact_cache, if Theory_image.reads images then "cache" else "verify" in
    match Html_check_profile.start ~root:options.root ~theories:names ~jobs:options.jobs ~proof_cache ~image_mode
            ~source_fingerprint:(fun () -> Library_validation.fingerprint source_snapshot) with
    | None -> run ~verifier ~on_steps ~on_activity ~on_checked ()
    | Some profile ->
        let verifier = Option.map (Html_check_profile.verifier profile) verifier in
        let observed_steps count = on_steps count; Html_check_profile.steps profile count in
        let observed_activity activity = Html_check_profile.activity profile activity; on_activity activity in
        let observed_presentation theory checked =
          Html_check_profile.presentation profile theory (fun () -> on_checked theory checked) in
        Html_check_profile.run profile
          (run ~tick:(fun () -> Html_check_profile.tick profile) ~on_imports:(Html_check_profile.imports profile) ~verifier
             ~on_steps:observed_steps ~on_activity:observed_activity ~on_checked:observed_presentation) in
  match check () with
  | exception Graded_presentation.Figure_assets.Rejected diagnostic ->
      Extraction.abandon extraction;
      Format.eprintf "%a@." (Diagnostic.pp_pretty ~uri:display ~color:(Check_output.use_color ())) diagnostic;
      Printf.eprintf "graded_cli html: checking stopped; %s was left as it was\n%!" published;
      1
  | exception Undrawable (uri, reason) ->
      Extraction.abandon extraction;
      Printf.eprintf "graded_cli html: %s draws TikZ pictures, but %s; no theory was checked and %s was left as it was\n%!"
        (display uri) reason published;
      1
  | exception Search_control.Cancelled when Atomic.get orphaned ->
      Extraction.abandon extraction;
      stop_if_abandoned ();
      1
  | exception error -> Extraction.abandon extraction; raise error
  | checked ->
  (* Theory images still queued when checking ends are written in a phase of
     their own, after the check's diagnostics have been reported. *)
  let record () =
    Format.pp_print_flush Format.err_formatter ();
    flush stderr;
    match setup.theory_images with
    | Some _ -> with_progress "writing theory images" (fun () -> Runtime_options.report_artefacts setup)
    | None -> Runtime_options.report_artefacts setup in
  let color = Check_output.use_color () in
  (* Each refusal says why before it stops: no site is written, and the
     frozen theories are abandoned. *)
  let refuse status = raise (Refused status) in
  let left_as_it_was () = Printf.eprintf "graded_cli html: %s was left as it was\n%!" published in
  match
    let closure = match checked with
      | Ok checked -> checked
      | Error diagnostic ->
          Format.eprintf "%a@." (Diagnostic.pp_pretty ~uri:display ~color) diagnostic;
          record ();
          refuse (if Check_output.crashed diagnostic then 3 else 1) in
    let shown_names = Theory.name base ::
      List.filter_map (function theory, Theory_loader.Passed -> Some theory | _ -> None) closure
      |> List.filter shown |> List.map Theory_name.to_string |> List.sort String.compare in
    let kept = List.filter_map (Hashtbl.find_opt seen) shown_names in
    (* Every failure is reported, each independent of the others, and no
       site is written: one would be missing the failed theories' pages.
       Library validation reports the warnings itself. *)
    let warned = Check_output.report ~display ~color (List.map fst kept) in
    (match Check_output.failures ~display ~color (List.filter (fun (theory, _) -> shown theory) closure) with
     | (_ :: _ as failed), blocked ->
         let plural count = Printf.sprintf "%d %s" count (if count = 1 then "theory" else "theories") in
         Printf.eprintf "graded_cli: %s failed%s; no site was written\n" (plural (List.length failed))
           (if blocked = [] then "" else " and " ^ plural (List.length blocked) ^ " not checked");
         record ();
         refuse (if List.exists (fun (_, diagnostic) -> Check_output.crashed diagnostic) failed then 3 else 1)
     | [], _ -> record ());
    let changes = Library_validation.source_changes source_snapshot (List.map snd kept) in
    List.iter (fun change -> Printf.eprintf "  %s\n" change) changes;
    if changes <> [] then begin
      Printf.eprintf "graded_cli html: source versions could not be verified against the start of this run; rerun against a stable source tree; the previous site was preserved\n%!";
      refuse 1
    end;
    Option.iter (fun validation ->
        let report = with_progress "validating library" (fun () -> Library_validation.finish validation ~expected) in
        if not (valid_library report) then refuse 1) validation;
    (* Only a site of the whole library can say that notation is unused. *)
    let unused = if validate_library then [] else Library_validation.unused_notation notation ~expected in
    List.iteri (fun index warning -> if index < 50 then Printf.eprintf "  warning: %s\n" warning) unused;
    if List.length unused > 50 then Printf.eprintf "  %d further unused notations omitted\n" (List.length unused - 50);
    let warned = {warned with warnings = warned.warnings + List.length unused} in
    if warned.warnings > 0 then
      Printf.eprintf "graded_cli: %d warning%s\n" warned.warnings (if warned.warnings = 1 then "" else "s");
    if warned.undocumented > 0 then begin
      Printf.eprintf "graded_cli: %d declaration%s without documentation\n" warned.undocumented
        (if warned.undocumented = 1 then "" else "s");
      left_as_it_was ();
      refuse 1
    end;
    shown_names, List.length kept
  with
  | exception Refused status -> abandon status
  | shown_names, checked_count ->
  (* A subset site cannot link the catalogue's results from theories it
     does not show; each fact belongs to a theory of the library owning it. *)
  let catalogue = Graded_presentation.Catalogue.within ~roots:source_roots ~theories:shown_names areas in
  (* A root's checked theory reaches every theory it imports, so its pages
     are written at once and it goes before the heap is compacted. *)
  match with_progress "writing the roots' pages" (fun () -> Extraction.write_roots ~catalogue extraction) with
  | exception Graded_presentation.Figure_assets.Rejected diagnostic ->
      Extraction.abandon extraction;
      Format.eprintf "%a@." (Diagnostic.pp_pretty ~uri:display ~color) diagnostic;
      left_as_it_was ();
      1
  | exception error -> Extraction.abandon extraction; raise error
  | () ->
  (* The runtime keeps a heap at its high-water mark until told otherwise,
     and proof state is the most this run ever holds. *)
  if not (with_progress "compacting after checking" (fun () -> Runtime_memory.compact ~reason:"the end of checking")) then
    Printf.eprintf "graded_cli html: the heap was not compacted after checking, since a collection was already under way\n%!";
  Printf.eprintf "checked %d theories in %.1f s with %d theory search steps; freezing documentation\n%!"
    checked_count (Heartbeat.elapsed heartbeat) !theory_steps;
  Graded_presentation.Library_documentation.verify documentation_inputs;
  (* Once the snapshot is frozen nothing reports what is being frozen, and
     the report must not keep the extraction, with the index and every
     scope its cards were written in, while the snapshot is written. *)
  let finish () =
    Fun.protect ~finally:(fun () -> freezing := (fun () -> [])) (fun () -> Extraction.finish ~catalogue extraction) in
  match with_progress "freezing documentation snapshot" finish with
  | exception Graded_presentation.Figure_assets.Rejected diagnostic ->
      Format.eprintf "%a@." (Diagnostic.pp_pretty ~uri:display ~color) diagnostic;
      left_as_it_was ();
      1
  | snapshot ->
      Graded_presentation.Library_documentation.verify documentation_inputs;
      let current = Library_validation.refresh source_snapshot |> Library_validation.fingerprint in
      if current <> snapshot.source_fingerprint then begin
        Printf.eprintf "graded_cli html: sources changed while freezing documentation; the previous site was preserved\n%!";
        1
      end else begin
        with_progress "writing documentation snapshot" (fun () ->
            Graded_presentation.Documentation_snapshot.Codec.write_file (snapshot_file snapshot_directory) snapshot);
        Printf.eprintf "froze %d pages documenting %d declarations\n%!"
          (List.length snapshot.pages) snapshot.indexed_declarations;
        Option.iter (fun cache ->
            let usage = Fragment_cache.usage cache in
            let theories names =
              let count = List.length names in
              Printf.sprintf "%d %s" count (if count = 1 then "theory" else "theories") in
            Printf.eprintf "graded_cli html: reused the pages of %s and wrote those of %d\n%!"
              (theories usage.reused) (List.length usage.written);
            if usage.damaged <> [] then
              Printf.eprintf "graded_cli html: the cached pages of %s were damaged and written again: %s\n%!"
                (theories usage.damaged) (String.concat ", " usage.damaged);
            if usage.unwritten <> [] then
              Printf.eprintf "graded_cli html: the pages of %s could not be cached\n%!" (theories usage.unwritten);
            Fragment_cache.forget_unused cache) cache;
        0
      end

let render_snapshot (options : Runtime_options.t) ~snapshot_directory ~output ~published ~render_jobs ~tikz_jobs =
  let started = Deadline.start () in
  Printf.eprintf "graded_cli html: reading documentation snapshot\n%!";
  let module Snapshot = Graded_presentation.Documentation_snapshot in
  (* What every page needs is read now; each page as it is rendered, and the
     search rows once every page is written. *)
  match Snapshot.Reader.with_file (snapshot_file snapshot_directory) @@ fun snapshot ->
  memory_summary "reading documentation snapshot";
  let workspace = Graded_editor.Workspace.create options.root in
  let display = Graded_editor.Workspace.relative workspace in
  (* TikZ pictures are drawn with the TeX toolchain, and kept between runs in
     the user's own cache, keyed by their whole document and tool versions. *)
  let draw = Graded_presentation.Tikz.drawer ~jobs:tikz_jobs () in
  Printf.eprintf "graded_cli html: rendering documentation\n%!";
  let clean = Graded_presentation.Documentation_snapshot_site.clean in
  let accept report = stop_if_abandoned (); clean report in
  let total = List.length snapshot.page_paths in
  let written = Atomic.make 0 and last_report = Atomic.make 0. in
  let on_page () =
    let count = 1 + Atomic.fetch_and_add written 1 in
    let before = Atomic.get last_report and now = Deadline.elapsed started in
    if now -. before >= 5. && Atomic.compare_and_set last_report before now then
      Printf.eprintf "graded_cli html: rendered %d of %d pages\n%!" count total in
  let report = Graded_presentation.Documentation_snapshot_site.write ~jobs:render_jobs ~draw ~on_page ~accept
      ~sources:(snd (spanned options)) ~root:options.root ~output snapshot in
  memory_summary "rendering documentation";
  Option.iter (fun cache -> Graded_presentation.Tikz.forget_unused ~cache) (Graded_presentation.Tikz.default_cache ());
  Printf.eprintf "rendered %d pages documenting %d declarations, with %d TikZ pictures, in %.1f s\n%!"
    report.pages report.declarations report.pictures (Deadline.elapsed started);
  List.iter (fun ({page; location; reason} : Graded_presentation.Documentation_snapshot_site.undrawn) ->
      let where = match location with
        | Some (uri, line) -> Printf.sprintf "%s:%d" (display uri) line
        | None -> page in
      Printf.eprintf "  %s: a TikZ picture could not be drawn: %s\n" where reason) report.undrawn;
  List.iteri (fun index (page, href) ->
      if index < 20 then Printf.eprintf "  %s links %s, which no page defines\n" page href) report.dangling;
  if report.dangling <> [] then Printf.eprintf "graded_cli: %d linked places are not in the site\n" (List.length report.dangling);
  List.iteri (fun index (page, id) ->
      if index < 20 then Printf.eprintf "  %s defines the anchor %s more than once\n" page id) report.duplicate_ids;
  if report.duplicate_ids <> [] then
    Printf.eprintf "graded_cli: %d anchors are defined more than once\n" (List.length report.duplicate_ids);
  if report.undrawn <> [] then Printf.eprintf "graded_cli: %d TikZ pictures could not be drawn\n" (List.length report.undrawn);
  List.iter (fun name -> Printf.eprintf "  %s names %s, which no theory declares\n" snapshot.diagnostic_source name) report.unresolved;
  if report.unresolved <> [] then
    Printf.eprintf "graded_cli: %d names in the catalogue resolve to no declaration\n" (List.length report.unresolved);
  List.iter (fun (entry : Graded_presentation.Documentation_snapshot.misgraded) ->
      Printf.eprintf "  %s lists %s at grade %s, but %s\n" snapshot.diagnostic_source (String.concat ", " entry.names)
        (String.concat ", " entry.stated)
        (if entry.proved = [] then "none of them is a fact" else "they are proved at " ^ String.concat ", " entry.proved))
    report.misgraded;
  if report.misgraded <> [] then
    Printf.eprintf "graded_cli: %d results in the catalogue are given grades their facts do not have\n" (List.length report.misgraded);
  List.iter (fun key -> Printf.eprintf "  the popup of %s cannot say where it is declared\n" key) report.unattributed;
  if report.unattributed <> [] then
    Printf.eprintf "graded_cli: %d declarations have no known origin\n" (List.length report.unattributed);
  List.iter (fun (set, count) -> Printf.eprintf "  %d declarations tagged %s\n" count set) report.tag_counts;
  List.iter (fun (declaration, tag) ->
      Printf.eprintf "  %s is tagged %s, which no set registered in %s has\n"
        declaration tag snapshot.diagnostic_source) report.unknown_tags;
  List.iter (fun (declaration, tag, reason) ->
      Printf.eprintf "  %s is tagged %s: %s\n" declaration tag reason) report.invalid_tags;
  if report.unknown_tags <> [] then Printf.eprintf "graded_cli: %d tags belong to no registered set\n" (List.length report.unknown_tags);
  if report.invalid_tags <> [] then Printf.eprintf "graded_cli: %d tags have a key their set does not allow\n" (List.length report.invalid_tags);
  if clean report then 0 else begin
    Printf.eprintf "graded_cli html: %s was left as it was\n%!" published;
    1
  end
  with
  | status -> status
  | exception Snapshot.Codec.Error {offset; message} ->
      Graded_presentation.Publication_error.fail (Printf.sprintf "documentation snapshot at byte %d: %s" offset message)

let run options ~output ?publication_output ?(documentation = []) ~require_documentation ~validate_library ~render_jobs ~tikz_jobs names =
  if render_jobs < 1 then raise (Runtime_options.Usage "render jobs must be positive");
  if tikz_jobs < 1 then raise (Runtime_options.Usage "TikZ jobs must be positive");
  (* A bad destination is found now, not after hours of checking. *)
  let published = Option.value ~default:output publication_output in
  List.iter Graded_presentation.Site_directory.validate_output [output; published];
  (* Without a theory named, the site documents the root's library and each
     library the library path offers, whole. A subset site names its
     theories and still reads every library, so that the catalogue's facts
     are found where they belong. *)
  let names = match names with
    | _ :: _ -> names
    | [] -> match Runtime_options.site_libraries options with
      | Some {owners = _ :: _ as owners; _} ->
        (* A library published elsewhere is not documented here. *)
        let owners = match linked options ~documentation with
          | Some published -> List.filter (fun owner -> Option.is_none (published owner)) owners
          | None -> owners in
        (* Each phase is this invocation again; the public one reports. *)
        if Option.is_none (Site_process.current ()) then
          Printf.eprintf "graded_cli html: documenting the libraries from %s\n%!"
            (String.concat ", " (List.map Graded.Theory_name.to_string owners));
        owners
      | Some _ | None -> raise (Runtime_options.Usage "html requires a theory name, unless its root holds a library") in
  Site_process.dispatch ~beside:output
    ~check:(fun snapshot_directory ->
      try check_snapshot options ~snapshot_directory ~published ~documentation ~require_documentation ~validate_library names
      with Control_exception.Resource_limit ({cause = Memory; _} as limit) ->
        raise (Control_exception.Resource_limit (Control_exception.extend limit (memory_stop_advice ()))))
    ~render:(fun snapshot_directory ->
      render_snapshot options ~snapshot_directory ~output ~published ~render_jobs ~tikz_jobs)

let publish_synopsis = "graded_cli publish --stage DIRECTORY --output DIRECTORY"

let publish () =
  let stage = ref None and output = ref None in
  let extra = [
    "--stage", Arg.String (fun value -> stage := Some value), "DIRECTORY The complete site to install, a sibling of the output";
    "--output", Arg.String (fun value -> output := Some value), "DIRECTORY Where to install it"] in
  let _, arguments = Runtime_options.parse ~common:[] ~usage:publish_synopsis ~extra () in
  match arguments, !stage, !output with
  | ["publish"], Some stage, Some output ->
      Graded_presentation.Site_directory.publish ~stage ~output ();
      Printf.eprintf "graded_cli publish: installed the complete site at %s\n%!" output;
      0
  | _ -> raise (Runtime_options.Usage "publish requires --stage DIRECTORY and --output DIRECTORY")
