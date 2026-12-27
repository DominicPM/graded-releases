(** MCP stdio bridge and explicit headless authority. Diagnostics use stderr. *)
let synopsis = "graded_mcp [--root DIRECTORY] [--library-path DIRECTORY] [--writable-library NAME] [--jobs N] [--ml-sdk DIRECTORY] [--ocamlc PROGRAM] [--ml-timeout SECONDS] \
                [--research-grace SECONDS] [--memory-limit MIB] [--standalone | --require-shared] [--require-build-match | --allow-build-mismatch] | --serve [--idle-seconds SECONDS] [--detach]]"

(* How long the orderly stop of a headless authority, which cancels and joins
   every connection and job, may take before the process exits regardless:
   beyond the longest connection and operation allowances. *)
let shutdown_seconds = 120.

let () =
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  Runtime_options.main ~program:"graded_mcp" ~workload:Routing ~usage:synopsis (fun () ->
      let standalone = ref false and require_shared = ref false and serve = ref false and require_build_match = ref false in
      let allow_build_mismatch = ref false in
      let idle_seconds = ref None and detach = ref false in
      let options, arguments = Runtime_options.parse ~research:true
          ~extra:["--standalone", Arg.Set standalone, " Run an independent service without attaching to a shared authority";
                  "--require-shared", Arg.Set require_shared, " Require a matching shared authority; never create a standalone service";
                  "--require-build-match", Arg.Set require_build_match,
                  " Refuse an authority of another build than this graded_mcp, whose style, structure and proof rules would otherwise apply to this session's edits";
                  "--allow-build-mismatch", Arg.Set allow_build_mismatch,
                  " Let an authority of another build than this graded_mcp prepare and apply this session's edits by its own style, structure and proof rules, which it otherwise refuses";
                  "--serve", Arg.Set serve, " Serve a shared headless research authority for this root until stopped";
                  "--idle-seconds", Arg.Float (fun seconds -> idle_seconds := Some seconds),
                  "SECONDS With --serve, stop once no agent is connected, no operation or job runs and no editor window is open for the root, for this long";
                  "--detach", Arg.Set detach, " With --serve, run in a session of its own, so that the process that started it may end first"]
          ~usage:synopsis () in
      if arguments <> [] then raise (Runtime_options.Usage "unexpected positional arguments");
      if List.length (List.filter Fun.id [!standalone; !require_shared; !serve]) > 1 then
        raise (Runtime_options.Usage "--standalone, --require-shared and --serve are mutually exclusive");
      if !serve && !require_build_match then raise (Runtime_options.Usage "--require-build-match applies to a bridge, not to --serve");
      if !standalone && !require_build_match then raise (Runtime_options.Usage "--require-build-match applies only when attaching to an authority");
      if !require_build_match && !allow_build_mismatch then
        raise (Runtime_options.Usage "--require-build-match and --allow-build-mismatch exclude each other");
      if (!serve || !standalone) && !allow_build_mismatch then
        raise (Runtime_options.Usage "--allow-build-mismatch applies only when attaching to an authority");
      (* Only the process serving research writes what it names writable;
         an authority it attached to would use its own libraries. *)
      if options.writable <> [] && not (!serve || !standalone) then
        raise (Runtime_options.Usage "--writable-library applies to the process serving research: give --standalone or --serve");
      if not !serve && (Option.is_some !idle_seconds || !detach) then
        raise (Runtime_options.Usage "--idle-seconds and --detach apply only with --serve");
      Option.iter (fun seconds -> if not (Float.is_finite seconds) || seconds <= 0. then
                      raise (Runtime_options.Usage "--idle-seconds must be a positive number of seconds")) !idle_seconds;
      (* A detached authority outlives the session of the process that
         started it, as an editor's language server, and its hangup. *)
      if !detach then (ignore (Unix.setsid ()); Sys.set_signal Sys.sighup Sys.Signal_ignore);
      let protocol = Unix.out_channel_of_descr (Unix.dup ~cloexec:true Unix.stdout) in
      Unix.dup2 Unix.stderr Unix.stdout;
      ignore (Graded_editor.Workspace.create options.root);
      let build = Graded_build.Build_identity.digest in
      let module Service = Graded_research.Research_service in
      let module Socket = Graded_research.Research_socket in
      let module Research_endpoint = Graded_research.Research_endpoint in
      let module Research_buffers = Graded_research.Research_buffers in
      (* A language server for the same root, of any build speaking the same
         bridge protocol, serves research from its own engine; without one, or
         while it is away, this process runs the same service itself. A
         service with live handles survives attachment; an empty idle one can
         release its cached theories. *)
      let create_service ?fallback ~headless () =
        (* A bridge only routes; a process that serves research checks, and
           protects its host as the editor's server does. *)
        Runtime_options.collect_for Checking;
        Runtime_options.protect_host ();
        Graded.Runtime_memory.serve_responsively ();
        Graded.Runtime_memory.on_long_pause (fun pause ->
            Graded.Stderr_line.print ("graded_mcp: " ^ Graded.Runtime_memory.describe_pause pause));
        let setup = Runtime_options.setup options in
        let {Runtime_options.workspace; base; backend; theory_images; admit; libraries; _} = setup in
        let authority = Graded.Theory_loader.authority ~source_exists:(Graded_editor.Workspace.readable workspace) ?verifier:(Runtime_options.verifier setup) ?recorded:(Runtime_options.recorded setup) ?admit base in
        Service.create ~jobs:options.jobs ?grace:options.research_grace ~authority ?theory_images
            ~headless ?fallback ~backend:(backend ()) ?libraries ~build ~workspace base in
      let standalone_service ~fallback =
        Service.standalone (fun () -> create_service ~fallback ~headless:false ()) in
      (* Attached research runs on the authority's engine, as it was
         started; these options matter only once this process serves alone. *)
      let on_attached endpoint =
        match List.filter (fun option -> List.mem option options.given)
                ["--jobs"; "--library-path"; "--memory-limit"; "--research-grace"; "--ml-sdk"; "--ocamlc"; "--ml-timeout"; "--artefacts"; "--artefact-cache"] with
        | [] -> ()
        | ignored ->
            let authority = Research_endpoint.description endpoint in
            let settings_notice = if !require_shared then "must be configured on that shared authority; standalone fallback is disabled"
              else "take effect only if it goes away and this process serves research itself" in
            Printf.eprintf "graded_mcp: attached to the %s for %s, which uses its own settings; %s %s\n%!"
              authority options.root (String.concat ", " ignored) settings_notice in
      if !serve then (
        close_out_noerr protocol;
        let service = create_service ~headless:true () in
        Fun.protect ~finally:(fun () -> Service.close service) (fun () ->
            let stopped = Atomic.make false and signalled = Atomic.make false in
            (* A first signal begins an orderly stop, which may wait for
               operations that are slow to be cancelled; a second ends the
               process at once, as does the stop itself outlasting
               [shutdown_seconds]. *)
            let stop _ =
              Atomic.set stopped true;
              if Atomic.exchange signalled true then (
                (try prerr_endline "graded_mcp: interrupted again; exiting without finishing the orderly stop" with _ -> ());
                Unix._exit 130) in
            let interrupt = Sys.signal Sys.sigint (Sys.Signal_handle stop)
            and terminate = Sys.signal Sys.sigterm (Sys.Signal_handle stop) in
            Fun.protect ~finally:(fun () -> Sys.set_signal Sys.sigint interrupt; Sys.set_signal Sys.sigterm terminate) (fun () ->
                let listener = try Socket.listen ~endpoint:Headless ~marker:(Service.handle_marker service) ~root:options.root ~build
                      ~unsaved:(fun _ -> Graded.Refusal.refuse "a headless authority does not supply editor buffers")
                      (fun peer -> Service.tools ~peer service)
                  with Socket.Occupied -> raise (Runtime_options.Usage "a shared headless authority already serves this root") in
                Fun.protect ~finally:(fun () -> Socket.close listener) (fun () ->
                    Printf.eprintf "graded_mcp: shared headless authority listening at %s\n%!" (Research_endpoint.endpoint_path Headless ~root:options.root);
                    (* Whether anything still needs the authority, looked at
                       about once a second, as asking editors costs a
                       directory listing. *)
                    let busy () = Socket.connected listener > 0 || not (Service.idle service) || Research_buffers.editors ~root:options.root in
                    let needed = ref (Unix.gettimeofday ()) and looked = ref 0. and maintained = ref (Unix.gettimeofday ()) in
                    while not (Atomic.get stopped) do
                      (try Unix.sleepf 0.2 with Unix.Unix_error (Unix.EINTR, _, _) -> ());
                      (* Its memory is looked after between calls as well. *)
                      let now = Unix.gettimeofday () in
                      if now -. !maintained >= Service.maintenance_interval then (
                        maintained := now;
                        Service.maintain service ~busy:false ~swap_used_bytes:(Graded_host.Process_memory.swap_used_bytes ()));
                      Option.iter (fun seconds ->
                          let now = Unix.gettimeofday () in
                          if now -. !looked >= 1. then (
                            looked := now;
                            if busy () then needed := now
                            else if now -. !needed >= seconds then (
                              Printf.eprintf "graded_mcp: no agent, operation, job or editor has needed the authority for %g s; stopping\n%!" seconds;
                              Atomic.set stopped true))) !idle_seconds
                    done;
                    (* From here the stop awaits the connections and the
                       service, whatever they are doing. *)
                    ignore (Graded.Domain_budget.spawn (fun () ->
                        Unix.sleepf shutdown_seconds;
                        (try prerr_endline (Printf.sprintf "graded_mcp: the orderly stop took longer than %g s; exiting" shutdown_seconds)
                         with _ -> ());
                        Unix._exit 1))))))
      else Graded_research.Research_bridge.serve_agent ~attach_to_authority:(not !standalone) ~require_shared:!require_shared ~require_build_match:!require_build_match
          ~allow_build_mismatch:!allow_build_mismatch ~on_attached ~root:options.root ~build
          ~standalone:standalone_service stdin protocol;
      0)
