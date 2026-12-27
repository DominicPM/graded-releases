(** Deliberately broken tactics, injected only in this test executable. The
    method [spin] creates a handle, then loops without ever polling its
    control; [stubborn] loops in the same way, but only until the file
    [release] exists, and then succeeds; [hold] writes a theory [Held.grd]
    and loads it as ["the probe"], whose check of [Held] lasts, after
    creating the file [holding], until the file [release] exists, so that
    loads needing [Held] await it; [deep] and [huge] return
    results nested too deeply, or too large, to be sent; [fault] breaks an
    internal invariant, raising {!Graded.Internal_error.Violated},
    [overflow] exhausts the stack, and [memory] raises [Out_of_memory], as
    an allocation the process cannot obtain does. Installing a file named [Faulty.grd]
    raises [Not_found], a fault no refusal describes. Usage: [research_probe --root DIRECTORY --research-grace SECONDS [--listen]].
    With [--listen] it serves the root's research socket as a language
    server of another build would, says [listening] and the socket's path on
    standard output, and stops at the end of standard input. Meanwhile each
    line [unsaved URI] or [saved URI] of its input marks the URI's editor
    buffer as holding unsaved changes or not, as buffer queries answer, and
    is acknowledged with [ok]. Otherwise it serves MCP on standard
    input and output. *)
open Graded
open Graded_research
module J = Graded_wire.Json

let () =
  Sys.set_signal Sys.sigpipe Sys.Signal_ignore;
  let root = Sys.argv.(2) and grace = float_of_string Sys.argv.(4) in
  let base = Foundation.create (Bootstrap.create ()) in
  let build = "research-probe" in
  let authority = Theory_loader.authority base in
  let pause phase =
    if Sys.file_exists (Filename.concat root ("pause-" ^ phase)) then (
      close_out (open_out (Filename.concat root ("reached-" ^ phase)));
      while true do Unix.sleepf 0.01 done) in
  let before_install uri = if Filename.basename uri = "Faulty.grd" then raise Not_found else pause "before" in
  let after_install _ = pause "installed" and after_remove _ = pause "removed" in
  let service = Research_service.create ~jobs:2 ~capacity:4 ~grace ~authority ~before_install ~after_install ~after_remove ~build ~workspace:(Graded_editor.Workspace.create root) base in
  let context = ref (fun (_ : J.t) -> J.Null) in
  let fragments = ref [||] and pressure_data = ref [||] in
  let wrap name call =
    if name = "graded_context" then context := call;
    if name = "graded_manage" then (fun arguments ->
        if J.member_opt "action" arguments = Some (J.String "collect") then pressure_data := [||];
        call arguments)
    else if name <> "graded_experiment" then call else fun arguments ->
      match List.assoc_opt "method" (J.as_object arguments) with
      | Some (J.String "spin") ->
          let opened = !context (J.Object []) in
          ignore (!context (J.Object ["context", J.member "context" opened;
              "declarations", J.String "def abandoned : prop where abandoned = true"]));
          (* Each worker signals after the last cancellable operation. *)
          let ready = Filename.concat root "spinning" in
          Out_channel.with_open_gen [Open_wronly; Open_creat; Open_append; Open_binary]
            0o600 ready (fun channel -> output_char channel '1');
          while true do Unix.sleepf 0.01 done;
          assert false
      | Some (J.String "stubborn") ->
          let release = Filename.concat root "release" in
          while not (Sys.file_exists release) do Unix.sleepf 0.01 done;
          J.Object ["released", J.Bool true]
      | Some (J.String "hold") ->
          Out_channel.with_open_text (Filename.concat root "Held.grd") (fun channel ->
              output_string channel "theory Held where\n");
          let backend control _ _ (document : Theory_syntax.t) =
            if Theory_name.to_string document.name = "Held" then (
              close_out (open_out (Filename.concat root "holding"));
              while not (Sys.file_exists (Filename.concat root "release")) do
                Search_control.poll control; Unix.sleepf 0.01
              done);
            Ok None in
          let workspace = Graded_editor.Workspace.create root in
          ignore (Theory_loader.shared_load ~requester:"the probe" ~backend:(Theory_document.backend backend) authority (Theory_name.of_string "Held")
                    ~read:(Graded_editor.Workspace.read workspace));
          J.Object ["released", J.Bool true]
      | Some (J.String "deep") ->
          J.Object ["deep", List.init 200 Fun.id |> List.fold_left (fun inner _ -> J.Object ["deep", inner]) J.Null]
      | Some (J.String "huge") -> J.Object ["huge", J.String (String.make (12 * 1024 * 1024) 'x')]
      | Some (J.String "fault") -> Internal_error.violated "an injected fault"
      | Some (J.String "overflow") -> raise Stack_overflow
      | Some (J.String "memory") -> raise Out_of_memory
      | Some (J.String "fragment") ->
          Gc.set {(Gc.get ()) with max_overhead = 1000000};
          Gc.full_major ();
          let baseline = Runtime_memory.usage () in
          let count = max 700000 (baseline.live_bytes / 20) in
          let populate () =
            let all = Array.init count (fun index -> Array.make 5 index) in
            Gc.full_major ();
            Array.init (count / 100) (fun index -> all.(index * 100)) in
          fragments := populate ();
          Gc.full_major (); Gc.full_major ();
          let stat = Runtime_memory.usage () in
          let mib = 1024 * 1024 in
          let budget = max 16 ((2 * stat.live_bytes + mib - 1) / mib) in
          Runtime_memory.configure ~mebibytes:budget;
          J.Object ["heapBytes", J.integer stat.heap_bytes; "liveBytes", J.integer stat.live_bytes;
                    "limitBytes", J.integer (budget * mib)]
      | Some (J.String "live-pressure") ->
          let budget = Option.get (Runtime_memory.usage ()).limit_bytes in
          pressure_data := Array.make (budget / (Sys.word_size / 8)) 0;
          Gc.full_major ();
          Search_control.poll (Option.get (Research_environment.active_control ()));
          J.Object []
      | _ -> call arguments in
  Fun.protect ~finally:(fun () -> Research_service.close service) (fun () ->
      if Array.length Sys.argv > 5 && Sys.argv.(5) = "--listen" then (
        let dirty = Atomic.make [] in
        let unsaved uris = List.filter (fun uri -> List.mem uri (Atomic.get dirty)) uris in
        let socket = Research_socket.listen ~marker:(Research_service.handle_marker service) ~root ~build ~unsaved (fun peer -> Research_service.tools ~wrap ~peer service) in
        print_endline ("listening " ^ Research_endpoint.path ~root);
        (try while true do
             let line = input_line stdin in
             (match String.index_opt line ' ' with
              | Some space ->
                  let uri = String.sub line (space + 1) (String.length line - space - 1) in
                  let others = List.filter ((<>) uri) (Atomic.get dirty) in
                  (match String.sub line 0 space with
                   | "unsaved" -> Atomic.set dirty (uri :: others)
                   | "saved" -> Atomic.set dirty others
                   | command -> failwith ("unknown probe command " ^ command))
              | None -> failwith ("unknown probe command " ^ line));
             print_endline "ok"
           done with End_of_file -> ());
        Research_socket.close socket)
      else
        let {Mcp_server.tools; load; finish} = Research_service.tools ~wrap service in
        Fun.protect ~finally:finish (fun () -> Mcp_server.serve (Mcp_server.create ~load ~version:build tools) stdin stdout))
