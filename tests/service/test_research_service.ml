(** Request validation at the checked-publication service boundary. *)
open Graded_research
open Check
module J = Graded_wire.Json

let commit_tool (session : Mcp_server.session) =
  match List.find_opt (fun (tool : Mcp_server.tool) -> tool.name = "graded_commit") session.tools with
  | Some tool -> tool
  | None -> failwith "graded_commit is unavailable"

let invalid_edit index =
  J.Object ["uri", J.String (Printf.sprintf "file:///invalid/%d.grd" index)]

let batch count =
  J.Object ["edits", J.Array (List.init count invalid_edit)]

let requested action =
  fst (Research_environment.with_request (Research_budget.parse (J.Object [])) (fun _ -> action ()))

let failure action =
  match action () with
  | _ -> failwith "the invalid request succeeded"
  | exception Tool_failure.Failed failure -> failure

let () =
  run "failed trace snapshots do not render or retain source closures" (fun () ->
      let open Graded in
      let source = Weak.create 1 and rendered = ref 0 in
      let marker = Failure "original failed action" in
      let budget = Research_budget.parse (J.Object ["trace", J.Bool true]) in
      let observed () =
        let captured = Source.make ~uri:"memory:///failed-trace" ~version:0 (String.make 65536 's') in
        Weak.set source 0 (Some captured);
        match Research_environment.with_request budget (fun _ ->
            Research_environment.traced ~on_profile:(fun _ -> failwith "no successful profile") (fun _ ->
                Proof_trace.span Proof_trace.Engine "failed engine"
                  ~detail:(fun () -> incr rendered; Source.uri captured)
                  (fun () -> raise marker))) with
        | _ -> failwith "the action unexpectedly succeeded"
        | exception Research_environment.Traced_failure failure ->
            check "the traced failure preserves its original exception identity" (failure.cause == marker);
            failure.profile in
      let json = observed () in
      check "failure reporting never invokes term renderers" (!rendered = 0);
      check "the snapshot contains only the bounded diagnostic profile"
        (J.member "detailsOmitted" (J.member "data" json) = J.Bool true);
      Gc.full_major (); Gc.full_major ();
      check "retaining the serialized failure does not retain its source" (not (Weak.check source 0));
      check "failure exits clear request and proof recorder roots"
        (Research_environment.active_control () = None && not (Proof_trace.on ()))
  );
  run "optional trace transport never replaces an oversized original failure" (fun () ->
      let base = Tool_failure.make (Tool_failure.Code.Diagnostic "proof.failed") "unchanged failure" in
      let detailed = {base with profile = Some (J.String (String.make (1024 * 1024) 'p'))} in
      check "oversized optional profile is omitted without changing the envelope"
        (Tool_failure.to_json detailed = Tool_failure.to_json base));
  run "failed session retirement clears only its own value graphs before metadata compaction" (fun () ->
      let module H = Research_handles in
      List.iter (fun error ->
          let fault = ref None and cancelled = Array.init 18 (fun _ -> Atomic.make false) in
          let table = H.create ~kind:(fun _ -> "source") ~weight:(fun _ -> 17)
              ~retains:(fun (_, source) -> [Research_handles.source source])
              ~before_end_commit:(fun () -> Option.iter raise !fault)
              ~on_retire:(fun (index, _) -> Atomic.set cancelled.(index) true) () in
          let dying = H.open_session table and active = H.open_session table in
          let sources = Weak.create 18 in
          let populate () =
            let source index =
              let source = Graded.Source.make ~uri:(Printf.sprintf "memory:///retired/%d" index) ~version:0 (String.make 65536 'r') in
              Weak.set sources index (Some source); source in
            let dying_ids = H.with_current (Some dying) (fun () ->
                List.init 16 (fun index -> H.add table (index, source index))) in
            let shared = source 16 in
            H.with_current (Some dying) (fun () ->
                ignore (H.add table (16, shared));
                H.resize table (List.hd dying_ids) ~weight:49);
            let shared_id, active_id = H.with_current (Some active) (fun () ->
                H.add table (16, shared), H.add table (17, source 17)) in
            dying_ids, shared_id, active_id in
          let dying_ids, shared_id, active_id = populate () in
          let before = H.retained_bytes table in
          fault := Some error;
          let caught = try ignore (H.end_session table dying); false with actual -> actual == error in
          fault := None;
          check "retirement preserves the initiating resource or foreign fault" caught;
          check "failed teardown immediately removes its live counts"
            (H.sessions table = 1 && H.total table = 2 && H.held table dying = 0);
          check "bookkeeping charge remains honestly conservative until reconciliation" (H.retained_bytes table = before);
          for index = 0 to 16 do
            check "every retiring value receives its nonblocking cancellation" (Atomic.get cancelled.(index))
          done;
          check "the unrelated owner's callback is never invoked" (not (Atomic.get cancelled.(17)));
          (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
          for index = 0 to 15 do
            check "retired source graphs collect before any map compaction" (not (Weak.check sources index))
          done;
          check "shared and unrelated source graphs remain live" (Weak.check sources 16 && Weak.check sources 17);
          H.with_current (Some active) (fun () ->
              check "unrelated live handles retain their exact values"
                (fst (H.get table shared_id) = 16 && fst (H.get table active_id) = 17));
          let dead action = H.with_current (Some dying) (fun () ->
              try ignore (action ()); false with Graded.Search_control.Cancelled -> true) in
          check "dead owners cannot retrieve their previous value" (dead (fun () -> H.get table (List.hd dying_ids)));
          check "dead owners cannot query their old namespace" (dead (fun () -> H.owned table));
          check "dead owners cannot publish another value" (dead (fun () ->
              H.add table (0, Graded.Source.make ~uri:"memory:///dead" ~version:0 "")));
          let expected = H.with_current (Some active) (fun () ->
              34 + Graded.Source.retained_bytes (snd (H.get table shared_id))
                 + Graded.Source.retained_bytes (snd (H.get table active_id))) in
          check "the next mutation reconciles shared-source and resized-payload charges exactly"
            (H.retained_bytes table = expected);
          check "repeated retirement is idempotent" (H.end_session table dying = []);
          ignore (H.end_session table active);
          check "the remaining owner closes normally with zero accounting"
            (H.total table = 0 && H.sessions table = 0 && H.retained_bytes table = 0))
        [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled;
         Graded.Work_budget.Exhausted; Failure "retirement preparation"; Sys.Break]);

  run "retirement drains all owner cells even when a cancellation callback faults" (fun () ->
      let module H = Research_handles in
      let called = Atomic.make 0 and sources = Weak.create 8 in
      let exception Callback_source of Graded.Source.t in
      let table = H.create ~kind:(fun _ -> "source")
          ~on_retire:(fun source -> Atomic.incr called; raise (Callback_source source)) () in
      let owner = H.open_session table in
      H.with_current (Some owner) (fun () ->
          for index = 0 to 7 do
            let source = Graded.Source.make ~uri:"memory:///retirement-callback" ~version:index (String.make 65536 'f') in
            Weak.set sources index (Some source);
            ignore (H.add table source)
          done);
      let caught = try ignore (H.end_session table owner); false with Callback_source _ -> true in
      check "the first callback fault propagates after every cell is cleared" (caught && Atomic.get called = 8);
      check "a faulted retirement is logically closed and idempotent"
        (H.sessions table = 0 && H.total table = 0 && H.end_session table owner = []);
      (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      for index = 0 to 7 do check "callback faults retain no source graph" (not (Weak.check sources index)) done;
      let fresh = H.open_session table in
      check "new activation compacts old IDs and succeeds" (H.sessions table = 1 && H.total table = 0);
      ignore (H.end_session table fresh));

  run "pending connection construction publishes neither handles nor fairness owners" (fun () ->
      let module H = Research_handles in
      let table = H.create ~kind:(fun _ -> "value") () in
      let other = H.create ~kind:(fun _ -> "value") () in
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:4 () in
      let owner = H.open_session table in
      Research_scheduler.attach scheduler owner;
      let share () = (Research_scheduler.load scheduler ~owner).share in
      let pending = H.reserve_session table in
      check "reserving an ID adds no live connection" (H.sessions table = 1 && share () = 4);
      List.iter (fun error ->
          let caught = try
              Research_scheduler.attach ~admit:(fun () -> raise error) scheduler (H.pending_owner pending);
              false
            with actual -> actual == error in
          check "failed final admission preserves the exact error" caught;
          check "failed admission changes neither owner table" (H.sessions table = 1 && share () = 4))
        [Out_of_memory; Stack_overflow; Failure "connection admission"; Sys.Break];
      invalid_with "pending connections cannot open in another table"
        "research pending session does not belong to this unopened connection"
        (fun () -> H.activate_session other pending);
      check "pending connections cannot open in another table" (H.sessions other = 0);
      Research_scheduler.attach ~admit:(fun () -> H.activate_session table pending)
        scheduler (H.pending_owner pending);
      check "successful admission publishes both owners together" (H.sessions table = 2 && share () = 2);
      ignore (H.end_session table (H.pending_owner pending));
      Research_scheduler.detach scheduler (H.pending_owner pending);
      invalid_with "a closed connection's reservation cannot be reused"
        "research pending session does not belong to this unopened connection"
        (fun () -> H.activate_session table pending);
      check "a closed connection's reservation cannot be reused" (H.sessions table = 1 && share () = 4);
      let next = H.reserve_session table in
      check "unused and closed reservations never reuse IDs" (H.pending_owner next > H.pending_owner pending);
      ignore (H.end_session table owner);
      Research_scheduler.detach scheduler owner);

  run "maintenance returns the free space of work that grew the heap as soon as the service is idle" (fun () ->
      let root = temporary_directory "graded-maintenance-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      Fun.protect ~finally:(fun () -> Research_service.close service) (fun () ->
          let compactions () = (Gc.quick_stat ()).compactions in
          (* Work that leaves garbage in the major heap's pools, in small
             blocks, as checking leaves it; the guard samples the heap at
             most every 20 ms. *)
          let grow mebibytes =
            let grown = ref [] in
            for _ = 1 to mebibytes * 8192 do grown := Array.make 15 0 :: !grown done;
            ignore (Sys.opaque_identity (List.length !grown));
            Unix.sleepf 0.05 in
          grow 320;
          let before = compactions () in
          Research_service.maintain service ~busy:true ~swap_used_bytes:0;
          check "the host's own work keeps its free space" (compactions () = before);
          Research_service.maintain service ~busy:false ~swap_used_bytes:0;
          check "once neither has work, the heap is compacted" (compactions () = before + 1);
          grow 16;
          Research_service.maintain service ~busy:true ~swap_used_bytes:0;
          Research_service.maintain service ~busy:false ~swap_used_bytes:0;
          check "work that grew it by little keeps it until the service has idled" (compactions () = before + 1)));

  run "failed tool construction leaves no ghost session or captured request source" (fun () ->
      let root = temporary_directory "graded-session-construction-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let service = Research_service.create ~jobs:1 ~capacity:4 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let live = Research_service.tools service in
      let prompt name arguments =
        (List.find (fun (tool : Mcp_server.tool) -> tool.name = name) live.tools).prompt (J.Object arguments) in
      check "status, polls, cancellations and releases are served promptly"
        (prompt "graded_status" [] && List.for_all (fun action -> prompt "graded_manage" ["action", J.String action])
           ["poll"; "cancel"; "release"]);
      check "a submission and a checkpoint wait for a call worker"
        (not (prompt "graded_manage" ["action", J.String "submit"]) && not (prompt "graded_manage" ["action", J.String "checkpoint"])
         && not (prompt "graded_context" []));
      let status_tool = List.find (fun (tool : Mcp_server.tool) -> tool.name = "graded_status") live.tools in
      let status () = status_tool.call (J.Object []) in
      let declared = List.map fst (J.as_object (J.member "properties" status_tool.output_schema)) in
      check "the status output schema declares every field the status reports"
        (List.for_all (fun (name, _) -> List.mem name declared) (J.as_object (status ())));
      let faults = [Out_of_memory; Stack_overflow; Failure "tool construction"; Sys.Break] in
      let stages = [1; List.length live.tools / 2; List.length live.tools] in
      let sources = Weak.create (List.length faults * List.length stages) in
      let fail index error stage =
        let source = Graded.Source.make ~uri:"memory:///tool-construction" ~version:index (String.make 65536 'c') in
        Weak.set sources index (Some source);
        let count = ref 0 in
        let wrap _ call =
          ignore (Sys.opaque_identity source);
          incr count;
          if !count = stage then raise error;
          call in
        let caught = try ignore (Research_service.tools ~wrap service); false with actual -> actual == error in
        check "tool-construction exceptions propagate unchanged" caught;
        let current = status () in
        check "failed constructors add no live connection" (J.member "connections" current = J.integer 1);
        check "failed constructors do not consume another connection's fair share"
          (J.member "connectionCapacity" current = J.integer 4) in
      List.iteri (fun f error -> List.iteri (fun p stage -> fail (f * List.length stages + p) error stage) stages) faults;
      (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      for index = 0 to Weak.length sources - 1 do
        check "failed constructors retain no wrap/source graph" (not (Weak.check sources index))
      done;
      let fresh = Research_service.tools service in
      let current = status () in
      check "construction still succeeds and installs real fairness ownership"
        (J.member "connections" current = J.integer 2 && J.member "connectionCapacity" current = J.integer 2);
      fresh.finish ();
      let current = status () in
      check "closing the fresh session restores the surviving connection"
        (J.member "connections" current = J.integer 1 && J.member "connectionCapacity" current = J.integer 4);
      live.finish ();
      Research_service.close service);

  run "untraced requests do not install an invisible proof observer" (fun () ->
      let module E = Research_environment in
      let config trace = Research_budget.parse (J.Object ["trace", J.Bool trace]) in
      let (sink, details, used), events = E.with_request (config false) (fun control ->
          Graded.Search_control.step control;
          Graded.Search_control.report control ~engine:"fixture" "unobserved progress";
          Graded.Search_control.has_trace control, Graded.Search_control.tracing control,
          Graded.Search_control.used control) in
      check "ordinary MCP loads remain eligible for explicitly configured proof artefacts"
        (not sink && not details && events = [] && used = 1);
      let (sink, details, used), events = E.with_request (config true) (fun control ->
          Graded.Search_control.step control;
          Graded.Search_control.report control ~engine:"fixture" "observed progress";
          Graded.Search_control.has_trace control, Graded.Search_control.tracing control,
          Graded.Search_control.used control) in
      check "requested traces still receive actual events under the same work accounting"
        (sink && details && used = 1 && List.length events = 1);
      let (sink, details), events = E.with_request (config true) (fun control ->
          for _ = 1 to 130 do Graded.Search_control.report control ~engine:"fixture" "bounded progress" done;
          Graded.Search_control.has_trace control, Graded.Search_control.tracing control) in
      check "a full requested trace stays observed and cannot turn into an artefact shortcut"
        (sink && not details && List.length events = 128));

  run "request scopes detach controls and source callbacks before reporting faults" (fun () ->
      let module E = Research_environment in
      let budget = Research_budget.parse (J.Object []) in
      let controls = Weak.create 12 and sources = Weak.create 12 in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled;
                    Failure "request fault"; Sys.Break] in
      let exercise index error during_install =
        let source = Graded.Source.make ~uri:"memory:///request-scope" ~version:index
            (String.make 65536 'x') in
        Weak.set sources index (Some source);
        let cancelled () = ignore (Sys.opaque_identity source); false in
        let hook phase = if phase = E.For_test.Request then (
          Weak.set controls index (E.active_control ());
          if during_install then raise error) in
        let caught = try
            E.with_callbacks ~cancelled ~activity:ignore (fun () ->
                E.For_test.with_installed hook (fun () ->
                    E.with_request budget (fun _ ->
                        let location = Graded.Trace_location.of_range
                            ~theory:(Graded.Theory_name.of_string "Request") (Graded.Source.whole source) in
                        Graded.Proof_trace.local ~label:"request fault" ~location (fun () -> raise error)))) |> ignore;
            false
          with exn -> exn == error in
        check "request installation and action faults retain their exact exception" caught;
        check "a failed root request leaves no active control" (E.active_control () = None) in
      List.iteri (fun index error ->
          exercise (2 * index) error true;
          exercise (2 * index + 1) error false) faults;
      let nested, _ = E.with_request budget (fun outer ->
          let nested, _ = E.with_request budget (fun inner -> inner == outer) in
          check "nested requests preserve their outer control" (match E.active_control () with Some current -> current == outer | None -> false);
          nested) in
      check "nested requests join one request without a second installation" nested;
      check "a successful root request also clears its control" (E.active_control () = None);
      (try raise Exit with Exit -> ());
      Gc.full_major (); Gc.full_major ();
      for index = 0 to 9 do
        check "failed request controls are not domain-local roots" (not (Weak.check controls index));
        check "failed request callbacks do not retain their source snapshots" (not (Weak.check sources index))
      done);

  run "releasing a finished job leaves no handle lock across its join" (fun () ->
      (* The child bounds a regression's deadlock; the gates establish the
         inverse admission ordering without relying on a fortunate race. *)
      check "job admission and release both finish" (succeeds_in_child [] (fun () ->
             let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
             let table = Research_handles.create ~kind:(fun _ -> "job") () in
             let owner = Research_handles.open_session table in
             Research_handles.set_current (Some owner);
             let old = Research_scheduler.start_job scheduler (fun _ -> Ok J.Null) in
             Research_scheduler.await_job old ~seconds:patience ~cancelled:(fun () -> false);
             if Research_scheduler.job_running old then failwith "job did not finish";
             let old_id = Research_handles.add table old in
             let admitting = Atomic.make false and released = Atomic.make false in
             let submit = Domain.spawn (fun () ->
                 Research_handles.set_current (Some owner);
                 Research_scheduler.start_job scheduler
                   ~admit:(fun job ->
                     Atomic.set admitting true;
                     while not (Atomic.get released) do Domain.cpu_relax () done;
                     ignore (Research_handles.add table job))
                   (fun _ -> Ok J.Null)) in
             while not (Atomic.get admitting) do Domain.cpu_relax () done;
             let removed = Research_handles.release table (fun _ -> [old_id]) in
             Atomic.set released true;
             (* The submitting domain still owns the scheduler lock until
                it can add its handle. Joining here must permit that add. *)
             List.iter (fun (_, job) -> Research_scheduler.join_job job) removed;
             let fresh = Domain.join submit in
             Research_scheduler.stop_jobs [fresh];
             ignore (Research_handles.end_session table owner);
             if Research_handles.total table <> 0 then failwith "handles remain")));

  run "request callback scopes restore domain state on every exit" (fun () ->
      let module E = Research_environment in
      let module H = Research_handles in
      let outer_cancel () = false and outer_activity _ = () in
      let inner_cancel () = true and inner_activity _ = () in
      let previous_owner = H.current () in
      let outer_owner = Research_owner.fresh () and inner_owner = Research_owner.fresh () in
      (* A job's domain is spawned only after the forking tests above. *)
      let job = Research_scheduler.start_job (Research_scheduler.create ~grace:1. ~capacity:1 ()) (fun _ -> Ok J.Null) in
      Research_scheduler.await_job job ~seconds:patience ~cancelled:(fun () -> false);
      Research_scheduler.join_job job;
      E.with_callbacks ~job:None ~cancelled:outer_cancel ~activity:outer_activity (fun () ->
          H.with_current (Some outer_owner) (fun () ->
              let restored () =
                check "the preceding cancellation callback is restored"
                  (Domain.DLS.get E.cancellation == outer_cancel);
                check "the preceding activity callback is restored"
                  (Domain.DLS.get E.activity_sink == outer_activity);
                check "the preceding job marker and namespace are restored"
                  (Option.is_none (Domain.DLS.get E.running_job) && H.current () = Some outer_owner) in
              let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled;
                            Failure "request callback fault"; Sys.Break] in
              List.iter (fun error ->
                  List.iter (fun during_install ->
                      let ran = ref false in
                      let hook phase = if during_install && phase = E.For_test.Callbacks then raise error in
                      let caught = try
                          E.For_test.with_installed hook (fun () ->
                              H.with_current (Some inner_owner) (fun () ->
                                  E.with_callbacks ~job:(Some job) ~cancelled:inner_cancel ~activity:inner_activity (fun () ->
                                      ran := true;
                                      check "the inner scope is installed before the action"
                                        (H.current () = Some inner_owner && Option.fold ~none:false ~some:(fun running -> running == job) (Domain.DLS.get E.running_job)
                                         && Domain.DLS.get E.cancellation == inner_cancel);
                                      if not during_install then raise error)));
                          false
                        with exn -> exn == error in
                      check "faults propagate unchanged from installation and action" caught;
                      check "installation faults do not execute the action" (!ran <> during_install);
                      restored ()) [true; false]) faults;
              E.with_callbacks ~job:(Some job) ~cancelled:inner_cancel ~activity:inner_activity (fun () -> ());
              restored ()));
      check "the caller's original namespace remains" (H.current () = previous_owner));

  run "an unknown handle is answered with the recovery of its kind" (fun () ->
      (* A checkpoint restores contexts and branches, not prepared edits or
         jobs, so the advice must follow the handle's kind. *)
      let table = Research_handles.create ~recovery:(fun kind -> "recover the " ^ kind) ~kind:(fun _ -> "edit") () in
      let owner = Research_handles.open_session table in
      Research_handles.set_current (Some owner);
      let edit = Research_handles.add table "edit" in
      Research_handles.remove table edit;
      let gone = failure (fun () -> Research_handles.get table edit) in
      check_eq "a released edit is unknown" ~show:Tool_failure.Code.to_string Handle_unknown gone.code;
      check "its advice is the recovery of edits" (contains gone.error "recover the edit");
      let foreign = failure (fun () -> Research_handles.id table "nothing") in
      check "a text naming no kind is advised as the empty kind" (contains foreign.error "recover the "
                                                                   && not (contains foreign.error "recover the edit")));
  run "a client tag scopes the handles of a shared session" (fun () ->
      let table = Research_handles.create ~kind:(fun _ -> "value") () in
      let session = Research_handles.open_session table in
      Research_handles.with_current (Some session) (fun () ->
          let as_client client action = Research_handles.with_client client action in
          let first = as_client (Some "first") (fun () -> Research_handles.add table "first's")
          and second = as_client (Some "second") (fun () -> Research_handles.add table "second's")
          and untagged = Research_handles.add table "untagged" in
          let foreign = failure (fun () -> as_client (Some "first") (fun () -> Research_handles.get table second)) in
          check "a client cannot use another client's handle, and is told whose it is"
            (foreign.code = Handle_unknown && contains foreign.error "created by client second");
          check "a client lists only its own handles"
            (as_client (Some "first") (fun () -> List.map fst (Research_handles.owned table)) = [first]);
          check "an untagged call uses and lists every handle of the session"
            (Research_handles.get table second = "second's" && List.length (Research_handles.owned table) = 3);
          let offered = ref [] in
          ignore (as_client (Some "second") (fun () ->
              Research_handles.release table (fun owned -> offered := owned; List.map (fun (id, _, _) -> id) owned)));
          check "a release offers a client only its own handles, with its tag"
            (!offered = [second, Some "second", "second's"]);
          check "the other clients' handles remain"
            (Research_handles.get table first = "first's" && Research_handles.get table untagged = "untagged"));
      ignore (Research_handles.end_session table session));
  run "release validates every selected owner before removing any handle" (fun () ->
      let table = Research_handles.create ~kind:(fun _ -> "value") () in
      let first = Research_handles.open_session table and second = Research_handles.open_session table in
      Research_handles.set_current (Some first);
      let mine = Research_handles.add table "mine" in
      Research_handles.set_current (Some second);
      let theirs = Research_handles.add table "theirs" in
      Research_handles.set_current (Some first);
      let rejected = failure (fun () -> Research_handles.release table (fun _ -> [mine; theirs])) in
      check_eq "foreign selection refuses the whole release" ~show:Tool_failure.Code.to_string Handle_unknown rejected.code;
      check_eq "the caller's value remains" ~show:Fun.id "mine" (Research_handles.get table mine);
      fails_with "validation exceptions preserve every handle"
        "refused"
        (fun () -> Research_handles.release table (fun _ -> failwith "refused"));
      check "validation exceptions preserve every handle" (Research_handles.total table = 2);
      let removed = Research_handles.release table (fun _ -> [mine; mine]) in
      check "release returns each value once for disposal outside the lock" (removed = [mine, "mine"]);
      ignore (Research_handles.end_session table first);
      ignore (Research_handles.end_session table second);
      Research_handles.set_current None);

  run "status reports theory images or their absence" (fun () ->
      let root = temporary_directory "graded-research-artefacts-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let status ?theory_images () =
        let service = Research_service.create ~jobs:1 ~capacity:1 ?theory_images ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
        let session = Research_service.tools service in
        Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
            let tool = List.find (fun (tool : Mcp_server.tool) -> tool.name = "graded_status") session.tools in
            J.member "artefacts" (tool.call (J.Object []))) in
      let off = status () in
      check "default status reports theory images off"
        (J.member "mode" off = J.String "off" && J.member "sourceProofsExecuted" off = J.Bool true);
      let directory = Filename.concat root "cache" in
      let theory_images = Graded.Theory_image.create ~secret:(String.make 32 's') ~directory:(Filename.concat directory "images") () in
      let cached = Fun.protect ~finally:(fun () -> Graded.Theory_image.close theory_images) (fun () ->
          status ~theory_images ()) in
      check "theory images report their mode, hits, misses and writes without claiming skipped proofs"
        (J.member "mode" cached = J.String "cache"
         && J.member "sourceProofsExecuted" cached = J.Bool true
         && List.for_all (fun field -> J.member field cached = J.integer 0)
           ["hits"; "misses"; "writes"; "fromImage"; "fromSource"]));

  run "failed attempt retirement detaches its value graphs before bookkeeping" (fun () ->
      let module H = Research_handles in
      List.iter (fun error ->
          let fault = ref None and cancelled = Array.init 11 (fun _ -> Atomic.make false) in
          let table = H.create ~kind:(fun _ -> "source") ~weight:(fun _ -> 17)
              ~retains:(fun (_, source) -> [Research_handles.source source])
              ~before_discard_commit:(fun () -> Option.iter raise !fault)
              ~on_retire:(fun (index, _) -> Atomic.set cancelled.(index) true) () in
          let owner = H.open_session table and other = H.open_session table in
          let sources = Weak.create 11 in
          let add index =
            let source = Graded.Source.make ~uri:"memory:///attempt-retirement" ~version:index (String.make 65536 'a') in
            Weak.set sources index (Some source);
            H.add table (index, source) in
          let input = H.with_current (Some owner) (fun () -> add 8)
          and other_input = H.with_current (Some other) (fun () -> add 9) in
          let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
          (* Leave the actual attempt log open so retirement itself can be
             faulted after the scheduler has released its worker scope. *)
          let attempt work = Research_scheduler.run scheduler ~owner ~tool:"retirement"
              ~steps:100 ~seconds:5 ~cancelled:(fun () -> false) ~discard:(H.discard table)
              ~complete:ignore (fun _ -> H.with_current (Some owner) (fun () ->
                  work (); Option.get (Research_attempt.current ()))) in
          let discarded = attempt (fun () ->
              for index = 0 to 7 do ignore (add index) done;
              ignore (H.add table (H.get table input))) in
          let preserved = ref input in
          let unrelated = attempt (fun () -> preserved := add 10) in
          let before = H.retained_bytes table in
          fault := Some error;
          let caught = match H.discard table discarded with
            | () -> false | exception actual -> actual == error in
          fault := None;
          check "the exact retirement fault propagates after detaching all values" caught;
          check "only the failed attempt loses its live handles and pending log"
            (H.total table = 3 && H.held table owner = 2 && H.held table other = 1
             && H.sessions table = 2 && H.pending_attempts table = 1);
          check "failed compaction keeps a conservative source charge" (H.retained_bytes table = before);
          for index = 0 to 8 do check "every discarded value is cancelled" (Atomic.get cancelled.(index)) done;
          check "other values receive no cancellation" (not (Atomic.get cancelled.(9) || Atomic.get cancelled.(10)));
          Gc.full_major (); Gc.full_major ();
          for index = 0 to 7 do
            check "discarded sources collect before any accounting compaction" (not (Weak.check sources index))
          done;
          check "shared inputs and another attempt's source remain live"
            (Weak.check sources 8 && Weak.check sources 9 && Weak.check sources 10);
          H.discard table discarded;
          let retained = H.with_current (Some owner) (fun () ->
              check "the earlier input remains usable" (fst (H.get table input) = 8);
              check "the unrelated attempt remains usable" (fst (H.get table !preserved) = 10);
              H.resize table input ~weight:17;
              Graded.Source.retained_bytes (snd (H.get table input)) +
              Graded.Source.retained_bytes (snd (H.get table !preserved))) in
          let retained = retained + H.with_current (Some other) (fun () ->
              Graded.Source.retained_bytes (snd (H.get table other_input))) in
          check "the next mutation reconciles all live payload and shared-source charges"
            (H.retained_bytes table = 51 + retained);
          H.discard table unrelated;
          ignore (H.end_session table owner); ignore (H.end_session table other);
          check "normal cleanup still empties every index and charge"
            (H.total table = 0 && H.retained_bytes table = 0 && H.pending_attempts table = 0))
        [Out_of_memory; Stack_overflow; Graded.Work_budget.Exhausted;
         Graded.Search_control.Cancelled; Failure "attempt bookkeeping"; Sys.Break]);

  run "attempt retirement drains every callback even when one raises" (fun () ->
      let module H = Research_handles in
      let error = Failure "attempt retirement callback" and called = Atomic.make 0 in
      let sources = Weak.create 8 in
      let table = H.create ~kind:(fun _ -> "source")
          ~on_retire:(fun _ -> Atomic.incr called; raise error) () in
      let owner = H.open_session table in
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let attempt = Research_scheduler.run scheduler ~owner ~tool:"retirement-callback"
          ~steps:100 ~seconds:5 ~cancelled:(fun () -> false) ~discard:(H.discard table)
          ~complete:ignore (fun _ -> H.with_current (Some owner) (fun () ->
              for index = 0 to 7 do
                let source = Graded.Source.make ~uri:"memory:///attempt-callback" ~version:index (String.make 65536 'c') in
                Weak.set sources index (Some source); ignore (H.add table source)
              done;
              Option.get (Research_attempt.current ()))) in
      let caught = match H.discard table attempt with
        | () -> false | exception actual -> actual == error in
      check "the first callback fault escapes only after every value has detached"
        (caught && Atomic.get called = 8 && H.total table = 0 && H.pending_attempts table = 0);
      H.discard table attempt;
      check "repeated discard invokes no callback twice" (Atomic.get called = 8);
      Gc.full_major (); Gc.full_major ();
      for index = 0 to 7 do check "callback error slots retain no source graph" (not (Weak.check sources index)) done;
      ignore (H.end_session table owner));

  run "failed handle publication preserves accounting and releases the proposed value" (fun () ->
      let fault = ref None in
      let table = Research_handles.create ~kind:(fun _ -> "source") ~weight:(fun _ -> 17)
          ~retains:(fun source -> [Research_handles.source source])
          ~before_add_commit:(fun () -> Option.iter raise !fault) () in
      let first = Research_handles.open_session table and second = Research_handles.open_session table in
      let shared = Graded.Source.make ~uri:"memory:///shared" ~version:0 "shared" in
      Research_handles.set_current (Some first);
      let a = Research_handles.add table shared in
      Research_handles.set_current (Some second);
      let b = Research_handles.add table shared in
      Research_handles.set_current (Some first);
      let bytes = Research_handles.retained_bytes table in
      let rejected exn =
        let source = Graded.Source.make ~uri:"memory:///failed" ~version:0 (String.make 65536 'x') in
        let weak = Weak.create 1 in Weak.set weak 0 (Some source);
        fault := Some exn;
        let propagated = try ignore (Research_handles.add table source); false with caught -> caught == exn in
        fault := None;
        check "the publication fault propagates unchanged" propagated;
        check "no new value or source reservation was published"
          (Research_handles.total table = 2 && Research_handles.held table first = 1
           && Research_handles.held table second = 1 && Research_handles.retained_bytes table = bytes
           && Research_handles.pending_attempts table = 0);
        check "both original handles remain usable" (Research_handles.get table a == shared);
        weak in
      let weak = List.map rejected [Out_of_memory; Failure "injected publication failure"; Graded.Search_control.Cancelled] in
      (* The most recent raised exception can be retained by the runtime for
         diagnostics. Replace it before testing reachability of failed work. *)
      (try raise Exit with Exit -> ());
      Gc.full_major (); Gc.full_major ();
      check "a failed addition retains no proposed source" (List.for_all (fun weak -> not (Weak.check weak 0)) weak);
      let c = Research_handles.add table shared in
      let serial (id : Research_handles.id) = int_of_string (List.nth (String.split_on_char ':' (id :> string)) 2) in
      check "failed publications consume no handle serial" (serial c = serial b + 1);
      Research_handles.remove table a;
      Research_handles.remove table c;
      check_eq "the other owner's shared source stays charged" ~show:string_of_int
        (Graded.Source.retained_bytes shared + 17) (Research_handles.retained_bytes table);
      ignore (Research_handles.end_session table first);
      ignore (Research_handles.end_session table second);
      check "releasing after failure clears all accounting"
        (Research_handles.total table = 0 && Research_handles.retained_bytes table = 0 && Research_handles.sessions table = 0);
      Research_handles.set_current None);

  run "failed publication leaves the attempt rollback log unchanged" (fun () ->
      let fault = ref false in
      let table = Research_handles.create ~kind:(fun _ -> "value") ~weight:Fun.id
          ~before_add_commit:(fun () -> if !fault then raise Out_of_memory) () in
      let owner = Research_handles.open_session table in
      Research_handles.set_current (Some owner);
      let earlier = Research_handles.add table 10 in
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let failed = try
          ignore (Research_scheduler.run scheduler ~owner ~tool:"publication" ~steps:10 ~seconds:5
              ~cancelled:(fun () -> false) ~discard:(Research_handles.discard table)
              ~complete:(Research_handles.complete table) (fun _ ->
                Research_handles.set_current (Some owner);
                ignore (Research_handles.add table 20);
                fault := true;
                let rejected = try ignore (Research_handles.add table 30); false with Out_of_memory -> true in
                fault := false;
                check "a failed addition preserves the earlier attempt entry"
                  (rejected && Research_handles.pending_attempts table = 1 && Research_handles.total table = 2
                   && Research_handles.retained_bytes table = 30);
                ignore (Research_handles.add table 40);
                raise (Failure "rollback this attempt")));
          false
        with Failure text -> text = "rollback this attempt" in
      check "failure discards every successful attempt addition and no input"
        (failed && Research_handles.pending_attempts table = 0 && Research_handles.total table = 1
         && Research_handles.retained_bytes table = 10 && Research_handles.get table earlier = 10);
      ignore (Research_handles.end_session table owner);
      Research_handles.set_current None);

  run "nested claims retain charged ancestry within the checkpoint nesting bound" (fun () -> requested (fun () ->
      let root = temporary_directory "graded-claim-retention-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let environment = Research_environment.create ~jobs:1 ~before_install:ignore ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let context = Research_branches.open_context environment () in
      let table = Research_handles.create ~kind:(fun _ -> "branch") ~weight:Research_branches.retained_text_bytes () in
      let owner = Research_handles.open_session table in
      Research_handles.set_current (Some owner);
      let build () =
        let initial = Research_branches.formulate context "lemma root: shows p \u{21D2} p" in
        let weak = Weak.create 1 in Weak.set weak 0 (Some initial);
        let first_bytes = Research_branches.retained_text_bytes initial in
        let rec nest depth id =
          if depth = Research_branches.claim_limit then id
          else
            let parent = Research_handles.get table id in
            let child = Research_branches.formulate_local parent "have h: p \u{21D2} p" in
            let next = Research_handles.add table child in
            Research_handles.remove table id;
            check "releasing an ancestor's handle leaves only the current handle" (Research_handles.total table = 1);
            check "ancestor declarations remain charged"
              (Research_handles.retained_bytes table > first_bytes + depth * String.length "have h: p \u{21D2} p");
            nest (depth + 1) next in
        let last = nest 0 (Research_handles.add table initial) in
        weak, last in
      let weak, last = build () in
      Gc.full_major ();
      check "the current claim really owns its released ancestor" (Weak.check weak 0);
      let bytes = Research_handles.retained_bytes table in
      let exhausted = try
          ignore (Graded.Work_budget.with_limit ~steps:1 ~poll:(fun () -> ()) (fun () ->
              Research_branches.retained_text_bytes (Research_handles.get table last))); false
        with Graded.Work_budget.Exhausted -> true in
      let cancelled = try
          ignore (Graded.Work_budget.with_limit ~steps:max_int ~poll:(fun () -> raise Graded.Search_control.Cancelled)
              (fun () -> Research_branches.retained_text_bytes (Research_handles.get table last))); false
        with Graded.Search_control.Cancelled -> true in
      check "ancestry accounting propagates exhaustion and cancellation" (exhausted && cancelled);
      let too_deep = failure (fun () ->
          Research_branches.formulate_local (Research_handles.get table last) "not even parsed at the bound") in
      check_eq "excess nesting gives an explicit refusal before parsing" ~show:Tool_failure.Code.to_string Branch_claim_limit too_deep.code;
      check "refusal leaves the retained handle and all accounting intact"
        (Research_handles.total table = 1 && Research_handles.retained_bytes table = bytes);
      let prove_preserved () =
        let proved = Research_branches.experiment ~parent:(last :> string) (Research_handles.get table last)
            (Research_branches.Method "iprover") in
        check "the refused fork's existing input can still be proved" (Option.is_some proved.theorem) in
      prove_preserved ();
      Research_handles.remove table last;
      (try raise Exit with Exit -> ());
      Gc.full_major (); Gc.full_major ();
      check "releasing the last claim frees all ancestor branch objects" (not (Weak.check weak 0));
      check "the full cumulative reservation is released" (Research_handles.retained_bytes table = 0);
      (* Scoped composition still reconstructs in the parent's exact context. *)
      let normal = Research_branches.formulate context "lemma identity: shows p \u{21D2} p" in
      let child = Research_branches.formulate_local normal "have identity: p \u{21D2} p" in
      let proved = Research_branches.experiment ~parent:"child" child (Research_branches.Method "iprover") in
      let joined = Research_branches.compose ~parent:"root" ~proof:proved normal in
      let completed = Research_branches.experiment ~parent:"joined" joined (Research_branches.Method "iprover") in
      check "ordinary scoped proof composition still reconstructs a theorem" (Option.is_some completed.theorem);
      ignore (Research_handles.end_session table owner);
      Research_handles.set_current None));

  run "empty experiments consume retained replay-entry allowance" (fun () -> requested (fun () ->
      let root = temporary_directory "graded-command-retention-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let environment = Research_environment.create ~jobs:1 ~before_install:ignore ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let context = Research_branches.open_context environment () in
      let initial = Research_branches.formulate context "lemma root: shows p" in
      let next = Research_branches.experiment ~parent:"root" initial (Research_branches.Commands "") in
      check "an empty command's list cell is no longer free"
        (Research_branches.retained_text_bytes next > Research_branches.retained_text_bytes initial)));

  run "resizing a retained handle is owner checked and preserves source reservations" (fun () ->
      let source = Graded.Source.make ~uri:"memory:///shared-resize" ~version:0 "source" in
      let bytes = Graded.Source.retained_bytes source in
      let table = Research_handles.create ~kind:(fun _ -> "value") ~weight:Fun.id ~retains:(fun _ -> [Research_handles.source source]) () in
      let first = Research_handles.open_session table and second = Research_handles.open_session table in
      Research_handles.set_current (Some first);
      let a = Research_handles.add table 10 in
      Research_handles.set_current (Some second);
      let b = Research_handles.add table 20 in
      let refused = failure (fun () -> Research_handles.resize table a ~weight:30) in
      check_eq "another session cannot resize a reservation" ~show:Tool_failure.Code.to_string Handle_unknown refused.code;
      check "foreign resizing changes no accounting" (Research_handles.retained_bytes table = bytes + 30);
      Research_handles.set_current (Some first);
      Research_handles.resize table a ~weight:(Research_handles.owner_byte_limit - bytes);
      let before = Research_handles.retained_bytes table in
      let refused = failure (fun () -> Research_handles.resize table a ~weight:Research_handles.owner_byte_limit) in
      check_eq "resizing includes the owner's existing source charge" ~show:Tool_failure.Code.to_string Handle_memory_limit refused.code;
      check "quota refusal preserves counts, input value and reservations"
        (Research_handles.retained_bytes table = before && Research_handles.total table = 2 && Research_handles.get table a = 10);
      Research_handles.resize table a ~weight:0;
      check "shrinking a payload keeps its shared source live" (Research_handles.retained_bytes table = bytes + 20);
      ignore (Research_handles.end_session table first);
      Research_handles.set_current (Some second);
      Research_handles.remove table b;
      check "the final release frees the resized source and payload" (Research_handles.retained_bytes table = 0);
      ignore (Research_handles.end_session table second);
      Research_handles.set_current None);

  run "resizing enforces the shared quota across independent owners" (fun () ->
      let table = Research_handles.create ~kind:(fun _ -> "reservation") ~weight:Fun.id () in
      let owners = List.init 4 (fun _ ->
          let owner = Research_handles.open_session table in
          Research_handles.set_current (Some owner);
          ignore (Research_handles.add table Research_handles.owner_byte_limit);
          owner) in
      let final = Research_handles.open_session table in
      Research_handles.set_current (Some final);
      let id = Research_handles.add table 0 in
      let refused = failure (fun () -> Research_handles.resize table id ~weight:1) in
      check "a fifth owner's resize cannot exceed the shared byte allowance"
        (refused.code = Handle_memory_limit && Research_handles.retained_bytes table = Research_handles.byte_limit
         && Research_handles.get table id = 0);
      List.iter (fun owner -> ignore (Research_handles.end_session table owner)) (final :: owners);
      check "ending owners releases every synthetic reservation" (Research_handles.retained_bytes table = 0);
      Research_handles.set_current None);

  run "synchronous wall limits include call-worker waiting but job limits do not" (fun () ->
      let root = temporary_directory "graded-worker-deadline-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let ran = Atomic.make 0 in
      let wrap name call = if name = "graded_context" then (fun _ ->
          Atomic.incr ran;
          Unix.sleepf 0.15;
          Option.iter Graded.Search_control.poll (Research_environment.active_control ());
          J.Object []) else call in
      let session = Research_service.tools ~wrap service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let tool name = List.find (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools in
          let arguments = J.Object ["seconds", J.integer 1] in
          let refused = Mcp_server.For_test.with_request_waited 2. (fun () ->
              failure (fun () -> (tool "graded_context").call arguments)) in
          check "an expired worker queue does not begin proof work"
            (refused.code = Research_timeout && Atomic.get ran = 0);
          check "a queue timeout reports the original waiting time"
            (Option.fold ~none:false ~some:(fun usage -> J.as_integer (J.member "queuedMilliseconds" usage) >= 2000) refused.usage);
          let exhausted = Mcp_server.For_test.with_request_waited 0.95 (fun () ->
              failure (fun () -> (tool "graded_context").call arguments)) in
          check "admission does not reset the remainder of a synchronous budget"
            (exhausted.code = Research_timeout && Atomic.get ran = 1);
          let submitted = Mcp_server.For_test.with_request_waited 2. (fun () ->
              (tool "graded_manage").call (J.Object ["action", J.String "submit";
                "tool", J.String "graded_context"; "arguments", arguments])) in
          let completed = (tool "graded_manage").call (J.Object ["action", J.String "poll";
              "handle", J.member "job" submitted; "waitSeconds", J.integer 5]) in
          check "managed work retains its full admission-based limit"
            (J.member "status" completed = J.String "completed" && Atomic.get ran = 2);
          check "the simulated transport scope restores worker accounting" (Mcp_server.request_waited () = 0.)));
  run "a live capture states what it needs and takes the current version by default" (fun () ->
      let root = temporary_directory "graded-live-capture-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let context = List.find (fun (tool : Mcp_server.tool) -> tool.name = "graded_context") session.tools in
          check "the schema requires a position with a uri, and not a version"
            (J.member_opt "dependentRequired" context.input_schema
             = Some (J.Object ["uri", J.Array [J.String "line"; J.String "character"]])
             && J.member_opt "required" context.input_schema = Some (J.Array []));
          check "a capture without its position is refused as an invalid argument"
            ((failure (fun () -> context.call (J.Object ["uri", J.String ("file://" ^ root ^ "/A.grd")]))).code
             = Argument_invalid);
          check "the schema states that at most one selector is given, as JSON Schema does"
            (match J.member_opt "not" context.input_schema with
             | Some forbidden -> List.length (J.as_array (J.member "anyOf" forbidden)) = 6
                                 && List.mem (J.Object ["required", J.Array [J.String "theory"; J.String "uri"]])
                                   (J.as_array (J.member "anyOf" forbidden))
             | None -> false);
          let conflict = failure (fun () -> context.call (J.Object ["theory", J.String "A";
                                                                    "uri", J.String ("file://" ^ root ^ "/A.grd")])) in
          check_eq "a selector that conflicts is refused as a conflict before the position its uri would need"
            ~show:Fun.id "uri: supply one of theory or uri, not both" conflict.error));
  run "an argument error names the field the tool expects" (fun () ->
      let root = temporary_directory "graded-argument-names-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let manage = List.find (fun (tool : Mcp_server.tool) -> tool.name = "graded_manage") session.tools in
          let refused arguments = failure (fun () -> manage.call (J.Object arguments)) in
          let unknown = refused ["action", J.String "poll"; "job", J.String "j1"] in
          check ("an unknown argument lists every accepted one: " ^ unknown.error)
            (unknown.code = Argument_invalid && String.starts_with ~prefix:"job: unknown argument" unknown.error
             && Graded.Text.contains unknown.error "Accepted: action, allExcept, arguments,"
             && Graded.Text.contains unknown.error " handle, handles,"
             && not (Graded.Text.contains unknown.error "did you mean"));
          let misspelt = refused ["action", J.String "poll"; "hadnle", J.String "j1"] in
          check ("a misspelt argument suggests its nearest spelling: " ^ misspelt.error)
            (String.starts_with ~prefix:"hadnle: unknown argument; did you mean handle" misspelt.error);
          let position = refused ["action", J.String "submit"; "tool", J.String "graded_context";
                                  "arguments", J.Object ["uri", J.String ("file://" ^ root ^ "/A.grd")]] in
          check ("a job's arguments are checked when it is submitted: " ^ position.error)
            (position.code = Argument_invalid && position.error = "arguments.line: required with uri, but absent");
          let submitted_unknown = refused ["action", J.String "submit"; "tool", J.String "graded_context";
                                           "arguments", J.Object ["theorem", J.String "A"]] in
          check ("a job's unknown argument is located under arguments: " ^ submitted_unknown.error)
            (String.starts_with ~prefix:"arguments.theorem: unknown argument; did you mean theory?" submitted_unknown.error)));
  run "replaying an application interrupted before its end was recorded settles it from the files" (fun () ->
      let root = temporary_directory "graded-indeterminate-" in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let apply = List.find (fun (tool : Mcp_server.tool) -> tool.name = "graded_apply") session.tools in
          let workspace = Graded_editor.Workspace.create root in
          let file name text =
            let path = Filename.concat root (name ^ ".grd") in
            Option.iter (fun text -> Out_channel.with_open_bin path (fun channel -> output_string channel text)) text;
            Graded_editor.Workspace.uri_of_path path in
          let replay key token = apply.call (J.Object ["token", J.String token; "idempotencyKey", J.String key]) in
          let statuses result = List.map (fun file -> J.member "status" file) (J.field "edits" J.as_array result) in
          (* Each intent writes A from "old" to "new" and creates B. *)
          let intent key ~a ~b =
            let a = file ("A" ^ key) a and b = file ("B" ^ key) b in
            Research_commit.record_intent workspace ~key ~token:key [a, Some "old", Some "new"; b, None, Some "new"] in
          intent "Whole" ~a:(Some "new") ~b:(Some "new");
          intent "Part" ~a:(Some "new") ~b:None;
          intent "None" ~a:(Some "old") ~b:None;
          intent "Changed" ~a:(Some "other") ~b:(Some "new");
          let whole = replay "Whole" "Whole" in
          check "an interrupted application whose files all hold their new text replays as applied"
            (J.member "status" whole = J.String "applied" && statuses whole = [J.String "applied"; J.String "applied"]
             && J.member "status" (replay "Whole" "Whole") = J.String "applied");
          let part = replay "Part" "Part" in
          check "one that changed some files and left the rest at their old text replays as partial"
            (J.member "status" part = J.String "partial" && statuses part = [J.String "applied"; J.String "not_applied"]);
          check "one that changed nothing frees its key, as an unknown token"
            ((failure (fun () -> replay "None" "None")).code = Handle_unknown
             && Option.is_none (Research_commit.recorded workspace ~key:"None"));
          let changed = failure (fun () -> replay "Changed" "Changed") in
          check "a file holding neither text is a non-retryable commit.indeterminate listing the outcomes"
            (changed.code = Commit_indeterminate && not changed.retryable
             && List.map (J.member "status") changed.errors = [J.String "unknown"; J.String "applied"]);
          let uri = file "Finished" None in
          Research_commit.record workspace ~key:"finished" ~token:"edit-2" ~status:"applied" [uri, Some "intended"];
          check "a recorded success still replays as one"
            (J.member "replayed" (replay "finished" "edit-2") = J.Bool true)));
  run "a poll's waitSeconds is not limited by its own seconds" (fun () ->
      let root = temporary_directory "graded-poll-wait-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let wrap name call = if name = "graded_context" then (fun _ -> Unix.sleepf 0.5; J.Object []) else call in
      let session = Research_service.tools ~wrap service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let tool name = List.find (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools in
          let manage fields = (tool "graded_manage").call (J.Object fields) in
          let submitted = manage ["action", J.String "submit"; "tool", J.String "graded_context"; "arguments", J.Object []] in
          let polled = Mcp_server.For_test.with_request_waited 0.95 (fun () ->
              manage ["action", J.String "poll"; "handle", J.member "job" submitted; "waitSeconds", J.integer 5; "seconds", J.integer 1]) in
          check "a poll waits for the job although its own seconds are spent"
            (J.member "status" polled = J.String "completed")));
  run "completed server jobs charge resident JSON before publication" (fun () ->
      let root = temporary_directory "graded-job-storage-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let wrap name call = if name = "graded_context" then (fun _ ->
          J.Object ["items", J.Array (List.init 100000 (fun index -> J.integer (index mod 10)))]) else call in
      let session = Research_service.tools ~wrap service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let tool name = List.find (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools in
          let manage fields = (tool "graded_manage").call (J.Object fields) in
          let submitted = manage ["action", J.String "submit"; "tool", J.String "graded_context"; "arguments", J.Object []] in
          let id = J.member "job" submitted in
          let completed = manage ["action", J.String "poll"; "handle", id; "waitSeconds", J.integer 5] in
          check "the small-wire result completes" (J.member "status" completed = J.String "completed");
          let result = J.member "result" completed in
          let wire = J.encoded_size result in
          let status () = (tool "graded_status").call (J.Object []) in
          let charged = J.field "retainedSourceBytes" J.as_integer (status ()) in
          check "wire size and retained tree storage are independently accounted"
            (wire < 1024 * 1024 && charged > 10 * wire && charged > 4 * 1024 * 1024);
          ignore (manage ["action", J.String "release"; "handles", J.Array [id]]);
          check "releasing the terminal job releases its full resized charge"
            (J.member "retainedSourceBytes" (status ()) = J.integer 0)));

  run "retained payload quotas are reclaimed when handles are released" (fun () ->
      let table = Research_handles.create ~kind:(fun _ -> "payload") ~weight:Fun.id () in
      let owner = Research_handles.open_session table in
      Research_handles.set_current (Some owner);
      let first = Research_handles.add table (100 * 1024 * 1024) in
      let refused = match Research_handles.add table (100 * 1024 * 1024) with
        | _ -> false | exception Tool_failure.Failed failure -> failure.code = Handle_memory_limit in
      check "payload bytes have a per-session bound" refused;
      Research_handles.remove table first;
      ignore (Research_handles.add table (100 * 1024 * 1024));
      ignore (Research_handles.end_session table owner);
      check_eq "ending a session releases its payload reservation" ~show:string_of_int 0 (Research_handles.retained_bytes table);
      Research_handles.set_current None);

  run "source accounting shares snapshots and releases the last owner" (fun () ->
      let table = Research_handles.create ~kind:(fun _ -> "source") ~retains:(fun source -> [Research_handles.source source]) () in
      let owner = Research_handles.open_session table in
      Research_handles.set_current (Some owner);
      let source = Graded.Source.make ~uri:"memory:///shared" ~version:0 "shared payload" in
      let bytes = Graded.Source.retained_bytes source in
      let first = Research_handles.add table source and second = Research_handles.add table source in
      check_eq "a shared source is accounted once" ~show:string_of_int bytes (Research_handles.retained_bytes table);
      Research_handles.remove table first;
      check_eq "one remaining handle keeps the source charged" ~show:string_of_int bytes (Research_handles.retained_bytes table);
      Research_handles.remove table second;
      check_eq "the final release frees its byte allowance" ~show:string_of_int 0 (Research_handles.retained_bytes table);
      ignore (Research_handles.end_session table owner);
      Research_handles.set_current None);

  run "source quotas include line indexes and URI storage" (fun () ->
      let table = Research_handles.create ~kind:(fun _ -> "source")
          ~weight:(fun _ -> 124 * 1024 * 1024) ~retains:(fun source -> [Research_handles.source source]) () in
      let owner = Research_handles.open_session table in
      Research_handles.set_current (Some owner);
      let reject source =
        let refused = failure (fun () -> Research_handles.add table source) in
        check_eq "the full source footprint can refuse an otherwise small payload" ~show:Tool_failure.Code.to_string Handle_memory_limit refused.code;
        check "a rejected snapshot consumes no quota" (Research_handles.total table = 0 && Research_handles.retained_bytes table = 0) in
      reject (Graded.Source.make ~uri:"memory:///lines" ~version:0 (String.make (1024 * 1024) '\n'));
      reject (Graded.Source.make ~uri:(String.make (5 * 1024 * 1024) 'u') ~version:0 "");
      let ordinary = Graded.Source.make ~uri:"memory:///one-line" ~version:0 (String.make (1024 * 1024) 'x') in
      let id = Research_handles.add table ordinary in
      check "equal-length ordinary text still fits the remaining allowance"
        (Research_handles.retained_bytes table = 124 * 1024 * 1024 + Graded.Source.retained_bytes ordinary);
      Research_handles.remove table id;
      ignore (Research_handles.end_session table owner);
      Research_handles.set_current None);

  run "graded_commit validates its enlarged batch boundary before decoding edits" (fun () ->
      let root = temporary_directory "graded-research-service-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let commit = commit_tool session in
          let edits_schema = J.member "edits" (J.member "properties" commit.input_schema) in
          check_eq "the schema advertises the minimum batch size" ~show:(fun value -> J.encode value)
            (J.integer 1) (J.member "minItems" edits_schema);
          check_eq "the schema advertises the maximum batch size" ~show:(fun value -> J.encode value)
            (J.integer Research_service.max_batch_edits) (J.member "maxItems" edits_schema);
          let expected = Printf.sprintf "a batch contains between 1 and %d file edits"
              Research_service.max_batch_edits in
          let empty = failure (fun () -> commit.call (batch 0)) in
          check_eq "an empty batch reports the supported range" ~show:Fun.id expected empty.error;
          let oversized = failure (fun () ->
              commit.call (batch (Research_service.max_batch_edits + 1))) in
          check_eq "one edit beyond the bound reports the same range" ~show:Fun.id expected oversized.error;
          let boundary = failure (fun () ->
              commit.call (batch Research_service.max_batch_edits)) in
          check_eq "the boundary passes size validation and reaches edit decoding" ~show:Fun.id
            "a file edit takes exactly one of text, textFile, replacements or delete, or moveFrom alone to move a theory \
             unchanged to another library" boundary.error));
  run "a name read as a variable where a checked theory the context never imported declares a constant is warned about" (fun () ->
      let root = temporary_directory "graded-research-hidden-" in
      let write name text = Out_channel.with_open_text (Filename.concat root (name ^ ".grd")) (fun channel -> output_string channel text) in
      write "Lib" "theory Lib where\ndef beacon_light : prop \u{2192} prop where beacon_light p = p\n";
      write "Other" "theory Other where\n";
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let service = Research_service.create ~jobs:1 ~capacity:2 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      (* An experiment that, after the checking it does, searches until its
         limit stops it, as a proof that cannot succeed may. *)
      let wrap name call = if name <> "graded_experiment" then call else fun arguments ->
          (try ignore (call arguments) with Tool_failure.Failed _ | Graded.Diagnostic.Rejected _ -> ());
          let control = Option.get (Graded_research.Research_environment.active_control ()) in
          while true do Graded.Search_control.poll control; Unix.sleepf 0.01 done;
          J.Null in
      let session = Research_service.tools ~wrap service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let tool name = match List.find_opt (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools with
            | Some tool -> tool | None -> failwith (name ^ " is unavailable") in
          let context = tool "graded_context" and formulate = tool "graded_formulate" and experiment = tool "graded_experiment" in
          let reported = "\u{201C}beacon_light\u{201D} is bound as a variable here; Lib declares a constant \u{201C}beacon_light\u{201D}: import it to use the constant." in
          let messages json = match J.member_opt "warnings" json with
            | Some (J.Array warnings) -> List.map (fun warning -> J.field "message" J.as_string warning) warnings
            | _ -> [] in
          let names list = J.Array (List.map (fun name -> J.String name) list) in
          let opened imports = context.call (J.Object ["imports", names imports]) in
          let handle json = J.member "context" json in
          let statement = "lemma general: shows beacon_light p = p" in
          let proved = "lemma general: shows beacon_light p \u{21D2} beacon_light p by iprover" in
          check_eq "Lib is unknown to the workspace until it is checked" ~show:(String.concat "; ") []
            (messages (formulate.call (J.Object ["context", handle (opened ["Other"]); "declaration", J.String statement])));
          ignore (context.call (J.Object ["theory", J.String "Lib"]));
          let said label expected json = check_eq label ~show:(String.concat "; ") expected (messages json) in
          let formulated imports =
            formulate.call (J.Object ["context", handle (opened imports); "declaration", J.String statement]) in
          said "a declaration formulated in a context reports it" [reported] (formulated ["Other"]);
          said "importing Lib leaves nothing to report" [] (formulated ["Lib"]);
          said "declarations given to a context open report it" [reported]
            (context.call (J.Object ["imports", names ["Other"]; "declarations", J.String proved]));
          said "declarations given to a context open with Lib import report nothing" []
            (context.call (J.Object ["imports", names ["Lib"]; "declarations", J.String proved]));
          said "declarations extending a context report it" [reported]
            (context.call (J.Object ["context", handle (opened ["Other"]); "declarations", J.String proved]));
          (* Proof steps: a local claim and commands run on a branch. *)
          let branch = formulate.call (J.Object ["context", handle (opened ["Other"]);
                                                 "declaration", J.String "lemma ident: shows p = p"]) in
          let id = J.field "branch" J.as_string branch in
          said "a local claim reports it" [reported]
            (formulate.call (J.Object ["branch", J.String id; "declaration", J.String "have h: beacon_light p \u{21D2} beacon_light p"]));
          (* A call stopped by its limit while it searches says what its statement warned of. *)
          let flawed = formulate.call (J.Object ["context", handle (opened ["Other"]); "declaration", J.String statement]) in
          let stopped = match experiment.call (J.Object ["branch", J.member "branch" flawed; "method", J.String "refl"; "seconds", J.integer 1]) with
            | _ -> "it was not stopped"
            | exception Tool_failure.Failed failure -> failure.error in
          check ("a stopped experiment reports the warning of its statement: " ^ stopped)
            (Graded.Text.contains stopped "before it stopped, checking warned: " && Graded.Text.contains stopped reported)));
  run "commands run on a branch report a name read as a variable where a checked theory declares a constant" (fun () ->
      let root = temporary_directory "graded-research-steps-" in
      let write name text = Out_channel.with_open_text (Filename.concat root (name ^ ".grd")) (fun channel -> output_string channel text) in
      write "Lib" "theory Lib where\ndef beacon_light : prop \u{2192} prop where beacon_light p = p\n";
      write "Other" "theory Other where\n";
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let service = Research_service.create ~jobs:1 ~capacity:2 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let tool name = match List.find_opt (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools with
            | Some tool -> tool | None -> failwith (name ^ " is unavailable") in
          let context = tool "graded_context" and formulate = tool "graded_formulate" and experiment = tool "graded_experiment" in
          ignore (context.call (J.Object ["theory", J.String "Lib"]));
          let opened = context.call (J.Object ["imports", J.Array [J.String "Other"]]) in
          let branch = formulate.call (J.Object ["context", J.member "context" opened;
                                                 "declaration", J.String "lemma ident: shows p \u{21D2} p"]) in
          let step = experiment.call (J.Object ["branch", J.member "branch" branch;
              "commands", J.String "have h: beacon_light p \u{21D2} beacon_light p by iprover"]) in
          let messages = match J.member_opt "warnings" step with
            | Some (J.Array warnings) -> List.map (fun warning -> J.field "message" J.as_string warning) warnings
            | _ -> [] in
          check_eq "a step's local statement reports it" ~show:(String.concat "; ")
            ["\u{201C}beacon_light\u{201D} is bound as a variable here; Lib declares a constant \u{201C}beacon_light\u{201D}: import it to use the constant."]
            messages;
          (* The proof of a statement more general than meant fails, and its
             error says why. *)
          let failed = match experiment.call (J.Object ["branch", J.member "branch" branch;
              "commands", J.String "have h: beacon_light p = p by refl"]) with
            | _ -> "it succeeded"
            | exception Tool_failure.Failed failure -> failure.error in
          check ("a failed step says its statement read a name as a variable: " ^ failed)
            (Graded.Text.contains failed "; checking warned: "
             && Graded.Text.contains failed "\u{201C}beacon_light\u{201D} is bound as a variable here")));
  run "an ending session cannot regain handles from a late operation" (fun () ->
      let table = Research_handles.create ~kind:(fun _ -> "test") () in
      let owner = Research_handles.open_session table in
      Research_handles.set_current (Some owner);
      ignore (Research_handles.add table "earlier");
      let ready = Atomic.make false and proceed = Atomic.make false in
      let worker = Domain.spawn (fun () ->
          Research_handles.set_current (Some owner);
          Atomic.set ready true;
          while not (Atomic.get proceed) do Domain.cpu_relax () done;
          match Research_handles.add table "late" with
          | _ -> false
          | exception Graded.Search_control.Cancelled -> true) in
      while not (Atomic.get ready) do Domain.cpu_relax () done;
      check_eq "ending releases the previously held value" ~show:(String.concat ",") ["earlier"]
        (Research_handles.end_session table owner);
      Atomic.set proceed true;
      check "a late operation is cancelled" (Domain.join worker);
      check_eq "no handle leaks into the closed session" ~show:string_of_int 0 (Research_handles.total table);
      check_eq "the closed session is not recreated" ~show:string_of_int 0 (Research_handles.sessions table);
      Research_handles.set_current None);
  run "checkpoint save and restore share the value limit" (fun () ->
      let root = temporary_directory "graded-checkpoint-limits-" in
      let workspace = Graded_editor.Workspace.create root in
      let allowed = J.Array (List.init 99_999 (fun _ -> J.Null)) in
      let receipt = Research_checkpoint.save workspace allowed in
      let path = J.field "checkpointPath" J.as_string receipt in
      check_eq "the largest admitted recipe restores" ~show:string_of_int 99_999
        (List.length (J.as_array (Research_checkpoint.read path)));
      let directory = Filename.dirname path in
      let before = Array.length (Sys.readdir directory) in
      let refused = match Research_checkpoint.save workspace (J.Array (List.init 100_000 (fun _ -> J.Null))) with
        | _ -> false
        | exception Tool_failure.Failed {code; error; _} ->
            code = Argument_invalid && Graded.Text.contains error "JSON node limit exceeded" in
      check "an unrestorable recipe is rejected before saving" refused;
      check_eq "no additional file was written" ~show:string_of_int before (Array.length (Sys.readdir directory)));
  run "a stale batch token is rechecked when applied, or refreshed from its token" (fun () ->
      let root = temporary_directory "graded-research-refresh-" in
      let write name text =
        let path = Filename.concat root (name ^ ".grd") in
        Out_channel.with_open_bin path (fun channel -> output_string channel text);
        path in
      let left = write "Left" "theory Left where\nlemma left: shows ⊤ by (truth)\n"
      and right = write "Right" "theory Right where\nlemma right: shows ⊤ by (truth)\n"
      and third = write "Third" "theory Third where\nlemma third: shows ⊤ by (truth)\n" in
      ignore (write "Hub" "theory Hub where\nimport Left public\nimport Right public\nimport Third public\n");
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let authority = Graded.Theory_loader.authority foundation in
      let workspace = Graded_editor.Workspace.create root in
      ignore (Graded.Theory_loader.shared_load ~jobs:1 authority ~read:(Graded_editor.Workspace.read workspace)
                (Graded.Theory_name.of_string "Hub"));
      let service = Research_service.create ~jobs:1 ~capacity:1 ~authority ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let tool name = List.find (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools in
          let commit = tool "graded_commit" and apply = tool "graded_apply" in
          let extended path name =
            J.Object ["uri", J.String (Graded_editor.Workspace.uri_of_path path);
                      "text", J.String ("theory " ^ name ^ " where\nlemma " ^ String.lowercase_ascii name
                                        ^ ": shows ⊤ by (truth)\nlemma again: shows ⊤ by (truth)\n")] in
          let token receipt = J.field "token" J.as_string receipt in
          let stale = token (commit.call (J.Object ["edits", J.Array [extended left "Left"]])) in
          let other = token (commit.call (J.Object ["edits", J.Array [extended right "Right"]])) in
          let later = token (commit.call (J.Object ["edits", J.Array [extended third "Third"]])) in
          ignore (apply.call (J.Object ["token", J.String other; "idempotencyKey", J.String "right"]));
          let rechecked = apply.call (J.Object ["token", J.String stale; "idempotencyKey", J.String "left"]) in
          check "the batch made stale by the other application is rechecked and applied"
            (J.field "status" J.as_string rechecked = "applied" && J.member "refreshed" rechecked = J.Bool true
             && J.member "dependantsChecked" rechecked = J.Bool true
             && Graded.Text.contains (In_channel.with_open_bin left In_channel.input_all) "lemma again");
          let stale = later in
          check_eq "a refresh takes no edits" ~show:Tool_failure.Code.to_string Argument_invalid
            (failure (fun () -> commit.call (J.Object ["action", J.String "refresh"; "token", J.String stale;
                                                       "edits", J.Array [extended third "Third"]]))).code;
          let refreshed = commit.call (J.Object ["action", J.String "refresh"; "token", J.String stale]) in
          check "the refresh issues a new batch token" (token refreshed <> stale);
          check "the refresh checks the importers as the batch did"
            (J.member "dependantsChecked" refreshed = J.Bool true);
          check_eq "the refresh retires the stale token, so it holds no source" ~show:Tool_failure.Code.to_string Handle_unknown
            (failure (fun () -> commit.call (J.Object ["action", J.String "status"; "token", J.String stale]))).code;
          let applied = apply.call (J.Object ["token", J.String (token refreshed); "idempotencyKey", J.String "third"]) in
          check "the refreshed batch is applied on its refreshed check"
            (J.member "refreshed" applied = J.Bool false
             && Graded.Text.contains (In_channel.with_open_bin third In_channel.input_all) "lemma again")));
  run "a bridge of another build prepares and applies edits only when it accepts the authority's rules" (fun () ->
      let root = temporary_directory "graded-research-build-mismatch-" in
      let path = Filename.concat root "Built.grd" in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"authority" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let edit text = J.Object ["uri", J.String (Graded_editor.Workspace.uri_of_path path); "text", J.String text] in
      let with_tools ?peer use =
        let session = Research_service.tools ?peer service in
        let tool name = List.find (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools in
        Fun.protect ~finally:session.finish (fun () -> use (tool "graded_commit") (tool "graded_apply")) in
      Fun.protect ~finally:(fun () -> Research_service.close service) (fun () ->
          with_tools ~peer:{build = "agent"; allow_build_mismatch = false} (fun commit apply ->
              check_eq "preparing is refused" ~show:Tool_failure.Code.to_string Commit_build_mismatch
                (failure (fun () -> commit.call (edit "theory Built where\n"))).code;
              check_eq "applying is refused, whatever the token" ~show:Tool_failure.Code.to_string Commit_build_mismatch
                (failure (fun () -> apply.call (J.Object ["token", J.String "t"; "idempotencyKey", J.String "k"]))).code;
              check "nothing was written" (not (Sys.file_exists path)));
          with_tools ~peer:{build = "agent"; allow_build_mismatch = true} (fun commit apply ->
              let prepared = commit.call (edit "theory Built where\n") in
              let applied = apply.call (J.Object ["token", J.member "token" prepared; "idempotencyKey", J.String "accepted"]) in
              List.iter (fun (what, receipt) ->
                  check (what ^ " says the builds differ, naming the bridge's")
                    (J.member "buildMismatch" receipt = J.Bool true && J.member "clientBuild" receipt = J.String "agent"
                     && J.member "build" receipt = J.String "authority"))
                ["the preparation", prepared; "the application", applied];
              check "the accepted edit was written" (Sys.file_exists path));
          List.iter (fun (what, peer) ->
              with_tools ?peer (fun commit _ ->
                  let prepared = commit.call (edit "theory Built where\nlemma t: shows ⊤ by (truth)\n") in
                  check (what ^ ": the receipt says the builds agree")
                    (J.member "buildMismatch" prepared = J.Bool false && J.member_opt "clientBuild" prepared = None)))
            ["a bridge of the same build", Some {Research_wire.build = "authority"; allow_build_mismatch = false};
             "the authority's own session", None]));
  run "preparing refuses documentation whose references name no kind or no declaration" (fun () ->
      let root = temporary_directory "graded-research-documentation-" in
      let path = Filename.concat root "Linked.grd" in
      let original = "theory Linked where\nlemma kept: shows ⊤ by (truth)\n" in
      Out_channel.with_open_bin path (fun channel -> output_string channel original);
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let commit = commit_tool session in
          let documented text =
            commit.call (J.Object ["checkDependants", J.Bool false; "edits", J.Array [J.Object [
                "uri", J.String (Graded_editor.Workspace.uri_of_path path);
                "text", J.String ("theory Linked where\n/// " ^ text ^ "\nlemma kept: shows ⊤ by (truth)\n")]]]) in
          let refused = failure (fun () -> documented "By [`theorem@kept`] and [`fact@missing`].") in
          check_eq "the edit is refused for its documentation" ~show:Tool_failure.Code.to_string Commit_documentation refused.code;
          check_eq "each warning is listed" ~show:string_of_int 2 (List.length refused.errors);
          check "the unknown kind is named" (Graded.Text.contains (String.lowercase_ascii refused.error) "theorem is not a kind of declaration; write theory@");
          check "the missing declaration is named" (Graded.Text.contains refused.error "No fact named missing is in scope here");
          check "the refusal carries each diagnostic once, in its errors" (refused.diagnostic = None);
          let other = Filename.concat root "Twin.grd" in
          let twin_text name = "theory " ^ name ^ " where\n/// By [`fact@missing`].\nlemma kept: shows ⊤ by (truth)\n" in
          let twins = failure (fun () ->
              commit.call (J.Object ["checkDependants", J.Bool false; "edits", J.Array (List.map (fun (file, name) ->
                  J.Object ["uri", J.String (Graded_editor.Workspace.uri_of_path file); "text", J.String (twin_text name)])
                  [path, "Linked"; other, "Twin"])])) in
          check_eq "one warning shared by two theories is one entry" ~show:string_of_int 1 (List.length twins.errors);
          check "the entry counts both theories and names the other"
            (match twins.errors with
             | [entry] -> J.member "count" entry = J.integer 2
                          && J.member "alsoTheories" entry = J.Array [J.String "Twin"]
             | _ -> false);
          let prepared = documented "By [`fact@kept`]." in
          check "documentation whose references resolve is prepared"
            (match J.member "token" prepared with J.String _ -> true | _ -> false);
          check "nothing was written" (In_channel.with_open_bin path In_channel.input_all = original)));
  run "preparing refuses an edit that breaks an importer's documentation" (fun () ->
      let root = temporary_directory "graded-research-importer-documentation-" in
      let write name text = Out_channel.with_open_bin (Filename.concat root name) (fun channel -> output_string channel text) in
      let base = "theory Base where\nlemma kept: shows ⊤ by (truth)\nlemma other: shows ⊤ by (truth)\n" in
      write "Base.grd" base;
      write "User.grd" "theory User where\nimport Base\n/// By [`fact@Base.kept`].\nlemma used: shows ⊤ by (truth)\n";
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let commit = commit_tool session in
          let edited text =
            commit.call (J.Object ["edits", J.Array [J.Object [
                "uri", J.String (Graded_editor.Workspace.uri_of_path (Filename.concat root "Base.grd"));
                "text", J.String text]]]) in
          let refused = failure (fun () -> edited "theory Base where\nlemma other: shows ⊤ by (truth)\n") in
          check_eq "removing the declaration a link names is refused" ~show:Tool_failure.Code.to_string Commit_breaks refused.code;
          check "the importer's documentation is named"
            (Graded.Text.contains refused.error "the edit breaks the documentation of the importing theory User");
          let prepared = edited "theory Base where\nlemma kept: shows ⊤ by (truth)\n" in
          check "an edit that keeps the linked declaration is prepared"
            (match J.member "token" prepared with J.String _ -> true | _ -> false);
          check "nothing was written" (In_channel.with_open_bin (Filename.concat root "Base.grd") In_channel.input_all = base)));
  run "a prepared edit's receipt lists the warnings of its new text" (fun () ->
      let root = temporary_directory "graded-research-warnings-" in
      let path = Filename.concat root "Graded.grd" in
      Out_channel.with_open_bin path (fun channel -> output_string channel "theory Graded where\nlemma kept: shows ⊤ by (truth)\n");
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let prepared = (commit_tool session).call (J.Object ["checkDependants", J.Bool false; "edits", J.Array [J.Object [
              "uri", J.String (Graded_editor.Workspace.uri_of_path path);
              "text", J.String "theory Graded where\nlemma (at grade C) kept: shows ⊤ by (truth)\n"]]]) in
          let receipt = List.hd (J.field "edits" J.as_array prepared) in
          check "the edit is prepared" (match J.member "token" receipt with J.String _ -> true | _ -> false);
          check_eq "the excess grade is listed" ~show:(String.concat ", ") ["statement.excess_grade"]
            (List.map (J.field "code" J.as_string) (J.field "warnings" J.as_array receipt))));
  run "a prepared edit reports its file's notation, parenthesis and unused-premise hints" (fun () ->
      let root = temporary_directory "graded-research-notation-" in
      let path = Filename.concat root "Hinted.grd" in
      let original = "theory Hinted where\nlemma kept: shows ⊤ by (truth)\n" in
      Out_channel.with_open_bin path (fun channel -> output_string channel original);
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let commit = commit_tool session in
          let prepared = commit.call (J.Object ["checkDependants", J.Bool false; "edits", J.Array [J.Object [
              "uri", J.String (Graded_editor.Workspace.uri_of_path path);
              "text", J.String ("theory Hinted where\n/// Disjunction by another name.\n"
                                ^ "def plus : prop → prop → prop where plus p q = (p ∨ q)\n"
                                ^ "notation addition : infixl \"+\" at 8 = plus\n"
                                ^ "/// Written by name.\nlemma raw: shows plus p q ⇒ p + q by (intro; assumption)\n"
                                ^ "/// A premise to spare.\nlemma spare: assumes first: q shows ⊤ by truth\n")]]]) in
          let hints = J.field "edits" (J.elements (J.field "hints" (J.elements Fun.id))) prepared |> List.concat in
          let coded code = List.filter (fun hint -> Graded.Text.contains (J.encode hint) code) hints in
          check_eq "three hints are reported" ~show:string_of_int 3 (List.length hints);
          check "the unused premise, which is information rather than a warning, is a hint too"
            (List.length (coded "statement.unused_premise") = 1);
          check "the notation hint names the display"
            (List.for_all (fun hint -> Graded.Text.contains (J.encode hint) "p + q") (coded "notation.available")
             && List.length (coded "notation.available") = 1);
          let fixed hint = match J.member_opt "fixes" hint with
            | Some (J.Array [fix]) ->
                List.concat_map (fun file -> List.map (J.field "newText" J.as_string) (J.field "edits" J.as_array file))
                  (J.field "files" J.as_array fix)
            | Some _ | None -> [] in
          check "the notation hint carries its exact replacement as a fix"
            (List.map fixed (coded "notation.available") = [["p + q"]]);
          check "the parenthesis hint carries their removal as a fix"
            (List.map fixed (coded "syntax.redundant_parentheses") = [[""; ""]]);
          let encoded_fix hint = J.encode (J.member "fixes" hint) in
          check "a fix names its file once, however many edits it makes there"
            (List.for_all (fun hint -> List.length (Graded.Text.occurrences (encoded_fix hint) "file://") = 1) (coded "syntax.redundant_parentheses"));
          check "the parenthesis hint names what they enclose"
            (List.for_all (fun hint -> Graded.Text.contains (J.encode hint) "p ∨ q") (coded "syntax.redundant_parentheses")
             && List.length (coded "syntax.redundant_parentheses") = 1);
          check "the edit is still prepared" (match J.member "token" prepared with J.String _ -> true | _ -> false)));
  run "a receipt lists a bounded number of a file's hints and counts every one by code" (fun () ->
      let root = temporary_directory "graded-research-many-hints-" in
      let path = Filename.concat root "Hinted.grd" in
      Out_channel.with_open_bin path (fun channel -> output_string channel "theory Hinted where\n");
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let commit = commit_tool session in
          let parenthesised index = Printf.sprintf "def either_%d : prop → prop → prop where either_%d p q = (p ∨ q)\n" index index in
          let text = "theory Hinted where\n" ^ String.concat "" (List.init 25 parenthesised)
                     ^ "lemma spare: assumes first: q shows ⊤ by truth\n" in
          let prepared = commit.call (J.Object ["checkDependants", J.Bool false; "edits", J.Array [J.Object [
              "uri", J.String (Graded_editor.Workspace.uri_of_path path); "text", J.String text]]]) in
          let bounded what receipt =
            check_eq (what ^ " lists the first 20 hints") ~show:string_of_int 20 (List.length (J.field "hints" J.as_array receipt));
            check_eq (what ^ " counts every hint by code") ~show:(fun counts -> String.concat ", " (List.map (fun (code, count) -> Printf.sprintf "%s %d" code count) counts))
              ["statement.unused_premise", 1; "syntax.redundant_parentheses", 25]
              (List.map (fun (code, count) -> code, J.as_integer count) (J.as_object (J.member "hintCounts" receipt)));
            check (what ^ " says it left hints out") (J.member "hintsTruncated" receipt = J.Bool true) in
          bounded "the prepare receipt" (List.hd (J.field "edits" J.as_array prepared));
          let token = J.member "token" prepared in
          let status = commit.call (J.Object ["action", J.String "status"; "token", token]) in
          bounded "the token's status" (match J.member_opt "edits" status with
            | Some (J.Array (receipt :: _)) -> receipt
            | Some _ | None -> status);
          (* One kind's hints, and every fix of that kind, come in one reply. *)
          let file = J.member "token" (List.hd (J.field "edits" J.as_array prepared)) in
          let every = commit.call (J.Object ["action", J.String "hints"; "token", file;
                                             "hintCode", J.String "syntax.redundant_parentheses"; "hintLimit", J.integer 100]) in
          check_eq "a code and a limit list all 25 hints of that code in one page" ~show:string_of_int 25
            (List.length (J.field "hints" J.as_array every));
          check "no further page is offered" (J.member "nextHintOffset" every = J.Null && J.member "hintsTruncated" every = J.Bool false);
          let applied = match J.field "fixEdits" J.as_array every with
            | [file] -> J.field "edits" J.as_array file
            | _ -> failwith "expected the edits of one file" in
          check_eq "every hint's two edits are in the merged set, though a default page lists 20" ~show:string_of_int 50
            (List.length applied);
          check "the merged edits are ordered by position and none overlap"
            (let starts = List.map (fun edit ->
                 J.field "line" J.as_integer (J.member "start" (J.member "range" edit)),
                 J.field "character" J.as_integer (J.member "start" (J.member "range" edit))) applied in
             starts = List.sort_uniq compare starts);
          check "nothing was left out" (J.member "fixesSkipped" every = J.integer 0);
          let partial = commit.call (J.Object ["action", J.String "hints"; "token", file;
                                               "hintCode", J.String "syntax.redundant_parentheses"]) in
          check "a default page of one code still carries the fixes of all of them"
            (List.length (J.field "hints" J.as_array partial) = 20
             && J.member "nextHintOffset" partial = J.integer 20
             && J.member "fixEdits" partial = J.member "fixEdits" every);
          let files = List.init 9 (fun index ->
              let name = "Hinted" ^ string_of_int index in
              let uri = Graded_editor.Workspace.uri_of_path (Filename.concat root (name ^ ".grd")) in
              let text = "theory " ^ name ^ " where\n" ^ String.concat "" (List.init 25 parenthesised) in
              J.Object ["uri", J.String uri; "text", J.String text]) in
          let batch = commit.call (J.Object ["checkDependants", J.Bool false; "edits", J.Array files]) in
          let receipts = J.field "edits" J.as_array batch in
          let listed receipt = List.length (J.field "hints" J.as_array receipt) in
          check "batch receipts share the detailed hint allowance"
            (List.length receipts = 9 && List.for_all (fun receipt -> listed receipt = 17) receipts);
          let member = J.member "token" (List.hd receipts) in
          let page offset = commit.call (J.Object ["action", J.String "hints"; "token", member;
                                                   "hintOffset", J.integer offset]) in
          let first = page 0 and second = page 20 in
          check "a member token exposes successive pages without repeating hints"
            (listed first = 20 && listed second = 5
             && J.member "nextHintOffset" first = J.integer 20
             && J.member "nextHintOffset" second = J.Null
             && List.for_all (fun hint -> not (List.mem hint (J.field "hints" J.as_array first)))
                  (J.field "hints" J.as_array second))));
  run "a receipt lists the hints of the lines an edit changed and counts the rest by code" (fun () ->
      let root = temporary_directory "graded-research-changed-hints-" in
      let path = Filename.concat root "Hinted.grd" in
      let parenthesised index = Printf.sprintf "def either_%d : prop → prop → prop where either_%d p q = (p ∨ q)\n" index index in
      Out_channel.with_open_bin path (fun channel ->
          output_string channel ("theory Hinted where\n" ^ String.concat "" (List.init 25 parenthesised)));
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let commit = commit_tool session in
          let apply = List.find (fun (tool : Mcp_server.tool) -> tool.name = "graded_apply") session.tools in
          let uri = Graded_editor.Workspace.uri_of_path path in
          let prepare scope = commit.call (J.Object (["checkDependants", J.Bool false; "uri", J.String uri;
                                                      "replacements", J.Array [J.Object [
                                                          "old", J.String "either_3 p q = (p ∨ q)";
                                                          "new", J.String "either_3 p q = (q ∨ p)"]]] @ scope)) in
          let counts field receipt =
            List.map (fun (code, count) -> code, J.as_integer count) (J.as_object (J.member field receipt)) in
          let show counts = String.concat ", " (List.map (fun (code, count) -> Printf.sprintf "%s %d" code count) counts) in
          let line hint = J.field "line" J.as_integer (J.member "start" (J.member "range" (J.member "location" hint))) in
          let changed what receipt =
            (match J.field "hints" J.as_array receipt with
             | [hint] ->
                 check (what ^ " lists the changed line's hint, with its fix")
                   (J.field "code" J.as_string hint = "syntax.redundant_parentheses" && line hint = 4
                    && Option.is_some (J.member_opt "fixes" hint))
             | hints -> check_eq (what ^ " lists one hint") ~show:string_of_int 1 (List.length hints));
            check_eq (what ^ " counts the earlier hints by code") ~show
              ["syntax.redundant_parentheses", 24] (counts "preexistingHintCounts" receipt);
            check_eq (what ^ " still counts every hint") ~show
              ["syntax.redundant_parentheses", 25] (counts "hintCounts" receipt);
            check (what ^ " says it left hints out") (J.member "hintsTruncated" receipt = J.Bool true) in
          let prepared = prepare [] in
          changed "by default, the prepare receipt" prepared;
          let token = J.member "token" prepared in
          let every = commit.call (J.Object ["action", J.String "status"; "token", token; "hints", J.String "all"]) in
          check_eq "every hint, as far as the listing's bound, is listed when all are asked for" ~show:string_of_int 20
            (List.length (J.field "hints" J.as_array every));
          changed "the default status" (commit.call (J.Object ["action", J.String "status"; "token", token]));
          let all = prepare ["hints", J.String "all"] in
          check "a prepare asked for all hints lists them up to the bound"
            (List.length (J.field "hints" J.as_array all) = 20 && counts "preexistingHintCounts" all = ["syntax.redundant_parentheses", 24]);
          let page = commit.call (J.Object ["action", J.String "hints"; "token", J.member "token" all;
                                            "hintCode", J.String "syntax.redundant_parentheses"; "hintLimit", J.integer 100]) in
          check "the hints action still pages every hint, with the merged fixes"
            (List.length (J.field "hints" J.as_array page) = 25 && J.member "fixesSkipped" page = J.integer 0);
          changed "the application receipt" (apply.call (J.Object ["token", token; "idempotencyKey", J.String "changed-hints"]));
          check "the edit was applied" (Graded.Text.contains (In_channel.with_open_bin path In_channel.input_all) "(q ∨ p)")));
  run "a hint ending in a multi-byte character is placed on its lines, and an unplaceable range is a precise defect" (fun () ->
      let open Graded in
      let original = "line α\nfirst ℤ\nsecond ℤ\n" and edited = "line α\nfirst edited ℤ\nsecond ℤ\n" in
      let proposed = Source.make ~uri:"file:///fixture/Hinted.grd" ~version:1 edited in
      let at text = match Text.find edited text with Some start -> start | None -> failwith ("no " ^ text) in
      let hint start stop = Diagnostic.warning ~code:Diagnostic.Notation_available ~phase:Diagnostic.Parsing
          (Source.range proposed start stop) "advice" in
      let unchanged = hint (at "second ℤ") (at "second ℤ" + String.length "second ℤ")
      and rewritten = hint (at "edited ℤ") (at "edited ℤ" + String.length "edited ℤ")
      and line_end = hint 0 (at "first") in
      check "hints ending in ℤ are scoped by their lines, and one ending at a line's first column by the line before"
        (List.equal ( == ) [unchanged; line_end]
           (Research_edit_checks.preexisting_hints ~original proposed [unchanged; rewritten; line_end]));
      let inside = at "ℤ" + 1 in
      let failure = failure (fun () ->
          Research_edit_checks.receipt_stage ~stage:"hints" proposed (fun () -> Source.range proposed 0 inside)) in
      check "a receipt stage's unplaceable range names the stage and the file"
        (failure.code = Tool_failure.Code.Internal_exception
         && Text.contains failure.error "the hints of the edit to"
         && Text.contains failure.error "Hinted.grd"
         && Text.contains failure.error "character boundary"));
  run "a prepared edit reports slow checking as a summary and as hints, and never refuses for it" (fun () ->
      let root = temporary_directory "graded-research-slow-" in
      let first = Filename.concat root "SlowOne.grd" and second = Filename.concat root "SlowTwo.grd" in
      let text name = "theory " ^ name ^ " where\n/// A fact.\nlemma same: shows x = x by (intro; refl)\n" in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let session = Research_service.tools service in
      let edit path name = J.Object ["uri", J.String (Graded_editor.Workspace.uri_of_path path); "text", J.String (text name)] in
      Fun.protect ~finally:(fun () ->
          List.iter (fun name -> Unix.putenv name "")
            ["GRADED_SLOW_PROOF_WARN_SECONDS"; "GRADED_SLOW_PROOF_STRONG_SECONDS"; "GRADED_SLOW_THEORY_SECONDS"];
          session.finish (); Research_service.close service) (fun () ->
          let commit = commit_tool session in
          let prepare edits = commit.call (J.Object ["checkDependants", J.Bool false; "edits", J.Array edits]) in
          let quick = prepare [edit first "SlowOne"] in
          check "a fast check reports no slow entry and no performance hint"
            (J.field "slow" J.as_array quick = []
             && not (Graded.Text.contains (J.encode (J.member "hintCounts" (List.hd (J.field "edits" J.as_array quick)))) "performance"));
          Unix.putenv "GRADED_SLOW_PROOF_WARN_SECONDS" "0.000000001";
          Unix.putenv "GRADED_SLOW_PROOF_STRONG_SECONDS" "0.000000002";
          Unix.putenv "GRADED_SLOW_THEORY_SECONDS" "0.000000001";
          let slow = prepare [edit first "SlowOne"] in
          let receipt = List.hd (J.field "edits" J.as_array slow) in
          check "a slow check is still prepared, with a token and no diagnostic"
            ((match J.member "token" slow with J.String _ -> true | _ -> false) && J.member "diagnostic" receipt = J.Null);
          let entry = match J.field "slow" J.as_array receipt with entry :: _ -> entry | [] -> failwith "no slow entry" in
          check "the entry names the declaration, its seconds, severity and advice"
            (J.field "theory" J.as_string entry = "SlowOne" && J.field "kind" J.as_string entry = "declaration"
             && J.field "line" J.as_integer entry = 3 && Graded.Text.contains (J.field "declaration" J.as_string entry) "lemma same"
             && (match J.member "seconds" entry with J.Number _ -> true | _ -> false)
             && J.field "severity" J.as_string entry = "verySlow"
             && List.mem (J.field "advice" J.as_string entry) ["closing_call"; "spread"; "outside_methods"]);
          check "the theory is slow too, with its sections"
            (List.exists (fun entry -> J.field "kind" J.as_string entry = "theory" && J.field "advice" J.as_string entry = "split_theory")
               (J.field "slow" J.as_array receipt));
          check "a single edit's top level carries the same summary"
            (J.field "slow" J.as_array slow = J.field "slow" J.as_array receipt);
          let coded code = List.filter (fun hint -> J.field "code" J.as_string hint = code) (J.field "hints" J.as_array receipt) in
          check "the hints begin with the performance hints" (match J.field "hints" J.as_array receipt with
              | first :: _ -> J.field "code" J.as_string first = "performance.slow_theory"
              | [] -> false);
          check "there is a hint for the declaration, at its line, carrying advice"
            (match coded "performance.slow_proof" with
             | [hint] -> Graded.Text.contains (J.encode hint) "Checking this declaration took"
             | _ -> false);
          check "the counts name both codes"
            (J.member "performance.slow_proof" (J.member "hintCounts" receipt) = J.integer 1
             && J.member "performance.slow_theory" (J.member "hintCounts" receipt) = J.integer 1);
          let status = commit.call (J.Object ["action", J.String "status"; "token", J.member "token" slow]) in
          check "the token's status carries the summary as well" (J.field "slow" J.as_array status = J.field "slow" J.as_array slow);
          let batch = prepare [edit first "SlowOne"; edit second "SlowTwo"] in
          check "a batch carries every file's entries at its top level"
            (List.length (J.field "slow" J.as_array batch)
             = List.fold_left (fun count receipt -> count + List.length (J.field "slow" J.as_array receipt)) 0
                 (J.field "edits" J.as_array batch)
             && List.exists (fun entry -> J.field "theory" J.as_string entry = "SlowTwo") (J.field "slow" J.as_array batch))));
  run "failure codes keep their wire text, and an unknown text is a diagnostic's code" (fun () ->
      let module Code = Tool_failure.Code in
      List.iter (fun (code, text) ->
          check_eq ("the wire text of " ^ text) ~show:Fun.id text (Code.to_string code);
          check (text ^ " reads back") (Code.of_string text = code))
        [Code.Argument_invalid, "argument.invalid"; Code.Handle_unknown, "handle.unknown";
         Code.Commit_indeterminate, "commit.indeterminate"; Code.Capacity, "capacity";
         Code.Capacity_saturated, "capacity.saturated"; Code.Resource_memory_exhausted, "resource.memory_exhausted"];
      check "a diagnostic's code passes through unchanged" (Code.to_string (Code.of_string "parse.input") = "parse.input");
      check "a failure is reported under its wire code"
        (J.member "code" (Tool_failure.to_json (Tool_failure.make Code.Job_limit "x")) = J.String "job.limit"));
  run "a tool's description stays short and graded_manage names its actions" (fun () ->
      let root = temporary_directory "graded-descriptions-" in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          List.iter (fun (tool : Mcp_server.tool) ->
              check (tool.name ^ " describes itself in under 1500 bytes; the rest belongs in docs/mcp.md")
                (String.length tool.description < 1500)) session.tools;
          let manage = List.find (fun (tool : Mcp_server.tool) -> tool.name = "graded_manage") session.tools in
          List.iter (fun action -> check ("graded_manage lists " ^ action) (Graded.Text.contains manage.description action))
            ["collect"; "checkpoint"; "restore"; "pruneCheckpoints"; "release"; "submit"; "poll"; "cancel"; "profile"]));
  run "a result beyond its allowance is cut short, and an unreportable apply says its files were applied" (fun () ->
      let root = temporary_directory "graded-apply-receipt-" in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let wide = J.Array (List.init 5000 (fun index -> J.String (Printf.sprintf "%05d %s" index (String.make 500 'h')))) in
      let deep = List.fold_left (fun inner _ -> J.Array [inner]) J.Null (List.init 200 Fun.id) in
      let wrap name call params = if name = "graded_context" then J.Object ["hints", wide] else if name = "graded_apply" then J.Object ["receipt", deep] else call params in
      let session = Research_service.tools ~wrap service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let tool name = List.find (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools in
          let managed params = (tool "graded_manage").call (J.Object params) in
          let submitted = managed ["action", J.String "submit"; "tool", J.String "graded_context"; "arguments", J.Object []] in
          let job = J.member "job" submitted in
          let result = managed ["action", J.String "poll"; "handle", job; "waitSeconds", J.integer 5] in
          check "a job result beyond its 1 MiB allowance completes with its array cut and noted"
            (J.member "status" result = J.String "completed"
             && J.member_opt "truncated" (J.member "result" result) <> None);
          let unreported = failure (fun () ->
              (tool "graded_apply").call (J.Object ["token", J.String "edit-1"; "idempotencyKey", J.String "key"])) in
          check "an apply whose receipt cannot be sent says its files were applied and how to read it"
            (unreported.code = Response_unencodable && Graded.Text.contains unreported.error "files WERE applied"
             && Graded.Text.contains unreported.error "same idempotency key")));
  run "unsendable results discard newly created handles inside the attempt" (fun () ->
      let root = temporary_directory "graded-result-quota-" in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let wrap name call params =
        let result = call params in
        if name = "graded_context" then
          (* Nesting no cutting of strings or arrays can bring within the limit. *)
          J.Object (("oversized", List.fold_left (fun inner _ -> J.Array [inner]) J.Null (List.init 200 Fun.id)) :: J.as_object result)
        else result in
      let session = Research_service.tools ~wrap service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let tool name = List.find (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools in
          let status () = (tool "graded_status").call (J.Object []) in
          let refused = failure (fun () -> (tool "graded_context").call (J.Object [])) in
          check_eq "the oversized result fails before attempt completion" ~show:Tool_failure.Code.to_string Response_unencodable refused.code;
          check "its invisible context was discarded" (J.member "workspaceObjects" (status ()) = J.integer 0);
          let managed params = (tool "graded_manage").call (J.Object params) in
          let submitted = managed ["action", J.String "submit"; "tool", J.String "graded_context"; "arguments", J.Object []] in
          let job = J.member "job" submitted in
          let result = managed ["action", J.String "poll"; "handle", job; "waitSeconds", J.integer 5] in
          check "an oversized job result is also a failure" (J.member "status" result = J.String "failed");
          check "only the job handle remains" (J.member "workspaceObjects" (status ()) = J.integer 1);
          ignore (managed ["action", J.String "release"; "handles", J.Array [job]])));

  run "checkpoint pruning removes only explicitly aged generated files" (fun () ->
      let root = temporary_directory "graded-checkpoint-prune-" in
      let workspace = Graded_editor.Workspace.create root in
      let receipt = Research_checkpoint.save workspace (J.Object []) in
      let path = J.field "checkpointPath" J.as_string receipt in
      let old = Unix.gettimeofday () -. 40. *. 86400. in
      Unix.utimes path old old;
      let kept = Filename.concat (Filename.dirname path) "kept.json" in
      Out_channel.with_open_bin kept (fun output -> output_string output "{}");
      Unix.utimes kept old old;
      check_eq "the explicit retention removes the generated checkpoint" ~show:string_of_int 1
        (Research_checkpoint.collect workspace ~older_than_days:30);
      check "other user files are preserved" (Sys.file_exists kept));

  run "fact renderings never own expired theory graphs and clear preserves active searches" (fun () ->
      let module P = Graded_editor.Proof_tools in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let cache = P.renderings () and sources = Weak.create 2 and owners = Weak.create 2 in
      let make index =
        let name = "Render" ^ string_of_int index in
        let read requested = if Graded.Theory_name.to_string requested <> name then Error "missing" else
          let source = Graded.Source.make ~uri:("file:///" ^ name ^ ".grd") ~version:1
              ("theory " ^ name ^ " where\n/// " ^ String.make 65536 'r'
               ^ "\ndef marker : prop where marker = ⊤\nlemma witnessed: shows marker = ⊤ by (exact marker.def)") in
          Weak.set sources index (Some source); Ok source in
        let _, entry = Graded.Theory_loader.load ~jobs:1 (Graded.Theory_loader.create foundation)
            ~read (Graded.Theory_name.of_string name) |> success in
        Weak.set owners index (Some entry.theory);
        entry.theory in
      let search theory = P.search_context cache Graded_editor.Queries.Plain ~theory ~abbreviations:[]
          ~fixed:[] ~goal:None ~local:[] {P.default_query with text = "witnessed"; names_only = true} in
      let exercise () =
        (* The active theory's slot comes first, so that no later slot prunes
           the expired one before clear counts it, whenever a collection
           happens to free the expired theory. *)
        let active = make 1 in
        let expected = search active in
        let expire () = ignore (search (make 0)) in
        expire ();
        Graded.Domain_cache.clear (); Gc.full_major (); Gc.full_major ();
        check "an idle cache keeps neither expired theory nor its source-origin facts"
          (not (Weak.check owners 0) && not (Weak.check sources 0));
        check "an independently live lexical theory keeps its own facts usable"
          (Weak.check owners 1 && Weak.check sources 1 && search active = expected);
        check_eq "clear counts both live and expired bookkeeping slots" ~show:string_of_int 2 (P.clear cache);
        check_eq "clear is idempotent" ~show:string_of_int 0 (P.clear cache);
        check "clearing renderings preserves the exact active search reply" (search active = expected);
        let workers = List.init 14 (fun index -> Domain.spawn (fun () ->
            for _ = 1 to 6 do
              if index mod 3 = 0 then ignore (P.clear cache);
              if search active <> expected then failwith "cache clearing changed a concurrent search"
            done)) in
        List.iter Domain.join workers;
        ignore (Sys.opaque_identity active) in
      exercise ();
      Graded.Domain_cache.clear (); Gc.full_major (); Gc.full_major ();
      check "the final active theory also expires without another search"
        (not (Weak.check owners 1) && not (Weak.check sources 1)));

  run "explicit collection drops server cache roots without a hard memory limit" (fun () ->
      let root = temporary_directory "graded-explicit-cache-collect-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let authority = Graded.Theory_loader.authority foundation and weak = Weak.create 4 in
      let id = Graded.Theory_name.of_string in
      let read name =
        let name = Graded.Theory_name.to_string name in
        let index, text = match name with
          | "Warm" -> 0, ("theory Warm where\n/// " ^ String.make 65536 'a' ^ "\nalias item = prop\n"
              ^ String.concat "" (List.init 16 (fun index -> Printf.sprintf
                  "lemma identity%d: shows (λx:prop. x) = (λx:prop. x) by refl\n" index)))
          | "Proposal" -> 1, "theory Proposal where import Warm def own : prop where own = ⊤"
          | "Failed" -> 2, "theory Failed where import Warm lemma good: shows ⊤ by truth lemma bad: shows ⊥ by truth"
          | "Pinned" -> 3, "theory Pinned where def own : prop where own = ⊤"
          | _ -> -1, "" in
        if index < 0 then Error "missing" else
        let source = Graded.Source.make ~uri:("file:///" ^ name ^ ".grd") ~version:1 text in
        if not (Weak.check weak index) then Weak.set weak index (Some source);
        Ok source in
      Graded.Runtime_memory.configure ~mebibytes:0;
      let service = Research_service.create ~jobs:1 ~capacity:1 ~authority ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service;
          Graded.Runtime_memory.configure ~mebibytes:8192) (fun () ->
          let populate () =
            ignore (Graded.Theory_loader.shared_load ~jobs:1 authority ~read (id "Warm") |> success);
            ignore (Graded.Theory_loader.shared_check ~jobs:1 ~proposals:[id "Proposal"] authority ~read [id "Proposal"] |> success);
            check "the failed-prefix fixture is actually rejected"
              (Result.is_error (Graded.Theory_loader.shared_load ~jobs:1 authority ~read (id "Failed")));
            let _, pinned = Graded.Theory_loader.shared_load ~jobs:1 authority ~read (id "Pinned") |> success in
            Graded.Theory.with_scope pinned.theory Graded.Namespace.empty in
          let pinned = populate () in
          let {Graded.Theory_loader.hot; proposals; failures; _} = Graded.Theory_loader.cache_usage authority in
          check "all disposable cache classes contain roots" (hot > 0 && proposals = 1 && failures = 1);
          let manage = List.find (fun (tool : Mcp_server.tool) -> tool.name = "graded_manage") session.tools in
          let collect () = manage.call (J.Object ["action", J.String "collect"]) in
          let find name = List.find (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools in
          let context = (find "graded_context").call
              (J.Object ["declarations", J.String "def search_marker : prop where search_marker = ⊤"]) in
          let inspect () = (find "graded_inspect").call
              (J.Object ["view", J.String "facts"; "handle", J.member "context" context;
                         "query", J.String "search_marker"]) in
          let facts = J.member "items" (inspect ()) in
          let receipt = collect () in
          let trim = J.member "cacheTrim" receipt in
          check "collect succeeds without enabling an artificial process limit"
            ((Graded.Runtime_memory.usage ()).limit_bytes = None && J.member "status" trim = J.String "trimmed"
             && J.member "compacted" receipt = J.Bool true && J.member "compaction" receipt = J.String "compacted");
          check "the response reports exact removed server roots and fact-rendering slots"
            (J.member "renderings" trim = J.integer 1 && J.member "hot" trim = J.integer hot && J.member "proposals" trim = J.integer proposals
             && J.member "failures" trim = J.integer failures);
          check "the authority no longer owns its disposable entries"
            (let usage = Graded.Theory_loader.cache_usage authority in
             usage.hot = 0 && usage.proposals = 0 && usage.failures = 0);
          (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
          check "unowned sources collect after the explicit command"
            (not (Weak.check weak 0) && not (Weak.check weak 1) && not (Weak.check weak 2));
          check "the active context retains its own source" (Weak.check weak 3);
          let _, current = Graded.Theory_loader.shared_load ~jobs:1 authority ~read (id "Pinned") |> success in
          let theorem = List.hd (Graded.Theory.fact current.theory (Graded.Ident.of_string "Pinned.own.def")).theorems in
          check "collect preserves the live context's nominal declarations"
            (Graded.Kernel.Signature.admits (Graded.Theory.signature pinned) theorem);
          check "explicit collection preserves live MCP fact-search results" (J.member "items" (inspect ()) = facts);
          let held = Array.make (1024 * 1024) 0 in
          Gc.full_major ();
          Graded.Runtime_memory.configure ~mebibytes:1;
          let stopped = failure inspect in
          Graded.Runtime_memory.configure ~mebibytes:0;
          check "pressure still refuses new bounded work" (stopped.code = Resource_memory_pressure);
          check "pressure maintenance also cleared disposable fact renderings"
            (J.member "renderings" (J.member "cacheTrim" (collect ())) = J.integer 0);
          ignore (Sys.opaque_identity held);
          let busy = ref None in
          Graded.Theory_loader.on_publish authority (fun () ->
              let compactions = (Gc.quick_stat ()).compactions in
              let receipt = collect () in
              check "busy collection does not compact under authority publication"
                (J.member "compacted" receipt = J.Bool false && (Gc.quick_stat ()).compactions = compactions);
              check "and, retaining no passed peak, asks for no drain"
                (J.member "compaction" receipt = J.String "busy" && not (Graded.Runtime_memory.drain_requested ()));
              busy := Some receipt);
          ignore (Graded.Theory_loader.shared_load ~jobs:1 authority ~read (id "Warm") |> success);
          let busy = J.member "cacheTrim" (Option.get !busy) in
          check "a busy authority reports no roots trimmed and never recurses into publication"
            (J.member "status" busy = J.String "busy" && J.member "hot" busy = J.integer 0
             && J.member "proposals" busy = J.integer 0 && J.member "failures" busy = J.integer 0)));

  run "idle service admission confirms live data instead of latching temporary allocation" (fun () ->
      let module R = Graded.Runtime_memory in
      let mib = 1024 * 1024 and settings = Gc.get () in
      let previous = (R.usage ()).limit_bytes in
      let root = temporary_directory "graded-admission-confirmation-" in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let session = Research_service.tools service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service;
          Gc.set settings; R.configure ~mebibytes:(Option.fold ~none:0 ~some:(fun bytes -> bytes / mib) previous)) (fun () ->
          Gc.set {settings with space_overhead = 1000000; max_overhead = 1000000};
          Gc.full_major ();
          let baseline = (R.usage ()).live_bytes in
          let budget = max 16 (2 * (baseline / mib + 1)) in
          R.configure ~mebibytes:budget;
          ignore (R.usage ());
          let discard () = for index = 0 to 16 * budget do
              ignore (Sys.opaque_identity (Array.make 16384 index))
            done in
          (* Establish a recent low-live confirmation, then cross admission's
             estimate again while its collection throttle is still active. *)
          discard ();
          R.reclaim ();
          let confirmed = R.usage () in
          check "the fresh confirmation has ample genuinely live capacity"
            (confirmed.live_bytes < budget * mib * 3 / 4);
          discard ();
          let temporary = R.usage () in
          check "the temporary allocation estimate crosses admission pressure"
            (temporary.estimated_live_bytes >= budget * mib * 3 / 4);
          let call name = (List.find (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools).call in
          let status = call "graded_status" (J.Object []) in
          check "the saturated fixture has no active or queued operations"
            (J.member "activeOperations" (J.member "load" status) = J.integer 0
             && J.member "queuedOperations" (J.member "load" status) = J.integer 0);
          check "idle availability follows confirmed live ownership"
            (J.member "available" status = J.Bool true
             && J.member "pressure" (J.member "load" status) = J.String "low");
          let admitted = match call "graded_context" (J.Object []) with
            | result -> J.member_opt "context" result <> None
            | exception Tool_failure.Failed failure ->
                Printf.printf "idle admission refused: %s\n%!" (Tool_failure.Code.to_string failure.code);
                false in
          check "reclaimable temporary allocation does not reject a real context" admitted;
          check "a fresh low-live confirmation is reused within its GC throttle"
            ((R.usage ()).major_collections = temporary.major_collections)));

  run "memory pressure is reported and cooperatively stops allocation work" (fun () ->
      let allocation = Array.make (2 * 1024 * 1024) 0 in
      Graded.Runtime_memory.configure ~mebibytes:1;
      Fun.protect ~finally:(fun () -> Graded.Runtime_memory.configure ~mebibytes:8192) (fun () ->
          let control = Graded.Search_control.start Graded.Search_control.default in
          let stopped = match Graded.Search_control.poll control with
            | () -> false | exception Graded.Search_control.Resource_limit _ -> true in
          check "the shared memory guard stops a cooperative operation" stopped;
          check "the memory telemetry exposes its configured allowance"
            ((Graded.Runtime_memory.usage ()).limit_bytes = Some (1024 * 1024));
          ignore (Sys.opaque_identity allocation)));

  run "failed session retirement cancels a real job without joining under its handle lock" (fun () ->
      let module H = Research_handles in
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let fault = ref false in
      let table = H.create ~kind:(fun _ -> "job") ~on_retire:Research_scheduler.cancel_job
          ~before_end_commit:(fun () -> if !fault then raise Out_of_memory) () in
      let owner = H.open_session table and entered = Atomic.make false in
      let job = Research_scheduler.start_job scheduler (fun job ->
          Atomic.set entered true;
          while not (Research_scheduler.job_cancelled job) do Domain.cpu_relax () done;
          Ok J.Null) in
      H.with_current (Some owner) (fun () -> ignore (H.add table job));
      while not (Atomic.get entered) do Domain.cpu_relax () done;
      fault := true;
      let caught = try ignore (H.end_session table owner); false with Out_of_memory -> true in
      check "the job owner still retires when bookkeeping refuses" (caught && H.sessions table = 0 && H.total table = 0);
      check "the real job observes nonblocking cancellation" (Research_scheduler.job_cancelled job);
      Research_scheduler.await_job job ~seconds:patience ~cancelled:(fun () -> false);
      check "the cancelled job reaches its terminal state" (not (Research_scheduler.job_running job));
      Research_scheduler.join_job job;
      let fresh = Research_scheduler.start_job scheduler (fun _ -> Ok J.Null) in
      Research_scheduler.await_job fresh ~seconds:patience ~cancelled:(fun () -> false);
      Research_scheduler.join_job fresh;
      check "the scheduler accepts work after the retired job exits" (not (Research_scheduler.job_running fresh)));

  run "failed attempt retirement cancels a real job before bookkeeping" (fun () ->
      let module H = Research_handles in
      let scheduler = Research_scheduler.create ~grace:1. ~capacity:1 () in
      let table = H.create ~kind:(fun _ -> "job") ~on_retire:Research_scheduler.cancel_job
          ~before_discard_commit:(fun () -> raise Out_of_memory) () in
      let owner = H.open_session table and entered = Atomic.make false in
      let job = Research_scheduler.start_job scheduler (fun job ->
          Atomic.set entered true;
          while not (Research_scheduler.job_cancelled job) do Domain.cpu_relax () done;
          Ok J.Null) in
      let attempt = Research_scheduler.run scheduler ~owner ~tool:"job-handle"
          ~steps:100 ~seconds:5 ~cancelled:(fun () -> false) ~discard:(H.discard table)
          ~complete:ignore (fun _ -> H.with_current (Some owner) (fun () ->
              ignore (H.add table job); Option.get (Research_attempt.current ()))) in
      while not (Atomic.get entered) do Domain.cpu_relax () done;
      let caught = match H.discard table attempt with
        | () -> false | exception Out_of_memory -> true in
      check "attempt cancellation precedes failed metadata allocation"
        (caught && H.total table = 0 && H.pending_attempts table = 0
         && Research_scheduler.job_cancelled job);
      Research_scheduler.await_job job ~seconds:patience ~cancelled:(fun () -> false);
      Research_scheduler.join_job job;
      H.discard table attempt;
      ignore (H.end_session table owner);
      let fresh = Research_scheduler.start_job scheduler (fun _ -> Ok J.Null) in
      Research_scheduler.await_job fresh ~seconds:patience ~cancelled:(fun () -> false);
      Research_scheduler.join_job fresh;
      check "the scheduler remains usable after failed attempt retirement"
        (not (Research_scheduler.job_running fresh)));

  run "bounded attempts inherit job scope without contaminating subsequent calls" (fun () ->
      let root = temporary_directory "graded-job-scope-" in
      let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root)
          (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let wrap name call params =
        let result = call params in
        if name = "graded_context" then
          J.Object (("isJob", J.Bool (Option.is_some (Domain.DLS.get Research_environment.running_job))) :: J.as_object result)
        else result in
      let session = Research_service.tools ~wrap service in
      Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
          let call name params =
            (List.find (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools).call params in
          let direct () = call "graded_context" (J.Object []) in
          check "ordinary attempts begin outside job scope" (J.member "isJob" (direct ()) = J.Bool false);
          let job = call "graded_manage" (J.Object ["action", J.String "submit";
              "tool", J.String "graded_context"; "arguments", J.Object []]) in
          let terminal = call "graded_manage" (J.Object ["action", J.String "poll";
              "handle", J.member "job" job; "waitSeconds", J.integer 5]) in
          check "the bounded job attempt inherits its background execution state"
            (J.member "isJob" (J.member "result" terminal) = J.Bool true);
          check "later ordinary attempts do not inherit the completed job marker"
            (J.member "isJob" (direct ()) = J.Bool false)));

  run "standalone packaging failure retires its acquired session and authority" (fun () ->
      let root = temporary_directory "graded-standalone-constructor-" in
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let faults = [Out_of_memory; Stack_overflow; Graded.Search_control.Cancelled; Failure "standalone constructor"; Sys.Break] in
      let weak = Weak.create (List.length faults) in
      List.iteri (fun index fault ->
          let created = ref None and acquired = ref None in
          let exercise () =
            let source = Graded.Source.make ~uri:"memory:///standalone-constructor" ~version:index (String.make 65536 's') in
            Weak.set weak index (Some source);
            let create () =
              let service = Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
              created := Some service;
              service in
            let before_handoff session =
              ignore (Sys.opaque_identity source);
              acquired := Some session;
              let context = List.find (fun (tool : Mcp_server.tool) -> tool.name = "graded_context") session.Mcp_server.tools in
              ignore (context.call (J.Object ["declarations", J.String "lemma local: shows ⊤ by truth"]));
              check "the fixture owns a real checked private context before failure"
                (not (Research_service.empty (Option.get !created)));
              raise fault in
            match Research_service.standalone ~before_handoff create with
            | _ -> false | exception error -> error == fault in
          check "packaging preserves the exact constructor exception" (exercise ());
          check "failed packaging releases the session's actual context handle"
            (Research_service.empty (Option.get !created));
          let session = Option.get !acquired in
          let context = List.find (fun (tool : Mcp_server.tool) -> tool.name = "graded_context") session.tools in
          check "the authority is stopped before the failure escapes, and says its handles are gone"
            (match context.call (J.Object []) with
             | _ -> false
             | exception Tool_failure.Failed failure -> failure.code = Research_authority_lost);
          acquired := None; created := None) faults;
      Gc.full_major (); Gc.full_major ();
      for index = 0 to Weak.length weak - 1 do
        check "constructor hooks are not retained after packaging failure" (not (Weak.check weak index))
      done;
      (* A packaging failure keeps the backtrace of where it was raised, not
         that of the cleanup it ran before passing it on. *)
      let recording = Printexc.backtrace_status () in
      Printexc.record_backtrace true;
      let trace = match Research_service.standalone ~before_handoff:(fun _ -> failwith "packaging fault")
                          (fun () -> Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation) with
        | owned -> owned.session.finish (); owned.close (); ""
        | exception Failure _ -> Printexc.raw_backtrace_to_string (Printexc.get_raw_backtrace ()) in
      Printexc.record_backtrace recording;
      check "the failure's backtrace begins where it was raised"
        (String.starts_with ~prefix:"Raised at Stdlib.failwith" trace && contains trace "test_research_service.ml");
      let weak_success = Weak.create 1 in
      let success () =
        let source = Graded.Source.make ~uri:"memory:///standalone-success-hook" ~version:0 "success" in
        Weak.set weak_success 0 (Some source);
        Research_service.standalone ~before_handoff:(fun _ -> ignore (Sys.opaque_identity source))
          (fun () -> Research_service.create ~jobs:1 ~capacity:1 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation) in
      let owned = success () in
      Gc.full_major (); Gc.full_major ();
      check "the live successfully packaged authority retains no constructor hook source"
        (not (Weak.check weak_success 0));
      owned.session.finish (); owned.close ());

  (* A small workspace, and the tools of one session over it, for the
     retention contracts below. *)
  let write_theories root theories =
    List.iter (fun (name, text) ->
        Out_channel.with_open_text (Filename.concat root (name ^ ".grd")) (fun channel -> output_string channel text))
      theories in
  let with_tools ?wrap prefix theories action =
    let root = temporary_directory prefix in
    write_theories root theories;
    let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
    let service = Research_service.create ~jobs:1 ~capacity:2 ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
    let session = Research_service.tools ?wrap service in
    Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
        let call name fields = match List.find_opt (fun (tool : Mcp_server.tool) -> tool.name = name) session.tools with
          | Some tool -> tool.call (J.Object fields)
          | None -> failwith (name ^ " is unavailable") in
        action call) in
  let held call = match J.member "handles" (call "graded_inspect" ["view", J.String "handles"]) with
    | J.Array handles -> List.map (fun handle -> J.field "handle" J.as_string handle) handles
    | _ -> failwith "the handles view lists no handles" in
  let added call before = List.filter (fun id -> not (List.mem id before)) (held call) in
  let retained call = J.field "retainedSourceBytes" J.as_integer (call "graded_status" []) in
  let names list = J.Array (List.map (fun name -> J.String name) list) in
  let libraries = ["Lib", "theory Lib where\ndef beacon_light : prop \u{2192} prop where beacon_light p = p\n";
                   "Other", "theory Other where\ndef other_light : prop \u{2192} prop where other_light p = p\n"] in

  run "managed theory profiles retain every outcome across pages" (fun () ->
      let good = "theory Good where\n" ^
        String.concat "\n" (List.init 6 (fun index -> Printf.sprintf "lemma valid%d: shows ⊤ by truth" index)) in
      let theories = [
        "Good", good;
        "Broken", "theory Broken where lemma invalid: shows ⊥ by truth";
        "Bundle", "theory Bundle where import Broken import Good"] in
      with_tools "graded-theory-profile-" theories (fun call ->
          let manage = call "graded_manage" in
          let submit theory profiling =
            let result = manage ["action", J.String "submit"; "tool", J.String "graded_context";
                                 "theoryProfile", J.Bool profiling;
                                 "arguments", J.Object ["theory", J.String theory]] in
            J.member "job" result in
          let poll handle =
            manage ["action", J.String "poll"; "handle", handle; "waitSeconds", J.integer 5] in
          let page handle offset limit =
            J.member "theoryProfile" (manage ["action", J.String "profile"; "handle", handle;
                "offset", J.integer offset; "limit", J.integer limit]) in
          let handle = submit "Bundle" true in
          let terminal = poll handle in
          check "the requested root still fails" (J.member "status" terminal = J.String "failed");
          check "the ordinary poll carries no timing rows" (J.member_opt "theoryProfile" terminal = None);
          let first = page handle 0 1 and rest = page handle 1 3 in
          check "the failed root still has a complete closure"
            (J.member "closureComplete" first = J.Bool true && J.member "theories" first = J.integer 3);
          check "pages are consecutive and end at the closure size"
            (J.member "nextOffset" first = J.integer 1 && J.member "nextOffset" rest = J.Null);
          let rows = J.field "rows" J.as_array first @ J.field "rows" J.as_array rest in
          let row theory = List.find (fun row -> J.member "theory" row = J.String theory) rows in
          let broken = row "Broken" and good = row "Good" and bundle = row "Bundle" in
          check "the failing theory has actual document timing"
            (J.member "status" broken = J.String "failed"
             && J.member "route" (J.member "timing" broken) = J.String "document");
          let slowest row = J.member "slowestCommand" (J.member "timing" row) in
          let slow_commands row = J.field "slowCommands" J.as_array (J.member "timing" row) in
          check "the rejected command is included in the timings"
            (J.member "outcome" (slowest broken) = J.String "failed"
             && String.starts_with ~prefix:"lemma invalid" (J.field "heading" J.as_string (slowest broken)));
          check "the independent theory still checks"
            (J.member "status" good = J.String "checked"
             && J.member "route" (J.member "timing" good) = J.String "document"
             && J.member "sourceChecked" (slowest good) = J.Bool true);
          check "a command's timing names the methods its proofs called, failed or not"
            (J.member "methods" (slowest good) = J.Array [J.String "truth"]
             && J.member "methods" (slowest broken) = J.Array [J.String "truth"]);
          let steps row = J.field "documentSteps" J.as_integer (J.member "timing" row) in
          check "a theory checked from its source counts the work its commands charged" (steps good > 0);
          check "and, apart, the work they did uncharged"
            (J.field "documentUnchargedSteps" J.as_integer (J.member "timing" good) >= 0);
          let phases row = match J.member "phaseSeconds" (slowest row) with
            | J.Object fields -> List.map fst fields
            | _ -> [] in
          let preparation = ["statement-syntax"; "statement"; "label-aliases";
            "local-values"; "local-grade-filter"; "local-label-tactics"; "prelude"; "preparation"] in
          check "phase timing covers only the phases entered by each command"
            (phases good = preparation @ ["proof"; "transport"]
             && phases broken = preparation @ ["proof"]);
          check "command phase counts are independent of the timings"
            (J.member "phaseCounts" (slowest good) = J.Object [
              "local-deferred-computations", J.integer 0;
              "local-deferred-publications", J.integer 0;
              "local-deferred-races-lost", J.integer 0]);
          check "a document retains its five slowest commands with the longest first"
            (match slow_commands good with
             | first :: [_; _; _; _] -> first = slowest good
             | _ -> false);
          check "the blocked root has no check timing"
            (J.member "status" bundle = J.String "blocked" && J.member "blockedBy" bundle = J.String "Broken"
             && J.member "timing" bundle = J.Null);
          let warm = submit "Good" true in
          ignore (poll warm);
          let row = List.hd (J.field "rows" J.as_array (page warm 0 1)) in
          check "warm reuse bypasses command execution"
            (J.member "route" (J.member "timing" row) = J.String "memory"
             && J.member "documentSeconds" (J.member "timing" row) = J.Number "0.000000000"
             && steps row = 0
             && slowest row = J.Null && slow_commands row = []);
          let ordinary = submit "Good" false in
          ignore (poll ordinary);
          let refused = failure (fun () -> page ordinary 0 1) in
          check "ordinary jobs retain no profile" (refused.code = Job_no_profile);
          ignore (manage ["action", J.String "release"; "handles", J.Array [handle; warm; ordinary]]);
          let released = failure (fun () -> page handle 0 1) in
          check "released jobs no longer retain their profile" (released.code = Handle_unknown)));

  run "a theory charges the same work whether its imports were checked beside it or before it" (fun () ->
      (* The canary compares the work a theory charges in the first check of
         a run, which is either in the closure of the theory that first
         reaches it or after its imports were checked, and their images
         written, for an earlier closure. A locale's assumptions, opened in
         a context beside the hypotheses its imported facts carry, and a
         structure's selection procedures, met by the simplifier, cost the
         same either way. *)
      let theories = [
        "Spec", String.concat "\n" [
          "theory Spec where";
          "structure duo α = Duo";
          "  first : α,";
          "  second : α";
          "locale Transitive =";
          "    fixes r : α → α → prop";
          "  assumes reflexive: ∀x. r x x";
          "      and transitive: ∀x y z. r x y ⇒ r y z ⇒ r x z";
          "where";
          "  lemma chain:";
          "    assumes r a b";
          "        and r b c";
          "      shows r a c";
          "  using transitive assms";
          "  by blast";
          "end";
          ""];
        "User", String.concat "\n" [
          "theory User where";
          "open import Spec";
          "lemma unchanged:";
          "  shows first (with_second y p) = first p";
          "by simp";
          "lemma replaced:";
          "  shows second (with_second y (with_first x p)) = y";
          "by simp";
          "context Transitive where";
          "  lemma longer:";
          "    assumes r a b";
          "        and r b c";
          "        and r c d";
          "      shows r a d";
          "  using chain assms";
          "  by blast";
          "end";
          ""]] in
      (* Each service checks its roots in turn, over one source root and one
         image store, so that a later service installs from images what an
         earlier one checked. *)
      let user_steps services =
        let root = temporary_directory "graded-research-determinism-" in
        write_theories root theories;
        let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
        List.fold_left (fun found roots ->
            let theory_images = Graded.Theory_image.create ~secret:(String.make 32 's')
                ~directory:(Filename.concat root "images") () in
            Fun.protect ~finally:(fun () -> Graded.Theory_image.close theory_images) (fun () ->
                let service = Research_service.create ~jobs:1 ~capacity:2 ~theory_images ~build:"test"
                    ~workspace:(Graded_editor.Workspace.create root) foundation in
                let session = Research_service.tools service in
                Fun.protect ~finally:(fun () -> session.finish (); Research_service.close service) (fun () ->
                    let manage = List.find (fun (tool : Mcp_server.tool) -> tool.name = "graded_manage") session.tools in
                    let manage fields = manage.call (J.Object fields) in
                    List.fold_left (fun found theory ->
                        let job = J.member "job" (manage ["action", J.String "submit"; "tool", J.String "graded_context";
                                                          "theoryProfile", J.Bool true;
                                                          "arguments", J.Object ["theory", J.String theory]]) in
                        let terminal = manage ["action", J.String "poll"; "handle", job; "waitSeconds", J.integer 60] in
                        check (theory ^ " checks") (J.member "status" terminal = J.String "completed");
                        let rows = J.field "rows" J.as_array (J.member "theoryProfile" (manage [
                            "action", J.String "profile"; "handle", job; "offset", J.integer 0; "limit", J.integer 50])) in
                        ignore (manage ["action", J.String "release"; "handles", J.Array [job]]);
                        let row name = List.find_opt (fun row -> J.member "theory" row = J.String name) rows in
                        let timing name = Option.map (fun row -> J.member "timing" row) (row name) in
                        match timing "User", timing "Spec" with
                        | Some user, Some spec when J.member "route" user = J.String "document" ->
                            Some (J.field "documentSteps" J.as_integer user, J.field "route" J.as_string spec)
                        | _ -> found) found roots))) None services in
      match user_steps [["User"]], user_steps [["Spec"]; ["User"]] with
      | Some (beside, "document"), Some (after, "image") ->
          (* Charging the locale comparisons or the selection procedures to
             the wrong check made these differ by a fifth. What remains is
             the kernel counting physically distinct nodes, of which an
             image shares more than a check from source: a few steps in ten
             thousand. *)
          check "the work charged is the same, up to node sharing" (100 * abs (beside - after) <= beside)
      | _ -> check "the theory is checked from its source, its import beside it and then from an image" false);

  run "composing a scoped helper into its parent registers no hidden handle" (fun () ->
      with_tools "graded-compose-handles-" [] (fun call ->
          let context = J.member "context" (call "graded_context" []) in
          let parent = J.member "branch" (call "graded_formulate" ["context", context;
                                                                    "declaration", J.String "lemma identity: shows p \u{21D2} p"]) in
          let helper () =
            let claim = call "graded_formulate" ["branch", parent; "declaration", J.String "have h: p \u{21D2} p"] in
            let proved = call "graded_experiment" ["branch", J.member "branch" claim; "method", J.String "iprover"] in
            check "the scoped helper is proved" (J.member "status" proved = J.String "proved");
            J.member "branch" proved in
          let compose proof =
            let before = held call in
            let composed = call "graded_compose" ["proof", proof; "includeState", J.Bool true] in
            check_eq "only the composed branch is added" ~show:(String.concat ", ")
              [J.as_string (J.member "branch" composed)] (added call before);
            check "the composed branch names the parent's own handle" (J.member "parent" composed = parent) in
          compose (helper ());
          (* A released parent is still the claim's to join, under the
             handle it had, and no new handle takes its place. *)
          let proof = helper () in
          ignore (call "graded_manage" ["action", J.String "release"; "handles", J.Array [parent]]);
          compose proof));

  run "contexts combining the same checked imports share one theory and one charge" (fun () ->
      let root = temporary_directory "graded-combined-sharing-" in
      write_theories root libraries;
      let foundation = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let environment = Research_environment.create ~jobs:1 ~before_install:ignore ~build:"test" ~workspace:(Graded_editor.Workspace.create root) foundation in
      let weak = Weak.create 1 in
      requested (fun () ->
          let first = Research_branches.open_context environment ~imports:["Lib"; "Other"] () in
          let second = Research_branches.open_context environment ~imports:["Lib"; "Other"] () in
          let other = Research_branches.open_context environment ~imports:["Other"] () in
          check "the same imports give the same theory" (first.theory == second.theory);
          check "and the same charge" (first.footprint = second.footprint);
          check "other imports give another theory" (first.theory != other.theory && first.footprint <> other.footprint);
          check "a context names its sources by digest"
            (List.length first.sources = 2
             && List.for_all (fun (pin : Research_branches.pin) -> String.length pin.digest = 64) first.sources);
          let table = Research_handles.create ~kind:(fun _ -> "context")
              ~retains:(fun (context : Research_branches.context) -> context.footprint) () in
          let owner = Research_handles.open_session table in
          Research_handles.with_current (Some owner) (fun () ->
              ignore (Research_handles.add table first);
              let once = Research_handles.retained_bytes table in
              check "a combined theory is charged an estimate of its own" (once > 0);
              ignore (Research_handles.add table second);
              check "a second context over it adds nothing" (Research_handles.retained_bytes table = once));
          ignore (Research_handles.end_session table owner);
          Weak.set weak 0 (Some first.theory));
      Gc.full_major (); Gc.full_major ();
      check "remembering a combination keeps none of its theory alive" (not (Weak.check weak 0));
      with_tools "graded-combined-charge-" libraries (fun call ->
          let opened imports = ignore (call "graded_context" ["imports", names imports]) in
          opened ["Lib"];
          let once = retained call in
          opened ["Lib"];
          check "a second handle on a combined theory charges nothing more" (retained call = once);
          opened ["Other"];
          check "a different combination is charged afresh" (retained call > once)));

  run "a kind's handle bound refuses only that kind, and frees on release" (fun () ->
      let table = Research_handles.create ~kind:fst ~kind_limit:(function "context" -> Some 2 | _ -> None) () in
      let owner = Research_handles.open_session table in
      Research_handles.with_current (Some owner) (fun () ->
          let first = Research_handles.add table ("context", 1) in
          ignore (Research_handles.add table ("context", 2));
          check_eq "a third context is refused" ~show:Tool_failure.Code.to_string Handle_limit
            (failure (fun () -> Research_handles.add table ("context", 3))).code;
          ignore (Research_handles.add table ("branch", 4));
          Research_handles.remove table first;
          ignore (Research_handles.add table ("context", 5));
          check_eq "other kinds and released room remain usable" ~show:string_of_int 3 (Research_handles.total table));
      ignore (Research_handles.end_session table owner));

  run "a branch is charged its own text, not its context's again" (fun () ->
      with_tools "graded-branch-weight-" [] (fun call ->
          let declarations = String.concat "\n" (List.init 32 (fun index ->
              Printf.sprintf "lemma padding_%d: shows p \u{21D2} p by iprover" index)) in
          let charge context =
            let before = retained call in
            let branch = call "graded_formulate" ["context", context; "declaration", J.String "lemma identity: shows p \u{21D2} p"] in
            J.member "branch" branch, retained call - before in
          let bare = J.member "context" (call "graded_context" []) in
          let before = retained call in
          let extended = J.member "context" (call "graded_context" ["declarations", J.String declarations]) in
          let context_charge = retained call - before in
          let _, bare_charge = charge bare in
          let branch, extended_charge = charge extended in
          check_eq "the context's declarations are not charged to its branch again" ~show:string_of_int
            bare_charge extended_charge;
          check "the context is charged for checking its declarations"
            (context_charge > String.length declarations && context_charge > extended_charge);
          (* Released, the context is still retained by its branch, and stays charged. *)
          let before = retained call in
          ignore (call "graded_manage" ["action", J.String "release"; "handles", J.Array [extended]]);
          check_eq "the branch keeps its released context's charge" ~show:string_of_int before (retained call);
          ignore (call "graded_manage" ["action", J.String "release"; "handles", J.Array [branch]]);
          check_eq "releasing the branch releases the context's charge with its own" ~show:string_of_int
            (before - context_charge - extended_charge) (retained call)));

  run "a stopped call reports the first sixteen warnings and counts the rest" (fun () ->
      let source = Graded.Source.make ~uri:"memory:///warnings" ~version:0 "warned" in
      let wrap name call = if name <> "graded_experiment" then call else fun _ ->
          for index = 1 to 40 do
            Research_environment.warn (Graded.Diagnostic.warning ~code:(Graded.Diagnostic.code_of_name "test.warning") ~phase:Graded.Diagnostic.Elaboration
                                         (Graded.Source.whole source) (Printf.sprintf "noted %02d" index))
          done;
          let control = Option.get (Research_environment.active_control ()) in
          while true do Graded.Search_control.poll control; Unix.sleepf 0.01 done;
          J.Null in
      with_tools ~wrap "graded-warning-bound-" [] (fun call ->
          let context = J.member "context" (call "graded_context" []) in
          let branch = J.member "branch" (call "graded_formulate" ["context", context;
                                                                    "declaration", J.String "lemma identity: shows p \u{21D2} p"]) in
          let error = match call "graded_experiment" ["branch", branch; "method", J.String "iprover"; "seconds", J.integer 1] with
            | _ -> failwith "the experiment was not stopped"
            | exception Tool_failure.Failed failure -> failure.error in
          check ("the first sixteen are reported: " ^ error) (List.for_all (fun index ->
              Graded.Text.contains error (Printf.sprintf "Noted %02d" index)) (List.init 16 succ));
          check ("the rest are only counted: " ^ error)
            (not (Graded.Text.contains error "Noted 17") && Graded.Text.contains error "and 24 more")));

  run "an experiment's failure tells a verdict from a spent budget and from an unfinished search" (fun () ->
      (* A search that runs until its limit stops it, as a method that does
         not terminate does. *)
      let wrap name call = if name <> "graded_experiment" then call else fun arguments ->
          if J.member_opt "method" arguments <> Some (J.String "endless") then call arguments
          else (
            let control = Option.get (Research_environment.active_control ()) in
            while true do Graded.Search_control.poll control; Unix.sleepf 0.01 done;
            J.Null) in
      with_tools ~wrap "graded-research-outcomes-" [] (fun call ->
          let context = J.member "context" (call "graded_context" []) in
          let goal = J.member "branch" (call "graded_formulate" ["context", context;
                                                                  "declaration", J.String "lemma unavailable: fixes p : prop shows p"]) in
          let failed fields = match call "graded_experiment" (("branch", goal) :: fields) with
            | result -> failwith ("the experiment succeeded: " ^ J.encode result)
            | exception Tool_failure.Failed failure -> Tool_failure.to_json failure in
          let field name json = J.member_opt name json in
          let exhausted json = Option.bind (field "diagnostic" json) (J.member_opt "exhausted") in
          let refuted = failed ["method", J.String "assumption"] in
          check_eq "a method that does not prove its goal is a verdict" ~show:(fun json -> J.encode json)
            (J.Array [J.String "proof.failed"; J.String "failed"]) (J.Array [J.member "code" refuted; J.member "outcome" refuted]);
          check "a verdict's diagnostic is not marked exhausted" (exhausted refuted = None);
          let spent = failed ["method", J.String "iprover"; "maxSteps", J.integer 1] in
          check_eq "a method that spends its steps is exhausted, not failed" ~show:(fun json -> J.encode json)
            (J.Array [J.String "proof.resource"; J.String "exhausted"]) (J.Array [J.member "code" spent; J.member "outcome" spent]);
          check "its diagnostic is marked exhausted" (exhausted spent = Some (J.Bool true));
          let unfinished = failed ["method", J.String "endless"; "seconds", J.integer 1] in
          check_eq "a search stopped by the call's limit is a timeout, neither failed nor exhausted" ~show:(fun json -> J.encode json)
            (J.Array [J.String "research.timeout"; J.String "timeout"]) (J.Array [J.member "code" unfinished; J.member "outcome" unfinished]);
          let input = call "graded_inspect" ["handle", goal] in
          check_eq "every attempt left its input branch open with its goal" ~show:(fun json -> J.encode json)
            (J.Array [J.String "open"; J.integer 1]) (J.Array [J.member "status" input; J.integer (List.length (J.as_array (J.member "goals" input)))]);
          let proved = call "graded_experiment" ["branch", J.member "branch" (call "graded_formulate"
              ["context", context; "declaration", J.String "lemma identity: fixes p : prop shows p \u{21D2} p"]); "method", J.String "iprover"] in
          check_eq "a proof's result is final and proved" ~show:(fun json -> J.encode json)
            (J.Array [J.String "proved"; J.integer 0]) (J.Array [J.member "status" proved; J.member "goalCount" proved])));

  run "a fact search refuses its unreadable or overlong text at the argument, not as a fault" (fun () ->
      with_tools "graded-search-refusal-" [] (fun call ->
          let context = J.member "context" (call "graded_context"
              ["declarations", J.String "lemma implies_self: fixes q : prop shows q \u{21D2} q by iprover"]) in
          let facts fields = call "graded_inspect" (["view", J.String "facts"; "handle", context] @ fields) in
          let refused fields = failure (fun () -> facts fields) in
          let found = J.member "items" (facts ["pattern", J.String "r \u{21D2} r"]) in
          check "a free name of the pattern matches any term"
            (List.exists (fun item -> J.member "name" item = J.String "Foundation.implies_self") (J.as_array found));
          List.iter (fun (pattern, what) ->
              let failure = refused ["pattern", J.String pattern] in
              let diagnostic = Option.value failure.diagnostic ~default:(J.Object []) in
              let location = J.member_opt "location" diagnostic in
              check (what ^ " is refused as its diagnostic, not as a fault: " ^ Tool_failure.Code.to_string failure.code)
                (failure.code <> Tool_failure.Code.Internal_exception && J.member_opt "code" diagnostic = Some (J.String (Tool_failure.Code.to_string failure.code)));
              check (what ^ " is located in the pattern argument")
                (Option.map (J.member "argument") location = Some (J.String "pattern")
                 && String.starts_with ~prefix:"pattern:1:" failure.error);
              check (what ^ "'s refusal says how to write a pattern")
                (match J.member_opt "message" diagnostic with
                 | Some (J.String message) -> Graded.Text.contains message "A conclusion pattern is a proposition"
                 | _ -> false))
            ["?x \u{21D2} ?x", "an unknown abbreviation"; "r \u{2227}", "unparsable text"];
          List.iter (fun argument ->
              let failure = refused [argument, J.String (String.make 4097 'a')] in
              check (argument ^ " longer than 4096 bytes is an invalid argument")
                (failure.code = Argument_invalid && String.starts_with ~prefix:argument failure.error))
            ["query"; "pattern"]));

  run "a fact search locates a fact in the agent's own declarations, not by an internal URI" (fun () ->
      (* Each lemma is one line, its arrow one UTF-16 unit of three bytes. *)
      let lemma name = Printf.sprintf "lemma %s: fixes q : prop shows q \u{21D2} q by iprover" name in
      let width text = String.length text - 2 in
      let place line text = J.Object ["start", J.Object ["line", J.integer line; "character", J.integer 0];
                                      "end", J.Object ["line", J.integer line; "character", J.integer (width text)]] in
      with_tools "graded-search-origin-" ["Lib", "theory Lib where\n" ^ lemma "library_self" ^ "\n"] (fun call ->
          let declarations = "def marker : prop where marker = \u{22A4}\n\n" ^ lemma "declared_self" in
          let context = J.member "context" (call "graded_context" ["imports", names ["Lib"]; "declarations", J.String declarations]) in
          let items = J.as_array (J.member "items" (call "graded_inspect"
              ["view", J.String "facts"; "handle", context; "query", J.String "self"])) in
          let located suffix = match List.find_opt (fun item ->
              String.ends_with ~suffix (J.field "name" J.as_string item)) items with
            | Some item -> J.member "locations" item
            | None -> failwith ("no fact named " ^ suffix ^ " among " ^ J.encode (J.Array items)) in
          check_eq "a declaration of the context is located in its argument, at its own line" ~show:(fun json -> J.encode json)
            (J.Array [J.Object ["argument", J.String "declarations"; "range", place 2 (lemma "declared_self")]])
            (located ".declared_self");
          check_eq "a workspace fact is still located by its theory" ~show:(fun json -> J.encode json)
            (J.Array [J.Object ["theory", J.String "Lib"; "range", place 1 (lemma "library_self")]])
            (located "Lib.library_self")));

  finish ()
