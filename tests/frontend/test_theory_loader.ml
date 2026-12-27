(** Loading invalidates descendants by dependency identity, not import order. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let base = Foundation.create bootstrap

let id = Ident.of_string
let theory_name = Theory_name.of_string

let source name version text = Source.make ~uri:("file:///" ^ name ^ ".grd") ~version text

(* The theories here import no prelude, so each datatype gives a
   constructor an argument: an enumeration numbers its constructors by the
   prelude's natural numerals. *)

let () =
  run "a load checks first the theories whose recorded checks took longest" (fun () ->
      (* Three independent imports of a root on two processors: the two
         that weigh most are dispatched first, and the third only once one
         of them has finished. By source size Small weighs least; by their
         records, Large does. *)
      let texts = ["Small", "theory Small where\ndef small_value : prop where small_value = ⊤\n";
                   "Medium", "theory Medium where\ndef medium_value : prop where medium_value = ⊤\n" ^ String.make 1024 ' ';
                   "Large", "theory Large where\ndef large_value : prop where large_value = ⊤\n" ^ String.make 4096 ' ';
                   "Top", "theory Top where\nimport Small\nimport Medium\nimport Large\n"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) texts with
        | Some text -> Ok (source (Theory_name.to_string name) 1 text)
        | None -> Error "missing" in
      (* The import whose check began last. Not the first to begin after
         another's ended: on a busy host the second processor may start only
         after the first has checked one theory and taken the next. *)
      let last recorded =
        let started = ref [] and lock = Mutex.create () in
        let on_activity event = Mutex.protect lock (fun () -> match event with
            | Theory_loader.Checking name when Theory_name.to_string name <> "Top" ->
                started := Theory_name.to_string name :: !started
            | _ -> ()) in
        ignore (Theory_loader.load ~jobs:2 ~on_activity (Theory_loader.create ?recorded base) ~read (theory_name "Top") |> success);
        match !started with [] -> "none" | latest :: _ -> latest in
      check_eq "without a record, the smallest source waits" ~show:Fun.id "Small" (last None);
      let recorded name = match Theory_name.to_string name with
        | "Small" -> Some 30. | "Medium" -> Some 20. | "Large" -> Some 0.1 | _ -> None in
      check_eq "with one, the theory whose check took least" ~show:Fun.id "Large" (last (Some recorded));
      (* A theory without a record is weighed by its source at the rate of
         the recorded ones. *)
      let partial name = match Theory_name.to_string name with "Small" -> Some 0.06 | "Medium" -> Some 0.001 | _ -> None in
      check_eq "and one without a record by its source, at the recorded rate" ~show:Fun.id "Medium" (last (Some partial)));
  run "retained canonical theories release captured readers and preserve deferred hidden-name diagnostics" (fun () ->
      List.iter (fun (present, proposal) ->
          let stable_calls = ref 0 in
          (* The server-owned resolver, never the load's reader, decides
             whether a theory the load did not read is available. *)
          let authority = Theory_loader.authority ~source_exists:(fun name ->
              incr stable_calls; present || Theory_name.to_string name <> "Lib") base in
          let lib name = if Theory_name.to_string name = "Lib" then
              Ok (source "Lib" 1 "theory Lib where def beacon_light : prop → prop where beacon_light p = p")
            else Error "missing" in
          ignore (Theory_loader.shared_load ~jobs:1 authority ~read:lib (theory_name "Lib") |> success);
          let weak = Weak.create 1 and weak_reader = Weak.create 1 in
          let populate () =
            let retired = source "RetiredProposal" 1 (String.make 65536 'x') in
            let captured = Hashtbl.create 4 in
            Hashtbl.add captured "RetiredProposal" (Ok retired);
            Weak.set weak 0 (Some retired);
            let reader name =
              match Hashtbl.find_opt captured (Theory_name.to_string name) with
              | Some source -> source
              | None ->
                  let result = match Theory_name.to_string name with
                    | "Root" -> Ok (source "Root" 1 "theory Root where\ndef own : prop where own = ⊤\nlemma general: shows beacon_light p = beacon_light p by (intro; refl)\n")
                    | "Lib" when present -> lib name
                    | _ -> Error "missing" in
                  Hashtbl.add captured (Theory_name.to_string name) result;
                  result in
            Weak.set weak_reader 0 (Some reader);
            if proposal then
              Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Root"] authority ~read:reader [theory_name "Root"]
              |> success |> List.hd |> snd |> Result.map_error fst |> success
            else Theory_loader.shared_load ~jobs:1 authority ~read:reader (theory_name "Root") |> success |> snd in
          let entry = populate () in
          Domain_cache.clear (); Gc.full_major (); Gc.full_major ();
          check "the still-live canonical theory owns neither reader nor unrelated captured source"
            (not (Weak.check weak 0) && not (Weak.check weak_reader 0));
          let checked = Option.get (Theory_loader.checked entry) in
          let command = List.nth checked.document.commands 1 and result = List.nth checked.results 1 in
          let show warnings = List.map (fun (warning : Diagnostic.t) -> warning.code, warning.message) warnings in
          check "the server-owned resolver decides whether an unread Lib was available"
            (List.exists (fun (warning : Diagnostic.t) -> warning.code = Diagnostic.Term_hidden_constant) result.warnings = present);
          let deferred = Theory_document.snapshots result.proof in
          check "deferred proof observations still reconstruct after reader collection" (deferred <> []);
          let replayed = Theory_document.execute ~observe:false (List.hd checked.results).theory command |> success in
          check "deferred source execution preserves hidden-name warning metadata"
            (show result.warnings = show replayed.warnings);
          let consulted = !stable_calls in
          ignore (Theory_document.execute ~observe:false (List.hd checked.results).theory command |> success);
          check "deferred diagnostics consult only the server-owned resolver" (consulted > 0 && !stable_calls > consulted);
          let extra name = if Theory_name.to_string name = "Extra" then
              Ok (source "Extra" 1 "theory Extra where def fresh_light : prop → prop where fresh_light p = p")
            else Error "missing" in
          ignore (Theory_loader.shared_load ~jobs:1 authority ~read:extra (theory_name "Extra") |> success);
          let fresh = source "Root" 2 "theory Root where lemma fresh: shows fresh_light p = fresh_light p by (intro; refl)" in
          let command = (Theory_syntax.parse fresh |> Result.map_error Theory_syntax.summary |> success).commands |> List.hd in
          let fresh = Theory_document.execute ~observe:false entry.theory command |> success in
          check "previously unseen names use only the server-owned source resolver"
            (!stable_calls > 0 && List.exists (fun (warning : Diagnostic.t) -> warning.code = Diagnostic.Term_hidden_constant) fresh.warnings);
          let fallback = Theory_loader.workspace authority ~read:(fun name -> if Theory_name.to_string name = "Root" then Error "gone" else lib name) in
          check "explicit stable workspace resolvers retain their existing behavior"
            (fallback.constants (theory_name "Root") "beacon_light" <> []);
          check "the retained theorem still uses its unchanged nominal signature"
            (Kernel.Signature.admits (Theory.signature entry.theory) (List.hd (Theory.fact entry.theory (id "Root.own.def")).theorems)))
        [true, false; false, false; true, true; false, true]);

  run "a workspace does not keep its authority alive" (fun () ->
      let held = Weak.create 1 in
      let lib name = match Theory_name.to_string name with
        | "Lamp" -> Ok (source "Lamp" 1 "theory Lamp where def lamp_light : prop where lamp_light = ⊤")
        | _ -> Error "missing" in
      let make () =
        let authority = Theory_loader.authority base in
        ignore (Theory_loader.shared_load ~jobs:1 authority ~read:lib (theory_name "Lamp") |> success);
        Weak.set held 0 (Some authority);
        let workspace = Theory_loader.workspace authority ~read:lib in
        check "the workspace names what its authority checked" (workspace.constants (theory_name "Other") "lamp_light" <> []);
        workspace in
      let workspace = make () in
      Gc.full_major (); Gc.full_major ();
      check "the authority is collected though its workspace lives" (not (Weak.check held 0));
      check "and the workspace then names nothing" (workspace.constants (theory_name "Other") "lamp_light" = []));

  run "failed and cancelled loads clear workspace reader ownership of published imports" (fun () ->
      List.iter (fun cancelled ->
          let authority = Theory_loader.authority base and weak = Weak.create 1 in
          let run () =
            let retired = source "Retired" 1 (String.make 65536 'x') in
            Weak.set weak 0 (Some retired);
            let read name =
              if Source.version retired < 0 then failwith "unreachable fixture generation";
              match Theory_name.to_string name with
              | "Keep" -> Ok (source "Keep" 1 "theory Keep where def own : prop where own = ⊤")
              | "Root" -> Ok (source "Root" 1 "theory Root where import Keep lemma bad: shows ⊥ by truth")
              | _ -> Error "missing" in
            let on_activity = function
              | Theory_loader.Checking name when cancelled && Theory_name.to_string name = "Root" -> raise Search_control.Cancelled
              | _ -> () in
            if cancelled then
              check "the original cancellation propagates"
                (try ignore (Theory_loader.shared_load ~jobs:1 ~on_activity authority ~read (theory_name "Root")); false
                 with Search_control.Cancelled -> true)
            else check "the failed source remains failed" (Result.is_error (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Root"))) in
          run ();
          Domain_cache.clear (); (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
          check "published imports never keep a failed invocation's reader capture" (not (Weak.check weak 0)))
        [false; true]);

  run "cache pressure maintenance drops server roots while preserving active nominal contexts" (fun () ->
      let weak = Weak.create 4 in
      let read name =
        let name = Theory_name.to_string name in
        let entry = match name with
          | "Warm" -> Some (0, "theory Warm where\n/// " ^ String.make 65536 'a' ^ "\nalias item = prop\n"
                  ^ String.concat "" (List.init 16 (fun index -> Printf.sprintf "lemma identity%d: shows (λx:prop. x) = (λx:prop. x) by refl\n" index)))
          | "Proposal" -> Some (1, "theory Proposal where import Warm def own : prop where own = ⊤")
          | "Failed" -> Some (2, "theory Failed where import Warm lemma good: shows ⊤ by truth lemma bad: shows ⊥ by truth")
          | "Pinned" -> Some (3, "theory Pinned where def own : prop where own = ⊤")
          | _ -> None in
        match entry with
        | None -> Error "missing"
        | Some (index, text) ->
            let current = source name 1 text in
            if not (Weak.check weak index) then Weak.set weak index (Some current);
            Ok current in
      let authority = Theory_loader.authority base in
      let populate () =
        ignore (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Warm") |> success);
        ignore (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Proposal"] authority ~read [theory_name "Proposal"] |> success);
        check "failed source is retained only as failed metadata" (Result.is_error (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Failed")));
        let _, pinned = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Pinned") |> success in
        Theory.with_scope pinned.theory Namespace.empty in
      let pinned = populate () in
      let before = Theory_loader.cache_usage authority in
      check "the regression populated all three server-owned root classes" (before.hot > 0 && before.proposals = 1 && before.failures = 1);
      let trimmed = Option.get (Theory_loader.trim_caches authority) in
      check "maintenance reports exactly the roots it dropped"
        ((trimmed.hot, trimmed.proposals, trimmed.failures) = (before.hot, before.proposals, before.failures));
      check "strong cache ownership is empty immediately"
        (let after = Theory_loader.cache_usage authority in after.hot = 0 && after.proposals = 0 && after.failures = 0);
      Domain_cache.clear (); (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      check "unowned hot/proposal/failure source graphs become unreachable"
        (not (Weak.check weak 0) && not (Weak.check weak 1) && not (Weak.check weak 2));
      check "active copied contexts retain their own nominal metadata" (Weak.check weak 3);
      let _, current = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Pinned") |> success in
      let theorem = List.hd (Theory.fact current.theory (id "Pinned.own.def")).theorems in
      check "cache trimming never redeclares a live context's actual constants" (Kernel.Signature.admits (Theory.signature pinned) theorem));

  run "canonical proof retention preserves lexical contexts while releasing unused observations" (fun () ->
      let text = "theory Retained where\ndata marker = Mark prop\n\
                  lemma identity: fixes x : marker shows x = x by refl\n\
                  def later : prop where later = ⊤\n" in
      let document = source "Retained" 1 text in
      let read name = if Theory_name.to_string name = "Retained" then Ok document else Error "missing" in
      let authority = Theory_loader.authority base and observations = Weak.create 1 in
      let populate () =
        let _, entry = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Retained") |> success in
        let checked = Option.get (Theory_loader.checked entry) in
        let proof = (List.nth checked.results 1).proof in
        Weak.set observations 0 (Some proof);
        ref (Some entry), checked.initial, List.map (fun (result : Theory_document.result) -> result.theory) checked.results,
        Option.get (List.nth checked.results 1).theorem in
      let full, initial, contexts, theorem = populate () in
      ignore (Theory_loader.trim_caches authority);
      Domain_cache.clear (); Gc.full_major (); Gc.full_major ();
      check "an editor-owned full entry keeps its original observations" (Weak.check observations 0);
      let check_owned () =
        let _, current = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Retained") |> success in
        check "a live full owner is served its exact metadata entry"
          (match !full with Some held -> current == held | None -> false) in
      check_owned ();
      full := None;
      ignore (Theory_loader.trim_caches authority);
      Domain_cache.clear (); Gc.full_major (); Gc.full_major ();
      check "signature and command-theory owners do not pin observed proof states" (not (Weak.check observations 0));
      let steps = ref [] in
      let _, current = Theory_loader.shared_load ~jobs:1 ~on_steps:(fun count -> steps := count :: !steps)
          authority ~read (theory_name "Retained") |> success in
      let checked = Option.get (Theory_loader.checked current) in
      check "the replayable canonical entry needs no source recheck" (List.for_all (( = ) 0) !steps);
      check "initial and per-command lexical theories retain their exact identities"
        (checked.initial == initial && List.for_all2 (fun expected (result : Theory_document.result) -> expected == result.theory)
           contexts checked.results);
      let proof = (List.nth checked.results 1).proof in
      check "ordinary lemma observations remain lazily available" (Theory_document.pending proof);
      let snapshots = Theory_document.snapshots proof in
      let languages = List.filter_map (fun (snapshot : Proof_check.snapshot) ->
          Option.map (fun (context : Proof_check.context_snapshot) -> context.language) snapshot.context) snapshots in
      check "replaying preserves the original nominal declarations" (languages <> [] && List.for_all (fun language ->
          Kernel.Signature.admits (Theory.signature language) theorem) languages);
      check "replaying cannot see its own theorem or a later declaration"
        (List.for_all (fun language -> Theory.resolve_fact language (id "Retained.identity") = None
                                     && Theory.resolve_fact language (id "Retained.later.def") = None) languages));

  run "cache maintenance never waits or invokes publication listeners" (fun () ->
      let authority = Theory_loader.authority base in
      let refused = ref false and visits = ref 0 in
      Theory_loader.on_publish authority (fun () -> incr visits; refused := Theory_loader.trim_caches authority = None);
      let read name = if Theory_name.to_string name = "Busy" then Ok (source "Busy" 1 "theory Busy where alias item = prop") else Error "missing" in
      ignore (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Busy") |> success);
      check "reentrant maintenance returns busy without disturbing the owner" (!refused && !visits > 0);
      let before = !visits in
      ignore (Theory_loader.trim_caches authority);
      check "maintenance does not run arbitrary publisher callbacks" (!visits = before));

  run "a faulty publication listener stops neither the others nor the load that publishes" (fun () ->
      let authority = Theory_loader.authority base in
      let heard = ref 0 in
      Theory_loader.on_publish authority (fun () -> incr heard);
      Theory_loader.on_publish authority (fun () -> failwith "listener defect");
      let read name = if Theory_name.to_string name = "Heard" then Ok (source "Heard" 1 "theory Heard where alias item = prop") else Error "missing" in
      ignore (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Heard") |> success);
      let faults = (Theory_loader.cache_usage authority).faults in
      check "the load published, the other listener heard it, and the defect is recorded once"
        (!heard > 0 && List.length faults = 1 && contains (List.hd faults) "listener defect"
         && (Theory_loader.cache_usage authority).hot = 1));

  run "tracked load ownership survives a registration-time control fault" (fun () ->
      let authority = Theory_loader.authority base in
      let injected = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          if (Theory_loader.traffic authority).loads <> [] then (injected := true; raise Out_of_memory);
          false)} in
      check "the registered load preserves the original exhaustion"
        (try ignore (Theory_loader.shared_load ~jobs:1 ~control authority ~read:(fun _ -> Error "missing") (theory_name "Unstarted")); false
         with Out_of_memory -> true);
      let traffic = Theory_loader.traffic authority in
      check "the control fault occurred after registration" !injected;
      check "a failed tracked load leaves no registry roots" (traffic.loads = [] && traffic.checks = []));

  run "active checks report the next command to every observer" (fun () ->
      let authority = Theory_loader.authority base in
      let name = theory_name "Tracked" in
      let text = source "Tracked" 1 "theory Tracked where\nalias first = prop\nalias second = prop\n" in
      let progress = ref [] in
      let on_activity = function
        | Theory_loader.Commands (_, completed, next) ->
            (match (Theory_loader.traffic authority).checks with
             | [check] ->
                 Check.check "a shared check publishes the progress event before reporting it"
                   (check.theory_name = "Tracked" && check.requester = "the editor"
                    && check.commands = completed && Option.equal Source.equal_range check.next next);
                 progress := (completed, Option.map Source.slice check.next) :: !progress
             | _ -> failwith "expected one shared check in progress")
        | _ -> () in
      ignore (Theory_loader.shared_load ~jobs:1 ~requester:"the editor" ~on_activity authority
                ~read:(fun requested -> if requested = name then Ok text else Error "missing") name |> success);
      check "progress names the next command and ends after the last one"
        (List.rev !progress = [0, Some "alias first = prop"; 1, Some "alias second = prop"; 2, None]));

  run "an exhausted leader releases followers and its source without splitting nominal dependencies" (fun () ->
      let authority = Theory_loader.authority base in
      let weak = Weak.create 1 and checks = Atomic.make 0 and awaiting = Atomic.make 0 and release = Atomic.make false in
      let read name =
        let name = Theory_name.to_string name in
        match name with
        | "Ancestor" -> Ok (source name 1 "theory Ancestor where def marker : prop where marker = ⊤")
        | "First" | "Rejected" | "Left" | "Right" -> Ok (source name 1 ("theory " ^ name ^ " where import Ancestor"))
        | _ -> Error "missing" in
      let backend control _ _ document =
        if Theory_name.to_string document.Theory_syntax.name = "Ancestor" && Atomic.fetch_and_add checks 1 = 0 then (
          Weak.set weak 0 (Some document.source);
          let deadline = patient_deadline () in
          while not (Atomic.get release) do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "the exhausted leader was never released";
            Unix.sleepf 0.001
          done;
          raise Out_of_memory);
        Ok None in
      let load ?(on_activity = ignore) name = Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend)
          ~on_activity ~requester:name authority ~read (theory_name name) in
      let first = Domain.spawn (fun () -> try ignore (load "First"); false with Out_of_memory -> true) in
      let deadline = patient_deadline () in
      while Atomic.get checks = 0 do
        if Deadline.expired deadline then failwith "the exhausted leader never began";
        Unix.sleepf 0.001
      done;
      let rejected = Domain.spawn (fun () ->
          let on_activity = function Theory_loader.Awaiting _ -> raise Out_of_memory | _ -> () in
          try ignore (load ~on_activity "Rejected"); false with Out_of_memory -> true) in
      check "a follower's callback exhaustion propagates" (Domain.join rejected);
      let traffic = Theory_loader.traffic authority in
      check "failed follower cleanup preserves the active leader and returns its count"
        (List.length traffic.loads = 1
         && match traffic.checks with [{theory_name = "Ancestor"; followers = 0; _}] -> true | _ -> false);
      let on_activity = function Theory_loader.Awaiting (name, _) when Theory_name.to_string name = "Ancestor" -> Atomic.incr awaiting | _ -> () in
      let left = Domain.spawn (fun () -> load ~on_activity "Left") and right = Domain.spawn (fun () -> load ~on_activity "Right") in
      Fun.protect ~finally:(fun () -> Atomic.set release true) (fun () ->
          while Atomic.get awaiting < 2 do
            if Deadline.expired deadline then failwith "the followers never reached the pending promise";
            Unix.sleepf 0.001
          done);
      check "leader exhaustion propagates" (Domain.join first);
      let left = Domain.join left |> success |> snd and right = Domain.join right |> success |> snd in
      check_eq "followers elect exactly one replacement check" ~show:string_of_int 2 (Atomic.get checks);
      check "followers retain the identical nominal ancestor"
        (List.assoc (theory_name "Ancestor") left.dependencies == List.assoc (theory_name "Ancestor") right.dependencies);
      let traffic = Theory_loader.traffic authority in
      check "no load, pending promise or follower survives completed work" (traffic.loads = [] && traffic.checks = []);
      Domain_cache.clear (); Gc.full_major (); Gc.full_major ();
      check "the abandoned source record is not retained by bookkeeping" (not (Weak.check weak 0)));

  (* A check several loads await belongs to all of them: its leader's
     cancellation withdraws the leader alone, and the last load to leave
     stops it. Each case holds the leader inside its backend, which polls the
     control it is given exactly as a running proof does, and advances only
     when the test says so, so that no outcome depends on timing. *)
  let flights ancestor =
    let authority = Theory_loader.authority base in
    let checks = Atomic.make 0 and polls = Atomic.make 0 and cancellations = Atomic.make 0
    and awaiting = Atomic.make 0 and release = Atomic.make false and proceed = Atomic.make true in
    let read name =
      let name = Theory_name.to_string name in
      match name with
      | "Ancestor" -> Ok (source name 1 ancestor)
      | "Left" | "Right" | "Late" -> Ok (source name 1 ("theory " ^ name ^ " where import Ancestor"))
      | _ -> Error "missing" in
    let backend control _ _ document =
      if Theory_name.to_string document.Theory_syntax.name = "Ancestor" && Atomic.fetch_and_add checks 1 = 0 then (
        let deadline = patient_deadline () in
        while not (Atomic.get release) do
          (match Search_control.poll control with
           | () -> Atomic.incr polls
           | exception Search_control.Cancelled ->
               Atomic.incr cancellations;
               while not (Atomic.get proceed) do
                 if Deadline.expired deadline then failwith "the cancelled check was never allowed to unwind";
                 Unix.sleepf 0.001
               done;
               raise Search_control.Cancelled);
          if Deadline.expired deadline then failwith "the shared check was never released";
          Unix.sleepf 0.001
        done);
      Ok None in
    let on_activity = function
      | Theory_loader.Awaiting (name, _) when Theory_name.to_string name = "Ancestor" -> Atomic.incr awaiting
      | _ -> () in
    let load ?control name = Theory_loader.shared_load ~jobs:1 ?control ~backend:(Theory_document.backend backend)
        ~on_activity ~requester:name authority ~read (theory_name name) in
    let wait what condition =
      let deadline = patient_deadline () in
      while not (condition ()) do
        if Deadline.expired deadline then failwith ("never reached: " ^ what);
        Unix.sleepf 0.001
      done in
    (* The backend polls again after [at], so that a cancellation set before
       it has been observed by the check. *)
    let polled_after what at = wait what (fun () -> Atomic.get polls >= at + 2) in
    let cancelled_load name flag =
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> Atomic.get flag)} in
      Domain.spawn (fun () -> try ignore (load ~control name); `Finished with Search_control.Cancelled -> `Cancelled) in
    let finished name = Domain.spawn (fun () -> load name) in
    authority, checks, polls, cancellations, awaiting, release, proceed, wait, polled_after, cancelled_load, finished in

  run "a leader's cancellation leaves the shared check running for the loads awaiting it" (fun () ->
      let authority, checks, polls, cancellations, awaiting, release, _, wait, polled_after, cancelled_load, finished =
        flights "theory Ancestor where def marker : prop where marker = ⊤" in
      let leader_flag = Atomic.make false in
      let leader = cancelled_load "Left" leader_flag in
      wait "the leader's check" (fun () -> Atomic.get polls > 0);
      let right = finished "Right" and late = finished "Late" in
      wait "the followers' wait" (fun () -> Atomic.get awaiting = 2);
      (match (Theory_loader.traffic authority).checks with
       | [{theory_name = "Ancestor"; requester = "Left"; followers = 2; _}] -> ()
       | _ -> failwith "expected the leader's check with two followers");
      Atomic.set leader_flag true;
      polled_after "the check polling after the leader's cancellation" (Atomic.get polls);
      check "the check is not cancelled by its leader's cancellation" (Atomic.get cancellations = 0);
      (match (Theory_loader.traffic authority).checks with
       | [{theory_name = "Ancestor"; followers = 2; _}] -> ()
       | _ -> failwith "expected the check to keep its followers");
      Atomic.set release true;
      let right = Domain.join right and late = Domain.join late in
      check "the followers take the verdict of the check its leader was cancelled from" (Result.is_ok right && Result.is_ok late);
      check "the leader ends with its own cancellation once the check has ended" (Domain.join leader = `Cancelled);
      check_eq "the theory is checked once" ~show:string_of_int 1 (Atomic.get checks);
      let ancestor = function
        | Ok (_, (entry : Theory_loader.entry)) -> Some (List.assoc (theory_name "Ancestor") entry.dependencies)
        | Error _ -> None in
      check "both followers depend on one ancestor"
        (match ancestor right, ancestor late with Some a, Some b -> a == b | _ -> false);
      check "nothing remains in flight" ((Theory_loader.traffic authority).checks = []));

  run "the last load to leave a shared check cancels it, once" (fun () ->
      let authority, checks, polls, cancellations, awaiting, _, _, wait, polled_after, cancelled_load, _ =
        flights "theory Ancestor where def marker : prop where marker = ⊤" in
      let leader_flag = Atomic.make false and follower_flag = Atomic.make false in
      let leader = cancelled_load "Left" leader_flag in
      wait "the leader's check" (fun () -> Atomic.get polls > 0);
      let follower = cancelled_load "Right" follower_flag in
      wait "the follower's wait" (fun () -> Atomic.get awaiting = 1);
      Atomic.set follower_flag true;
      check "the follower's cancellation ends its own load" (Domain.join follower = `Cancelled);
      polled_after "the check polling after the follower left" (Atomic.get polls);
      check "the leader still wants the check" (Atomic.get cancellations = 0);
      Atomic.set leader_flag true;
      check "the last load's cancellation ends its load" (Domain.join leader = `Cancelled);
      check_eq "the check was cancelled exactly once" ~show:string_of_int 1 (Atomic.get cancellations);
      check_eq "the theory was checked once" ~show:string_of_int 1 (Atomic.get checks);
      check "nothing remains in flight" ((Theory_loader.traffic authority).checks = [] && (Theory_loader.traffic authority).loads = []));

  run "a load reaching a check every load has left starts its own and keeps no cancellation" (fun () ->
      let authority, checks, polls, cancellations, awaiting, _, proceed, wait, _, cancelled_load, finished =
        flights "theory Ancestor where def marker : prop where marker = ⊤" in
      Atomic.set proceed false;
      let flag = Atomic.make false in
      let leader = cancelled_load "Left" flag in
      wait "the leader's check" (fun () -> Atomic.get polls > 0);
      ignore awaiting;
      Atomic.set flag true;
      wait "the check cancelled and still unwinding" (fun () -> Atomic.get cancellations = 1);
      (match (Theory_loader.traffic authority).checks with
       | [{theory_name = "Ancestor"; followers = 0; _}] -> ()
       | _ -> failwith "expected the abandoned check to remain pending");
      let late = finished "Late" in
      check "the late load checks the theory itself" (Result.is_ok (Domain.join late));
      check_eq "the late load did not wait for the abandoned check" ~show:string_of_int 2 (Atomic.get checks);
      Atomic.set proceed true;
      check "the abandoned check ends with its cancellation" (Domain.join leader = `Cancelled);
      check "the cancellation reached no other load" (Atomic.get cancellations = 1);
      check "nothing remains in flight" ((Theory_loader.traffic authority).checks = []);
      let again = finished "Right" in
      check "a load after the cancellation takes the published theory" (Result.is_ok (Domain.join again)));

  run "a shared check's verdict, a failure included, reaches every load awaiting it" (fun () ->
      let authority, checks, polls, _, awaiting, release, _, wait, _, _, finished =
        flights "theory Ancestor where lemma bad: shows ⊥ by truth" in
      let left = finished "Left" in
      wait "the leader's check" (fun () -> Atomic.get polls > 0);
      let right = finished "Right" in
      wait "the follower's wait" (fun () -> Atomic.get awaiting = 1);
      Atomic.set release true;
      let left = Domain.join left and right = Domain.join right in
      (match left, right with
       | Error (left : Diagnostic.t), Error (right : Diagnostic.t) ->
           check "both loads receive the failure of the one check" (left.message = right.message && left.code = right.code)
       | _ -> failwith "expected both loads to fail");
      check_eq "the theory is checked once" ~show:string_of_int 1 (Atomic.get checks);
      check "nothing remains in flight" ((Theory_loader.traffic authority).checks = []));

  run "evicted alias-only canonical metadata does not use an inherited signature as a root" (fun () ->
      let weak = Weak.create 1 in
      let read name =
        let name = Theory_name.to_string name in
        if String.starts_with ~prefix:"Alias" name then (
          let text = if name = "Alias0" then
              "theory Alias0 where\n/// " ^ String.make (64 * 1024) 'a' ^ "\nalias truth = prop\n"
              ^ String.concat "" (List.init 24 (fun index -> Printf.sprintf
                  "lemma identity%d: shows (λx:prop. x) = (λx:prop. x) by refl\n" index))
            else "theory " ^ name ^ " where alias truth = prop" in
          let current = source name 1 text in
          if name = "Alias0" then Weak.set weak 0 (Some current);
          Ok current)
        else Error "missing" in
      let authority = Theory_loader.authority ~retention:64 base in
      let populate () =
        let _, first = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Alias0") |> success in
        check "a type alias owns metadata without adding nominal declarations"
          (Theory.signature first.theory == Theory.signature base
           && List.exists (fun (declared : Documentation.entity) -> declared.kind = Type) (Theory.declared first.theory));
        for index = 1 to 79 do
          ignore (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name ("Alias" ^ string_of_int index)) |> success)
        done in
      populate ();
      Domain_cache.clear (); Gc.full_major (); Gc.full_major ();
      check "the hot metadata set stays within its retention" ((Theory_loader.cache_usage authority).hot = 64);
      check "an inherited live base signature cannot pin evicted own proof/source metadata" (not (Weak.check weak 0)));

  run "a live owned type signature preserves canonical import identities after eviction" (fun () ->
      let read name =
        let name = Theory_name.to_string name in
        if name = "Owned" then Ok (source name 1 "theory Owned where data carrier = C nat")
        else if String.starts_with ~prefix:"Eviction" name then
          Ok (source name 1 ("theory " ^ name ^ " where alias item = prop"))
        else Error "missing" in
      let authority = Theory_loader.authority ~retention:64 base in
      let signature =
        let _, entry = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Owned") |> success in
        Theory.signature entry.theory in
      for index = 0 to 79 do
        ignore (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name ("Eviction" ^ string_of_int index)) |> success)
      done;
      Domain_cache.clear (); Gc.full_major (); Gc.full_major ();
      let _, reloaded = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Owned") |> success in
      let current = Theory.signature reloaded.theory in
      check "reloading shares the actual owned type and constructor, not just their names"
        (Kernel.type_equal (Kernel.make_type signature ("Owned.carrier", [])) (Kernel.make_type current ("Owned.carrier", []))
         && Kernel.symbol_equal (Kernel.constant_symbol signature "Owned.C") (Kernel.constant_symbol current "Owned.C")));

  run "source verification sessions exclude private, extension and traced work" (fun () ->
      let starts = ref 0 and proved = ref 0 and completed = ref 0 and closed = ref 0 in
      let verifier (input : Theory_loader.verification_input) =
        incr starts;
        check "verification sees the declared source name" (Theory_name.to_string input.verification_document.name = "Verified");
        Some Theory_loader.{
          observe_proved = (fun _ -> incr proved);
          complete_theory = (fun _ -> incr completed);
          close_verification = (fun () -> incr closed); image = None; interface = None; exportable = false; install_exported = (fun ~linked:_ _ _ -> None);
          install = (fun _ _ -> None)} in
      let document = source "Verified" 1 "theory Verified where lemma fact: shows ⊤ by truth" in
      let read name = if Theory_name.to_string name = "Verified" then Ok document else Error "missing" in
      let authority = Theory_loader.authority ~verifier base in
      ignore (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Verified") |> success);
      check "a cold source proof is observed and only its completed theory finishes" (!starts = 1 && !proved = 1 && !completed = 1);
      check "a completed source session closes" (!closed = !starts);
      ignore (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Verified") |> success);
      check "a warm shared result does not repeat source verification" (!starts = 1);
      let unchanged action =
        let before = !starts in action (); check "excluded work creates no verification session" (!starts = before) in
      unchanged (fun () -> ignore (Theory_loader.shared_load ~jobs:1 ~publish:false
          (Theory_loader.authority ~verifier base) ~read (theory_name "Verified") |> success));
      unchanged (fun () -> ignore (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Verified"]
          (Theory_loader.authority ~verifier base) ~read [theory_name "Verified"] |> success));
      let control = Search_control.start {Search_control.default with trace = Some ignore} in
      unchanged (fun () -> ignore (Theory_loader.load ~jobs:1 ~control
          (Theory_loader.create ~verifier base) ~read (theory_name "Verified") |> success));
      Proof_trace.configure (Some {Proof_trace.request_level = Spans; max_nodes = 8; select = (fun ~name:_ ~location:_ -> true); deliver = ignore});
      Fun.protect ~finally:(fun () -> Proof_trace.configure None) (fun () ->
          unchanged (fun () -> ignore (Theory_loader.load ~jobs:1
              (Theory_loader.create ~verifier base) ~read (theory_name "Verified") |> success)));
      let backend = Theory_document.backend (fun _ _ _ _ -> Ok None) in
      unchanged (fun () -> ignore (Theory_loader.load ~jobs:1 ~backend
          (Theory_loader.create ~verifier base) ~read (theory_name "Verified") |> success));
      let failed = source "Verified" 2 "theory Verified where lemma good: shows ⊤ by truth lemma bad: shows ⊥ by truth" in
      let before = !completed in
      check "an invalid source remains invalid even with a verifier"
        (match Theory_loader.load ~jobs:1 (Theory_loader.create ~verifier base)
             ~read:(fun name -> if Theory_name.to_string name = "Verified" then Ok failed else Error "missing") (theory_name "Verified") with
         | Error _ -> true | Ok _ -> false);
      check "a failed theory never finishes a verification session" (!completed = before);
      check "failed source sessions also close" (!closed = !starts));

  run "a native-capable backend leaves warm theories off the worker queue" (fun () ->
      let document = source "Warm" 1 "theory Warm where lemma known: shows ⊤ by truth" in
      let read name = if Theory_name.to_string name = "Warm" then Ok document else Error "missing" in
      let started = ref 0 and queued = ref 0 in
      let backend = Theory_document.backend ~native:true (fun _ _ _ _ -> incr started; Ok None) in
      let authority = Theory_loader.authority base in
      let _, before = Theory_loader.shared_load ~jobs:2 ~backend authority ~read (theory_name "Warm") |> success in
      let _, after = Theory_loader.shared_load ~jobs:2 ~backend
          ~on_activity:(function Queued _ -> incr queued | _ -> ()) authority ~read (theory_name "Warm") |> success in
      check "native documents need no extension host" (!started = 0);
      check "a warm native result requires no queue place" (!queued = 0 && before.theory == after.theory));

  run "bounded canonical metadata preserves live nominal declarations" (fun () ->
      let read name =
        let name = Theory_name.to_string name in
        if String.starts_with ~prefix:"Keep" name then
          Ok (source name 1 ("theory " ^ name ^ " where def value : prop where value = ⊤"))
        else Error "missing" in
      let authority = Theory_loader.authority ~retention:64 base in
      let load name = snd (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name name) |> success) in
      let pinned = let entry = load "Keep0" in Theory.with_scope entry.theory Namespace.empty in
      for index = 1 to 100 do ignore (load ("Keep" ^ string_of_int index)) done;
      Gc.full_major ();
      let usage = Theory_loader.cache_usage authority in
      check "each owning cache stays bounded" (usage.hot <= 64 && usage.proposals <= 64 && usage.failures <= 64);
      let current = load "Keep0" in
      let theorem = List.hd (Theory.fact current.theory (id "Keep0.value.def")).theorems in
      check "a live copied context retains its actual declarations"
        (Kernel.Signature.admits (Theory.signature pinned) theorem));

  run "memory pressure sheds the warm theories of an authority" (fun () ->
      let read name =
        let name = Theory_name.to_string name in
        if String.starts_with ~prefix:"Warm" name then Ok (source name 1 ("theory " ^ name ^ " where def value : prop where value = ⊤"))
        else Error "missing" in
      let authority = Theory_loader.authority base in
      for index = 1 to 24 do
        ignore (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name ("Warm" ^ string_of_int index)) |> success)
      done;
      let before = (Theory_loader.cache_usage authority).hot in
      let physical = 1_000_000_000_000 in
      let restore () = Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0) in
      Fun.protect ~finally:restore (fun () ->
          Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> physical / 2) ~available:(fun () -> 0);
          Runtime_memory.relieve ());
      let after = (Theory_loader.cache_usage authority).hot in
      check (Printf.sprintf "a quarter of the warm theories went (%d, then %d)" before after) (before > 0 && after < before));
  run "theory discovery observes cancellation before converting a radix literal" (fun () ->
      let document = source "Root" 1 ("theory Root where\ndef value : nat where value = 0x" ^ String.make 8000 'F' ^ "\n") in
      let before = Gc.allocated_bytes () in
      let reading = ref false and at_poll = ref None in
      let read name =
        if Theory_name.to_string name = "Root" then (reading := true; Ok document) else Error "missing" in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          if !reading then at_poll := Some (Gc.allocated_bytes () -. before);
          !reading)} in
      let interrupted = try ignore (Theory_loader.load ~jobs:1 ~control (Theory_loader.create base) ~read (theory_name "Root")); false
        with Search_control.Cancelled -> true in
      check "cancellation reaches theory source lexing before conversion"
        (interrupted && match !at_poll with Some allocated -> allocated < 80000. | None -> false));

  run "malformed theory links remain located documentation warnings" (fun () ->
      let root = source "Root" 1
          "/// See [`theory@bad-name`] and [`theory@Elsewhere.Target`].\ntheory Root where\n" in
      let target = source "Elsewhere.Target" 1 "theory Elsewhere.Target where\n" in
      let read name = match Theory_name.to_string name with
        | "Root" -> Ok root
        | "Elsewhere.Target" -> Ok target
        | _ -> Error "missing" in
      let _, entry = success (Theory_loader.load (Theory_loader.create base) ~read (theory_name "Root")) in
      let warnings = (Option.get (Theory_loader.checked entry)).warnings in
      check "the invalid name produces one documentation warning"
        (match warnings with
         | [warning] -> warning.Diagnostic.code = Diagnostic.Documentation_link
                        && Source.slice warning.primary = "`theory@bad-name`"
         | _ -> false);
      let entity = {Documentation.kind = Theory; name = id "Root"} in
      let references = Documentation.references (Option.get (Theory.documentation entry.theory entity)) in
      check "the valid sibling link still resolves"
        (List.exists (fun (reference : Documentation.reference) ->
           reference.target = Some {kind = Theory; name = id "Elsewhere.Target"}) references);
      let failing_read name = match Theory_name.to_string name with
        | "Root" -> Ok root
        | "Elsewhere.Target" -> failwith "navigation reader failed"
        | _ -> Error "missing" in
      check "a reader failure is not mistaken for an invalid name"
        (match Theory_loader.load (Theory_loader.create base) ~read:failing_read (theory_name "Root") with
         | _ -> false | exception Failure message -> message = "navigation reader failed"));
  run "the recovered theory's navigation stops at the lexical error" (fun () ->
      let root = source "Root" 1
          "/// See [`theory@Elsewhere.Before`].\ntheory Root where\n/* unfinished\n/// See [`theory@Elsewhere.After`].\n" in
      let recovered = ref None in
      let parsed = Theory_syntax.parse ~on_failure:(fun document -> recovered := Some document) root in
      check "the prefix keeps its link and the unfinished comment contributes none"
        (match parsed, !recovered with
         | Error _, Some document -> document.theory_links = ["Elsewhere.Before"]
         | (Ok _ | Error _), _ -> false));

  run "explicit theory navigation is source-backed and refreshed independently of proofs" (fun () ->
      let root = source "Root" 1
          "/// See [`theory@Elsewhere.Target`] and [`theory@Missing.Target`].\ntheory Root where\n/// Identity.\nlemma identity: shows x = x by (intro; refl)\n" in
      let target = ref (Some (source "Elsewhere.Target" 1
          "theory Elsewhere.Target where import Root\n")) in
      let read name = match Theory_name.to_string name with
        | "Root" -> Ok root
        | "Elsewhere.Target" -> Option.to_result ~none:"missing" !target
        | _ -> Error "missing" in
      let warnings entry = (Option.get (Theory_loader.checked entry)).warnings in
      let cache, first = success (Theory_loader.load (Theory_loader.create base) ~read (theory_name "Root")) in
      check_eq "only the unknown target is warned about" ~show:string_of_int 1 (List.length (warnings first));
      check "navigation imports no theory, even when its source imports the caller"
        (not (List.exists (fun (name, _) -> Theory_name.to_string name = "Elsewhere.Target") (Theory_loader.entries cache)));
      let entity = {Documentation.kind = Theory; name = id "Root"} in
      let references entry = Documentation.references (Option.get (Theory.documentation entry.Theory_loader.theory entity)) in
      check "the existing theory is linked" (List.exists (fun (reference : Documentation.reference) ->
          reference.target = Some {kind = Theory; name = id "Elsewhere.Target"}) (references first));
      let cache, same = success (Theory_loader.load cache ~read (theory_name "Root")) in
      check "unchanged links preserve snapshot identity" (same.theory == first.theory);
      target := None;
      let cache, removed = success (Theory_loader.load cache ~read (theory_name "Root")) in
      check_eq "removing a navigation target refreshes a cached document" ~show:string_of_int 2 (List.length (warnings removed));
      let theorem entry = List.find_map (fun (result : Theory_document.result) -> result.theorem)
          (Option.get (Theory_loader.checked entry)).results |> Option.get in
      check "refresh preserves the checked proof" (theorem first == theorem removed);
      target := Some (source "Elsewhere.Target" 2 "theory Wrong.Name where");
      let cache, wrong = success (Theory_loader.load cache ~read (theory_name "Root")) in
      check_eq "a mismatched header is not a target" ~show:string_of_int 2 (List.length (warnings wrong));
      target := Some (source "Elsewhere.Target" 3 "theory Elsewhere.Target where");
      let _, restored = success (Theory_loader.load cache ~read (theory_name "Root")) in
      check_eq "restoring a target clears its warning" ~show:string_of_int 1 (List.length (warnings restored)));
  run "dependency reuse, invalidation and canonical traversal" (fun () ->
      let files = ref [
          "A", source "A" 1 "theory A where def identity : α → α where identity x = x ";
          "B", source "B" 1 "theory B where data flag = Off | On nat ";
          "Root", source "Root" 1 "theory Root where import B import A  lemma (at grade I) refl: shows x = x by (intro; refl) ";
        ] in
      let order = ref [] in
      let read name =
        let key = Theory_name.to_string name in
        order := key :: !order;
        match List.assoc_opt key !files with Some source -> Ok source | None -> Error "missing" in
      (* Several jobs read sources as exploration meets them; one reads them
         in the walk's own order. *)
      let cache, first = success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (theory_name "Root")) in
      (* Without a prelude among the files, asking for one is all it costs. *)
      check "imports loaded in canonical order"
        (List.filter (fun name -> name <> "Prelude.Prelude") (List.rev !order) = ["Root"; "A"; "B"]);
      let cache, again = success (Theory_loader.load cache ~read (theory_name "Root")) in
      check "unchanged theorem objects retained" (first.theory == again.theory);
      files := ("Root", source "Root" 2
          "theory Root where import A import B  lemma (at grade I) refl: shows x = x by (intro; refl) lemma truth: shows ⊤ by truth ")
        :: List.remove_assoc "Root" !files;
      let cache, appended = success (Theory_loader.load cache ~read (theory_name "Root")) in
      check "root edits and import permutations retain a checked prefix"
        ((Option.get (Theory_loader.checked appended)).reused = 1);
      check "prefix theorem retains its kernel identity"
        (List.hd (Theory.fact first.theory (id "Root.refl")).theorems
         == List.hd (Theory.fact appended.theory (id "Root.refl")).theorems);
      files := ("A", source "A" 2 "theory A where def identity : α → α where identity x = x lemma (at grade I) true: shows ⊤ by truth ")
        :: List.remove_assoc "A" !files;
      let _, changed = success (Theory_loader.load cache ~read (theory_name "Root")) in
      check "ancestor edit invalidates descendant" (changed.theory != first.theory);
      check "ancestor edits prohibit command reuse" ((Option.get (Theory_loader.checked changed)).reused = 0);
      check "unaffected sibling retained" (List.assoc (theory_name "B") changed.dependencies == List.assoc (theory_name "B") first.dependencies);
      check "new ancestor fact visible" ((Theory.fact changed.theory (id "A.true")).theorems <> []));

  run "an import whose interface a recheck leaves unchanged is not checked again in its importers" (fun () ->
      let lower version body = source "Lower" version ("theory Lower where\n" ^ body) in
      let original = "def twice : prop → prop where twice p = p ∧ p\n\
                      lemma twice_true: shows twice ⊤\nproof -\n  show ?thesis by (simp add: twice.def)\nqed\n\
                      declare twice.def [simp]\n" in
      let files = ref [
          "Lower", lower 1 original;
          "Middle", source "Middle" 1 "theory Middle where\nimport Lower\nlemma used: shows Lower.twice ⊤ by (rule Lower.twice_true)\n";
          "Root", source "Root" 1 "theory Root where\nimport Middle\nimport Lower\nlemma again: shows Lower.twice ⊤ by (rule Middle.used)\n"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) !files with
        | Some source -> Ok source | None -> Error "missing" in
      let entry cache name = List.assoc (theory_name name) (Theory_loader.entries cache) in
      let digests cache =
        let named = Hashtbl.create 8 in
        List.iter (fun (theory, entry) -> Option.iter (fun (checked : Theory_document.checked) ->
            Hashtbl.replace named (Source.identity checked.document.source) theory) (Theory_loader.checked entry))
          (Theory_loader.entries cache);
        List.map (fun name -> Theory_interface.digest ~imported:(fun source -> Hashtbl.find_opt named (Source.identity source))
                     (Option.get (Theory_loader.checked (entry cache name)))) ["Middle"; "Root"] in
      let cache, _ = success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (theory_name "Root")) in
      let edit version body =
        files := ("Lower", lower version body) :: List.remove_assoc "Lower" !files;
        fst (success (Theory_loader.load ~jobs:1 cache ~read (theory_name "Root"))) in
      let kept edited name = (entry edited name).theory == (entry cache name).theory in
      List.iteri (fun index (what, body) ->
          let edited = edit (index + 2) body in
          check ("the edited import has its new document after " ^ what)
            (Source.version (Option.get (Theory_loader.checked (entry edited "Lower"))).document.source = index + 2);
          check ("but its importers join the theory they joined before, after " ^ what)
            (kept edited "Lower" && kept edited "Middle" && kept edited "Root");
          (* The importers kept give what a cold check of the edited sources gives. *)
          let cold, _ = success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (theory_name "Root")) in
          check ("and what a cold check gives, after " ^ what) (digests edited = digests cold && List.for_all Option.is_some (digests cold));
          (* What importers hold lies in the source the published theory was
             checked from; a client is shown it where the new check has it. *)
          let origin theory = List.hd (Theory.fact theory (id "Lower.twice_true")).origins in
          let held = origin (entry edited "Lower").theory
          and current = origin (Option.get (Theory_loader.checked (entry edited "Lower"))).theory in
          let shown = Source_forwarding.forward held in
          check ("a held range is shown where the new check has it, after " ^ what)
            (held.source != current.source && shown.source == current.source
             && shown.start = current.start && shown.stop = current.stop);
          let line json = Graded_wire.Json.(as_integer (member "line" (member "start" (member "range" json)))) in
          check ("and a client is given its line there, after " ^ what)
            (line (Graded_editor.Lsp_json.location held) = (Source.position current.source current.start).line))
        ["another proof of a lemma", "def twice : prop → prop where twice p = p ∧ p\n\
                                      lemma twice_true: shows twice ⊤\nproof -\n  show ?thesis by (simp only: twice.def; split; truth)\nqed\n\
                                      declare twice.def [simp]\n";
         "blank lines moving every command", "\n\n" ^ original];
      List.iteri (fun index (what, body) ->
          let edited = edit (index + 10) body in
          check ("importers are checked again after " ^ what) (not (kept edited "Middle") && not (kept edited "Root")))
        ["a simplification rule withdrawn", "def twice : prop → prop where twice p = p ∧ p\n\
                                             lemma twice_true: shows twice ⊤\nproof -\n  show ?thesis by (simp add: twice.def)\nqed\n";
         "a lemma added", original ^ "lemma extra: shows ⊤ by truth\n"]);
  run "automation invalidation crosses an unchanged imports-only intermediate" (fun () ->
      let text attribute = "theory A where def f : prop → prop where f p = p declare f.def [" ^ attribute ^ "] " in
      let a = ref (source "A" 1 (text "simp")) in
      let read name = match Theory_name.to_string name with
        | "A" -> Ok !a
        | "B" -> Ok (source "B" 1 "theory B where import A public ")
        | "C" -> Ok (source "C" 1 "theory C where import B lemma computed: shows A.f p = p by simp ")
        | _ -> Error "missing" in
      let cache, _ = success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (theory_name "C")) in
      let before = List.assoc (theory_name "B") (Theory_loader.entries cache) in
      a := source "A" 2 (text "algebra");
      let cache, after = success (Theory_loader.load ~jobs:1 cache ~read (theory_name "B")) in
      check "the intermediate keeps its source text and actual nominal declarations"
        ((Source.text (Option.get (Theory_loader.checked before)).document.source =
          Source.text (Option.get (Theory_loader.checked after)).document.source)
         && Kernel.Signature.same_declarations (Theory.signature before.theory) (Theory.signature after.theory));
      check "the descendant observes removal of its transitive simplification rule"
        (Result.is_error (Theory_loader.load ~jobs:1 cache ~read (theory_name "C"))));

  run "version relocation compares a layered import DAG without expanding its paths" (fun () ->
      let layer index side = Printf.sprintf "Layer%d%s" index side in
      let sources = List.concat_map (fun index ->
          List.map (fun side ->
              let name = layer index side in
              let imports = if index = 0 then "" else
                  " import " ^ layer (index - 1) "Left" ^ " import " ^ layer (index - 1) "Right" in
              name, "theory " ^ name ^ " where" ^ imports ^ " data marker = Marker nat ")
            ["Left"; "Right"]) (List.init 27 Fun.id) in
      let version = ref 0 in
      let read name = match List.assoc_opt (Theory_name.to_string name) sources with
        | Some text -> Ok (source (Theory_name.to_string name) !version text)
        | None -> Error "missing" in
      let root = theory_name (layer 26 "Left") in
      let cache, before = success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read root) in
      version := 1;
      (* A missing comparison memo revisits exponentially many paths. Counting
         polls bounds that work independently of the machine and its load. *)
      let polls = ref 0 in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          incr polls; !polls > 100_000)} in
      let relocated = match Theory_loader.load ~jobs:1 ~control cache ~read root with
        | Ok result -> Some result
        | Error _ -> None
        | exception Search_control.Cancelled -> None in
      check "metadata-only relocation stays within the bounded comparison work"
        (Option.is_some relocated);
      Option.iter (fun (relocated, (after : Theory_loader.entry)) ->
          check "every actual nominal declaration survives the graph relocation"
            (Kernel.Signature.same_declarations (Theory.signature before.theory) (Theory.signature after.theory));
          check "the root moves to the current version"
            (match Theory_loader.checked after with Some checked -> Source.version checked.document.source = 1 | None -> false);
          check "imports of unchanged text are reused as checked, at any revision"
            (List.for_all (fun (name, (entry : Theory_loader.entry)) ->
                 Theory_name.to_string name = Theory_name.to_string root
                 || List.exists (fun (_, (previous : Theory_loader.entry)) -> previous == entry) (Theory_loader.entries cache))
                (Theory_loader.entries relocated))) relocated);

  run "cycles, header mismatches and failed dependencies" (fun () ->
      let rejected code files =
        let read name = match List.assoc_opt (Theory_name.to_string name) files with
          | Some source -> Ok source | None -> Error "missing" in
        match Theory_loader.load (Theory_loader.create base) ~read (theory_name "A") with
        | Error diagnostic -> (Diagnostic.code_name diagnostic.code) = code
        | Ok _ -> false in
      check "cycle rejected" (rejected "import.cycle" [
          "A", source "A" 1 "theory A where import B  ";
          "B", source "B" 1 "theory B where import A  "]);
      check "header name checked" (rejected "import.name" ["A", source "A" 1 "theory Wrong where "]);
      check "failed ancestor blocks descendants" (rejected "proof.incomplete" [
          "A", source "A" 1 "theory A where import B  lemma downstream: shows ⊤ by truth ";
          "B", source "B" 1 "theory B where lemma impossible: shows ⊥ by try assumption "]));
  run "theory-count limits are explicit and count distinct theories" (fun () ->
      let files = [
        "Root", source "Root" 1 "theory Root where import Left import Right ";
        "Left", source "Left" 1 "theory Left where import Common ";
        "Right", source "Right" 1 "theory Right where import Common ";
        "Common", source "Common" 1 "theory Common where "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source
        | None -> Error "missing" in
      ignore (success (Theory_loader.load ~jobs:1 ~max_theories:4
        (Theory_loader.create base) ~read (theory_name "Root")));
      check "a shared diamond contributes each theory once" (match
          Theory_loader.load ~jobs:1 ~max_theories:3
            (Theory_loader.create base) ~read (theory_name "Root") with
        | Error diagnostic ->
            (Diagnostic.code_name diagnostic.code) = "import.resource" &&
              diagnostic.message = "theory import count 4 exceeds limit 3"
        | Ok _ -> false));
  run "default discovery has no theory-count ceiling" (fun () ->
      let leaves = List.init 4096 (Printf.sprintf "Leaf%04d") in
      let root = source "Root" 1
          ("theory Root where " ^
            String.concat "" (List.map (fun name -> "import " ^ name ^ " ") leaves) ^
            "import ZMissing ") in
      let read name =
        let name = Theory_name.to_string name in
        if name = "Root" then Ok root
        else if String.starts_with ~prefix:"Leaf" name then
          Ok (source name 1 ("theory " ^ name ^ " where "))
        else Error "deliberately absent" in
      check "discovery reaches the missing source beyond the former ceiling" (match
          Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (theory_name "Root") with
        | Error diagnostic ->
            (Diagnostic.code_name diagnostic.code) = "import.source" && contains diagnostic.message "ZMissing"
        | Ok _ -> false));
  run "parallel discovery decides every rejection as the sequential walk does" (fun () ->
      (* A wide closure, read and parsed on several domains, in which a
         rejection is planted where the sequential walk, in name order, meets
         it after others it could have met first. *)
      let leaves = List.init 48 (Printf.sprintf "Leaf%02d") in
      let wide extra = ("Root", "theory Root where " ^ String.concat "" (List.map (fun name -> "import " ^ name ^ " ") (leaves @ extra)))
        :: List.map (fun name -> name, "theory " ^ name ^ " where import Common ") leaves
        @ ["Common", "theory Common where "] in
      let fixtures = [
        "a cycle beneath a wide fan", wide ["ZLoop"] @ ["ZLoop", "theory ZLoop where import ZBack "; "ZBack", "theory ZBack where import ZLoop "];
        "a missing import after a cycle in name order", wide ["MCycle"; "NMissing"]
          @ ["MCycle", "theory MCycle where import MCycle "; "NMissing", "theory NMissing where import Absent "];
        "a header naming another theory", wide ["Named"] @ ["Named", "theory Other where "];
        "a malformed import", wide ["Broken"] @ ["Broken", "theory Broken where lemma : shows by "];
        "a malformed root", ["Root", "theory Root where import Common lemma : shows by "; "Common", "theory Common where "];
        "a source of the built-in base's name", (let reserved = Theory_name.to_string (Theory.name base) in
                                                  wide [reserved] @ [reserved, "theory " ^ reserved ^ " where "]);
        "a theory-count bound", wide [];
      ] in
      let show = function
        | Ok (_, (entry : Theory_loader.entry)) -> "loaded " ^ Theory_name.to_string (Theory.name entry.theory)
        | Error (diagnostic : Diagnostic.t) ->
            Printf.sprintf "%s at %s %d-%d: %s" (Diagnostic.code_name diagnostic.code) (Source.uri diagnostic.primary.source)
              diagnostic.primary.start diagnostic.primary.stop diagnostic.message in
      List.iter (fun (label, files) ->
          let files = List.map (fun (name, text) -> name, source name 1 text) files in
          let read name = match List.assoc_opt (Theory_name.to_string name) files with
            | Some source -> Ok source | None -> Error "missing" in
          let max_theories = if label = "a theory-count bound" then Some 30 else None in
          let load ?concurrent_reads jobs =
            show (Theory_loader.load ~jobs ?max_theories ?concurrent_reads (Theory_loader.create base) ~read (theory_name "Root")) in
          let sequential = load 1 in
          check (label ^ " is rejected") (not (String.starts_with ~prefix:"loaded" sequential));
          check_eq (label ^ ": parallel discovery agrees") ~show:Fun.id sequential (load 4);
          check_eq (label ^ ": concurrent reads agree") ~show:Fun.id sequential (load ~concurrent_reads:true 4))
        fixtures);
  run "parallel discovery finds the sequential closure in canonical order" (fun () ->
      let random = random_state [|20261105|] in
      let names = List.init 160 (Printf.sprintf "T%03d") in
      (* Each theory imports a few of those before it, so the graph is a deep
         and wide DAG with shared ancestors. *)
      let files = List.mapi (fun index name ->
          let imports = if index = 0 then [] else
              List.sort_uniq compare (List.init (Random.State.int random 4) (fun _ ->
                  List.nth names (Random.State.int random index))) in
          name, source name 1 ("theory " ^ name ^ " where " ^ String.concat "" (List.map (fun name -> "import " ^ name ^ " ") imports))) names in
      let files = ("Root", source "Root" 1 ("theory Root where "
                                             ^ String.concat "" (List.map (fun name -> "import " ^ name ^ " ") names))) :: files in
      let reads = Atomic.make 0 in
      let read name = Atomic.incr reads; match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      (* Discovery's progress, and whether each report preceded the closure's. *)
      let discovered = ref [] and closed = Atomic.make false and lock = Mutex.create () in
      let on_activity : Theory_loader.activity -> unit = function
        | Discovering {read; found; _} ->
            Mutex.protect lock (fun () -> discovered := (read, found, Atomic.get closed) :: !discovered)
        | Closure _ -> Atomic.set closed true
        | _ -> () in
      let closure jobs =
        Atomic.set reads 0;
        Mutex.protect lock (fun () -> discovered := []);
        Atomic.set closed false;
        let _, closure = success (Theory_loader.check ~jobs ~concurrent_reads:true ~on_activity (Theory_loader.create base) ~read (theory_name "Root")) in
        List.map (fun (name, status) -> Theory_name.to_string name ^ (match status with Theory_loader.Passed -> "" | _ -> "!")) closure in
      let sequential = closure 1 and sequential_reads = Atomic.get reads in
      check_eq "every theory is found" ~show:string_of_int (List.length files) (List.length sequential);
      check "the sequential walk reports no parallel discovery" (!discovered = []);
      List.iter (fun attempt ->
          check_eq (Printf.sprintf "attempt %d finds the same closure in the same order" attempt)
            ~show:(String.concat " ") sequential (closure 6);
          check_eq (Printf.sprintf "attempt %d reads each source once" attempt) ~show:string_of_int sequential_reads (Atomic.get reads);
          let reports = List.rev !discovered in
          let rec growing = function
            | (read, found, _) :: ((later_read, later_found, _) :: _ as rest) ->
                read <= later_read && found <= later_found && (read, found) <> (later_read, later_found) && growing rest
            | _ -> true in
          check (Printf.sprintf "attempt %d reports discovery growing, before the closure, never read beyond found" attempt)
            (reports <> [] && growing reports
             && List.for_all (fun (read, found, closed) -> not closed && 0 < read && read <= found) reports);
          check_eq (Printf.sprintf "attempt %d last reports every theory found and read" attempt)
            ~show:(fun (read, found) -> Printf.sprintf "%d of %d" read found) (List.length files, List.length files)
            (let read, found, _ = List.nth reports (List.length reports - 1) in read, found))
        [1; 2; 3]);
  run "request controls cancel lemmas but never limit their steps" (fun () ->
      let document = source "A" 1
          "theory A where lemma first: shows ⊤ by truth lemma second: shows ⊤ by truth " in
      let read name = if Theory_name.to_string name = "A" then Ok document else Error "missing" in
      let cache = Theory_loader.create base in
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      let _, entry = success (Theory_loader.load ~control cache ~read (theory_name "A")) in
      check "a one-step request still checks every lemma" ((Theory.fact entry.theory (id "A.second")).theorems <> []);
      check "theory checking is not charged to the request" (Search_control.used control = 0);
      let stopped = ref false in
      let control = Search_control.start {Search_control.default with
          cancelled = (fun () -> !stopped);
          trace = Some (fun event -> if event.Search_control.engine = "iprover" then stopped := true)} in
      let read name = if Theory_name.to_string name <> "A" then Error "missing" else Ok (source "A" 2
          "theory A where lemma first: shows p ⇒ p by iprover lemma second: shows ⊤ by truth ") in
      check "cancellation inside automation prevents later lemmas" (match Theory_loader.load ~control cache ~read (theory_name "A") with
          | _ -> false
          | exception Search_control.Cancelled -> true));
  run "each theory is checked under its own allowance" (fun () ->
      let lemmas name = String.concat "" (List.init 3 (fun i ->
          Printf.sprintf "lemma %s_%d: shows (p ∧ q ⇒ q ∧ p) ∧ (p ∨ q ⇒ q ∨ p) by (auto) " name i)) in
      let files = [
        "A", source "A" 1 ("theory A where " ^ lemmas "a");
        "B", source "B" 1 ("theory B where import A  " ^ lemmas "b");
        "Root", source "Root" 1 ("theory Root where import B  " ^ lemmas "root")] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let load ?control cache name =
        let steps = ref [] in
        let cache, _ = success (Theory_loader.load ?control ~on_steps:(fun n -> steps := n :: !steps) cache ~read (theory_name name)) in
        cache, List.rev !steps in
      let _, alone = load (Theory_loader.create base) "A" in
      let _, cold = load (Theory_loader.create base) "Root" in
      let total = List.fold_left (+) 0 cold in
      check "every theory needs search" (List.for_all (fun n -> n > 0) cold && List.length cold = 3);
      check "a theory costs what it costs when loaded alone" (List.hd cold = List.hd alone);
      (* A request budget smaller than one theory's needs affects nothing. *)
      let control = Search_control.start {Search_control.default with max_steps = List.hd alone - 1} in
      let _, small = load ~control (Theory_loader.create base) "Root" in
      check "a small request budget neither fails nor changes the checks" (small = cold && total > List.hd alone);
      check "the request is not charged" (Search_control.used control = 0);
      let warm, _ = load (Theory_loader.create base) "B" in
      let _, partial = load ~control warm "Root" in
      check "warm ancestors are reused and the rest checked as before" (partial = [0; 0; List.nth cold 2]));
  run "a root's prelude is imported and opened implicitly" (fun () ->
      let files = [
        "Prelude.Prelude", source "Prelude.Prelude" 1 "theory Prelude.Prelude where import Prelude.Flag public ";
        "Prelude.Flag", source "Prelude.Flag" 1 "theory Prelude.Flag where data flag = Off | On nat ";
        "Local", source "Local" 1 "theory Local where data flag = Up | Down nat ";
        "A", source "A" 1 "theory A where lemma off: shows Off = Off by refl ";
        "B", source "B" 1 "theory B where open import Local  lemma up: shows (Up : flag) = Up by refl ";
      ] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let _, entry = success (Theory_loader.load (Theory_loader.create base) ~read (theory_name "A")) in
      check "the prelude is a dependency without an import"
        (List.exists (fun (name, _) -> Theory_name.to_string name = "Prelude.Prelude") entry.dependencies);
      check "its names resolve unqualified" (Option.is_some (Theory.find_fact entry.theory (id "A.off")));
      let _, entry = success (Theory_loader.load (Theory_loader.create base) ~read (theory_name "B")) in
      check "an explicit open shadows the prelude" (Option.is_some (Theory.find_fact entry.theory (id "B.up")));
      let _, entry = success (Theory_loader.load (Theory_loader.create base) ~read (theory_name "Prelude.Flag")) in
      check "the prelude's own theories do not import it" (entry.dependencies = []));
  run "the base theory name is reserved" (fun () ->
      let load files name =
        let read name = match List.assoc_opt (Theory_name.to_string name) files with
          | Some source -> Ok source | None -> Error "missing" in
        Theory_loader.load (Theory_loader.create base) ~read (theory_name name) in
      let rejected label expected = function
        | Error (diagnostic : Diagnostic.t) ->
            check_eq (label ^ " code") ~show:Fun.id "import.reserved" (Diagnostic.code_name diagnostic.code);
            check_eq (label ^ " message") ~show:Fun.id expected diagnostic.message
        | Ok _ -> check (label ^ " (accepted)") false in
      let user = ["Foundation", source "Foundation" 1 "theory Foundation where lemma wrong: shows ⊥ by truth "] in
      rejected "checking Foundation from source"
        "Foundation is the built-in base theory and cannot be checked from source" (load user "Foundation");
      rejected "checking Foundation without a file"
        "Foundation is the built-in base theory and cannot be checked from source" (load [] "Foundation");
      rejected "a user Foundation.grd shadowing the base"
        "theory name Foundation is reserved for the built-in base theory, but a source theory file:///Foundation.grd uses it; rename that theory"
        (load (("A", source "A" 1 "theory A where import Foundation  ") :: user) "A");
      let _, entry = success (load ["A", source "A" 1 "theory A where import Foundation  lemma t: shows ⊤ by truth "] "A") in
      check "the built-in base still imports" (Option.is_some (Theory.find_fact entry.theory (id "A.t"))));
  run "shared authority retains checked ancestors across failure and private proposals" (fun () ->
      let files = [
        "A", source "A" 1 "theory A where data flag = Off | On nat ";
        "Broken", source "Broken" 1 "theory Broken where import A  data local = Here nat lemma false: shows ⊥ proof - qed ";
        "Other", source "Other" 1 "theory Other where ";
      ] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with Some source -> Ok source | None -> Error "missing" in
      let authority = Theory_loader.authority base in
      let captured = ref None in
      ignore (Theory_loader.shared_load ~on_failure:(fun prefix -> captured := Some prefix) authority ~read (theory_name "Broken"));
      let prefix = Option.get !captured in
      ignore (Theory_loader.shared_load ~on_failure:(fun prefix -> captured := Some prefix) authority ~read (theory_name "Broken"));
      let repeated = Option.get !captured in
      check "unfinished document captures retain their own nominal declarations"
        (Kernel.alpha_equal (Theory.parse_term prefix.theory "Broken.Here") (Theory.parse_term repeated.theory "Broken.Here"));
      let _, ancestor = success (Theory_loader.shared_load authority ~read (theory_name "A")) in
      let old_flag = Theory.parse_term prefix.theory "A.Off" in
      let new_flag = Theory.parse_term ancestor.theory "A.Off" in
      check "failed descendants do not recreate checked ancestors" (Kernel.alpha_equal old_flag new_flag);
      ignore (success (Theory_loader.shared_load authority ~read (theory_name "Other")));
      let _, again = success (Theory_loader.shared_load authority ~read (theory_name "A")) in
      check "unrelated closure retains warm nominal identity" (again.theory == ancestor.theory);
      let proposal name = if Theory_name.to_string name = "A" then Ok (source "A" 2 "theory A where data flag = Off | On | Maybe nat ") else read name in
      ignore (success (Theory_loader.shared_load ~publish:false authority ~read:proposal (theory_name "A")));
      let _, restored = success (Theory_loader.shared_load authority ~read (theory_name "A")) in
      check "a private proposal does not evict the real version" (restored.theory == ancestor.theory);
      ignore (Theory_loader.shared_load ~on_failure:(fun prefix -> captured := Some prefix) authority ~read:proposal (theory_name "Broken"));
      check "a changed dependency invalidates failed observations"
        (not (Kernel.alpha_equal (Theory.parse_term prefix.theory "Broken.Here")
            (Theory.parse_term (Option.get !captured).theory "Broken.Here"))));
  run "private ancestor proposals preserve pinned import identities" (fun () ->
      let a = source "A" 1 "theory A where data flag = Off | On nat " in
      let read name = match Theory_name.to_string name with
        | "A" -> Ok a
        | "B" -> Ok (source "B" 1 "theory B where open import A def chosen : flag where chosen = Off ")
        | "C" -> Ok (source "C" 1 "theory C where import B ")
        | _ -> Error "missing" in
      let authority = Theory_loader.authority base in
      let load name =
        let outcomes = success (Theory_loader.shared_check ~jobs:1 ~proposals:[] authority ~read [theory_name name]) in
        success (Result.map_error fst (List.assoc (theory_name name) outcomes)) in
      let before = load "B" in
      let pinned = load "C" in
      let proposed name = match Theory_name.to_string name with
        | "A" -> Ok (source "A" 0 (Source.text a))
        | "B" -> Ok (source "B" 2 (Source.text (Result.get_ok (read name)) ^ "lemma identity: shows p ⇒ p by iprover "))
        | _ -> read name in
      let checked = success (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "B"] authority ~read:proposed [theory_name "B"]) in
      ignore (success (Result.map_error fst (List.assoc (theory_name "B") checked)));
      let current = load "B" in
      check "an editor revision round trip preserves the original checked descendant"
        (current.theory == before.theory);
      check "the proposal's extra fact remains private"
        (Option.is_none (Theory.find_fact current.theory (id "B.identity")));
      ignore (Theory.join pinned.theory [current.theory]));
  run "proposal imports retain their theory under memory pressure without retaining cold command results" (fun () ->
      let files = [
        "Warm", source "Warm" 1 "theory Warm where def warm : prop where warm = ⊤ ";
        "Cold", source "Cold" 1 "theory Cold where def cold : prop where cold = ⊤ ";
        "Proposal", source "Proposal" 1
          "theory Proposal where open import Cold open import Warm def both : prop where both = cold ∧ warm ";
      ] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some file -> Ok file
        | None -> Error "missing" in
      let authority = Theory_loader.authority base in
      let load name = snd (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name name))) in
      let warm = load "Warm" in
      let name = theory_name "Proposal" in
      let use_host physical available =
        Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> 0) ~available:(fun () -> available) in
      let outcomes = Fun.protect ~finally:(fun () -> use_host 0 0) (fun () ->
          use_host (1024 * 1024 * 1024 * 32) (1024 * 1024 * 1024);
          success (Theory_loader.shared_check ~jobs:1 ~proposals:[name] authority ~read [name])) in
      let proposed = success (Result.map_error fst (List.assoc name outcomes)) in
      check "the edited root keeps the results needed for its receipt"
        ((Option.get (Theory_loader.checked proposed)).results <> []);
      let usage = Theory_loader.cache_usage authority in
      check "only the previously requested import retains command results"
        (usage.canonical = 2 && usage.with_results = 1);
      check "the proposal does not evict the warm import's existing results" (load "Warm" == warm);
      let cold = load "Cold" in
      check "requesting the cold import directly recovers its command results"
        ((Option.get (Theory_loader.checked cold)).results <> []));
  run "changed automation invalidates descendants with unchanged nominal declarations" (fun () ->
      let text attribute = "theory A where def f : prop → prop where f p = p declare f.def [" ^ attribute ^ "] " in
      let a = ref (source "A" 1 (text "simp")) in
      let read name = match Theory_name.to_string name with
        | "A" -> Ok !a
        | "B" -> Ok (source "B" 1 "theory B where open import A lemma computed: shows f p = p by simp ")
        | _ -> Error "missing" in
      let cache, _ = success (Theory_loader.load (Theory_loader.create base) ~read (theory_name "B")) in
      let before = List.assoc (theory_name "A") (Theory_loader.entries cache) in
      a := source "A" 2 (text "algebra");
      let cache, after = success (Theory_loader.load cache ~read (theory_name "A")) in
      check "the definition keeps its actual nominal identity"
        (Kernel.Signature.same_declarations (Theory.signature before.theory) (Theory.signature after.theory));
      check "a proof that needs the removed simplification rule is rechecked and fails"
        (Result.is_error (Theory_loader.load cache ~read (theory_name "B"))));
  run "one proposal check publishes only the unchanged closure" (fun () ->
      let files = [
        "A", source "A" 1 "theory A where data flag = Off | On nat ";
        "B", source "B" 1 "theory B where import A  lemma t: shows ⊤ by truth ";
        "Old", source "Old" 1 "theory Old where import A  lemma bad: shows ⊥ by truth ";
      ] in
      let proposals = [
        "P", source "P" 1 "theory P where import B ";
        "Q", source "Q" 1 "theory Q where import P import A ";
        "Old", source "Old" 2 "theory Old where import A  lemma fine: shows ⊤ by truth  lemma bad: shows ⊥ by truth ";
        "R", source "R" 1 "theory R where import Old ";
      ] in
      let reads = ref [] in
      let read name =
        let key = Theory_name.to_string name in
        reads := key :: !reads;
        match List.assoc_opt key proposals with
        | Some source -> Ok source
        | None -> match List.assoc_opt key files with Some source -> Ok source | None -> Error "missing" in
      let authority = Theory_loader.authority base in
      let names = List.map theory_name ["P"; "Q"; "Old"; "R"] in
      let outcomes = success (Theory_loader.shared_check ~proposals:names authority ~read names) in
      let outcome name = List.assoc name (List.map (fun (n, o) -> Theory_name.to_string n, o) outcomes) in
      check "every source is read once" (List.sort compare !reads = ["A"; "B"; "Old"; "P"; "Prelude.Prelude"; "Q"; "R"]);
      check "independent proposals check" (Result.is_ok (outcome "P") && Result.is_ok (outcome "Q"));
      let prefix_of name = match outcome name with Error (_, Some prefix) -> Some (Theory_name.to_string prefix.document.name) | _ -> None in
      check "a failed proposal reports its own prefix" (prefix_of "Old" = Some "Old");
      check "its dependant reports the same failure" (prefix_of "R" = Some "Old");
      let warm = ref 0 in
      let counting name = if Theory_name.to_string name = "B" then incr warm; read name in
      let _, b = success (Theory_loader.shared_load authority ~read:counting (theory_name "B")) in
      let _, again = success (Theory_loader.shared_load authority ~read:counting (theory_name "B")) in
      check "the unchanged closure was published" (b.theory == again.theory && !warm = 2);
      let loaded = List.map (fun (name, _) -> Theory_name.to_string name)
          (Theory_loader.entries (fst (success (Theory_loader.shared_load authority ~read (theory_name "B"))))) in
      check "proposals are never published" (not (List.exists (fun name -> List.mem name ["P"; "Q"; "R"]) loaded));
      let proposal_reused = match Theory_loader.shared_check ~proposals:[theory_name "P"] authority ~read [theory_name "P"] with
        | Ok [_, Ok _] -> true | _ -> false in
      check "a later proposal check reuses the warm closure" proposal_reused);
  run "private proposal checks overlap without competing publication" (fun () ->
      let authority = Theory_loader.authority base in
      let entered = Atomic.make 0 in
      let read name =
        let key = Theory_name.to_string name in
        if List.mem key ["A"; "B"] then
          Ok (source key 1 ("theory " ^ key ^ " where lemma identity: shows p ⇒ p by (intro; assumption) "))
        else Error "missing" in
      let backend control _ _ document =
        if List.mem (Theory_name.to_string document.Theory_syntax.name) ["A"; "B"] then (
          ignore (Atomic.fetch_and_add entered 1);
          let deadline = patient_deadline () in
          while Atomic.get entered < 2 do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "private proposal checks were serialized";
            Unix.sleepf 0.001
          done);
        Ok None in
      let prepare name =
        Theory_loader.shared_check ~jobs:1 ~backend:(Theory_document.backend backend) ~proposals:[theory_name name] authority ~read [theory_name name] in
      let first = Domain.spawn (fun () -> prepare "A") in
      let second = Domain.spawn (fun () -> prepare "B") in
      check "both private checks complete" (Result.is_ok (Domain.join first) && Result.is_ok (Domain.join second));
      let loaded = Theory_loader.entries (fst (success (Theory_loader.shared_load authority ~read (theory_name "A")))) in
      check "only an ordinary load publishes a proposal"
        (List.mem_assoc (theory_name "A") loaded && not (List.mem_assoc (theory_name "B") loaded)));
  run "overlapping checks share a common ancestor's check" (fun () ->
      let authority = Theory_loader.authority base in
      let files = [
        "Ancestor", source "Ancestor" 1 "theory Ancestor where lemma identity: shows p ⇒ p by iprover ";
        "Left", source "Left" 1 "theory Left where import Ancestor ";
        "Right", source "Right" 1 "theory Right where import Ancestor "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      (* The first check of the ancestor lasts until the second load awaits it. *)
      let checks = Atomic.make 0 and second = Atomic.make false in
      let backend control _ _ document =
        if Theory_name.to_string document.Theory_syntax.name = "Ancestor" then (
          ignore (Atomic.fetch_and_add checks 1);
          let deadline = patient_deadline () in
          while not (Atomic.get second) do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "the second load never awaited the ancestor";
            Unix.sleepf 0.001
          done);
        Ok None in
      let on_activity = function
        | Theory_loader.Awaiting (name, _) when Theory_name.to_string name = "Ancestor" -> Atomic.set second true
        | _ -> () in
      let left = Domain.spawn (fun () ->
          Theory_loader.shared_check ~jobs:1 ~backend:(Theory_document.backend backend) ~proposals:[] authority ~read [theory_name "Left"]) in
      let deadline = patient_deadline () in
      while Atomic.get checks = 0 do
        if Deadline.expired deadline then failwith "the first load never reached the ancestor";
        Unix.sleepf 0.001
      done;
      let right = Theory_loader.shared_check ~jobs:1 ~backend:(Theory_document.backend backend) ~on_activity ~proposals:[] authority ~read [theory_name "Right"] in
      let left = Domain.join left in
      check "both checks complete" (Result.is_ok left && Result.is_ok right);
      check "the ancestor is checked once" (Atomic.get checks = 1);
      let ancestor outcomes = match outcomes with
        | Ok [_, Ok (entry : Theory_loader.entry)] -> Some (List.assoc (theory_name "Ancestor") entry.dependencies)
        | _ -> None in
      check "both depend on one ancestor"
        (match ancestor left, ancestor right with Some a, Some b -> a == b | _ -> false));
  run "cold checks of a shared chain check each theory once and retain it" (fun () ->
      (* The first check finishes the chain C1, C2, C3, but publishes it
         only after Aslow, which precedes it in canonical order and lasts
         until released; the second, cold too, checks the chain meanwhile. *)
      let authority = Theory_loader.authority base in
      let files = [
        "Aslow", source "Aslow" 1 "theory Aslow where ";
        "C1", source "C1" 1 "theory C1 where lemma identity: shows p ⇒ p by iprover ";
        "C2", source "C2" 1 "theory C2 where import C1 ";
        "C3", source "C3" 1 "theory C3 where import C2 ";
        "First", source "First" 1 "theory First where import Aslow import C3 ";
        "Second", source "Second" 1 "theory Second where import C3 "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let chain = ["C1"; "C2"; "C3"] in
      let checks = List.map (fun name -> name, Atomic.make 0) chain in
      let released = Atomic.make false and finished = Atomic.make false in
      let wait control flag message =
        let deadline = patient_deadline () in
        while not (Atomic.get flag) do
          Option.iter Search_control.poll control;
          if Deadline.expired deadline then failwith message;
          Unix.sleepf 0.001
        done in
      let backend control _ _ document =
        (match Theory_name.to_string document.Theory_syntax.name with
         | "Aslow" -> wait (Some control) released "Aslow was never released"
         | name -> Option.iter Atomic.incr (List.assoc_opt name checks));
        Ok None in
      let on_activity = function
        | Theory_loader.Finished name when Theory_name.to_string name = "C3" -> Atomic.set finished true
        | _ -> () in
      let first = Domain.spawn (fun () ->
          Theory_loader.shared_check ~jobs:2 ~backend:(Theory_document.backend backend) ~on_activity ~proposals:[] authority ~read [theory_name "First"]) in
      let second = Fun.protect ~finally:(fun () -> Atomic.set released true) (fun () ->
          wait None finished "the first check never finished the chain";
          Theory_loader.shared_check ~jobs:1 ~backend:(Theory_document.backend backend) ~proposals:[] authority ~read [theory_name "Second"]) in
      let first = Domain.join first in
      check "both checks complete" (Result.is_ok first && Result.is_ok second);
      List.iter (fun (name, count) ->
          check_eq (name ^ " is checked once") ~show:string_of_int 1 (Atomic.get count)) checks;
      let top outcomes = match outcomes with
        | Ok [_, Ok (entry : Theory_loader.entry)] -> Some (List.assoc (theory_name "C3") entry.dependencies)
        | _ -> None in
      check "both depend on one C3" (match top first, top second with Some a, Some b -> a == b | _ -> false);
      let retained = List.filter_map (fun (observation : Theory_loader.observation) ->
          if Option.is_some observation.outcome then Some (Theory_name.to_string observation.name) else None)
          (Theory_loader.observations authority) in
      check ("everything checked is retained: " ^ String.concat ", " retained)
        (List.sort compare retained = ["Aslow"; "C1"; "C2"; "C3"; "First"; "Second"]);
      let steps = ref [] in
      ignore (success (Theory_loader.shared_check ~jobs:1 ~on_steps:(fun n -> steps := n :: !steps)
                         ~proposals:[] authority ~read [theory_name "First"; theory_name "Second"]));
      check "a later sequential check reuses every retained theory" (List.for_all (( = ) 0) !steps));
  run "cancelled preparations retain completed unchanged imports" (fun () ->
      let authority = Theory_loader.authority base in
      let files = [
        "Ancestor", source "Ancestor" 1 "theory Ancestor where data flag = Off | On nat lemma identity: shows p ⇒ p by iprover ";
        "Proposed", source "Proposed" 1 "theory Proposed where import Ancestor lemma identity: shows p ⇒ p by iprover "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let stopped = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !stopped)} in
      let on_activity = function
        | Theory_loader.Checking name when Theory_name.to_string name = "Proposed" -> stopped := true
        | _ -> () in
      check "the preparation was cancelled" (match
          Theory_loader.shared_check ~jobs:1 ~control ~on_activity ~proposals:[theory_name "Proposed"] authority ~read [theory_name "Proposed"] with
        | _ -> false
        | exception Search_control.Cancelled -> true);
      (* The ancestor was checked as an import, so it is kept as importers
         read it, which a load reading it so takes without checking it. *)
      let steps = ref [] in
      ignore (success (Theory_loader.shared_check ~jobs:1 ~on_steps:(fun n -> steps := n :: !steps) ~root_results:false
                         ~proposals:[] authority ~read [theory_name "Ancestor"]));
      check "the completed ancestor needs no replay" (!steps = [0]);
      check "cancellation does not publish the proposal"
        (not (List.exists (fun (observation : Theory_loader.observation) -> Theory_name.to_string observation.name = "Proposed")
                (Theory_loader.observations authority))));
  run "unrelated preparations retain their separate unchanged imports" (fun () ->
      let authority = Theory_loader.authority base in
      let entered = Atomic.make false and released = Atomic.make false in
      let files = [
        "Earlier", source "Earlier" 1 "theory Earlier where lemma identity: shows p ⇒ p by iprover ";
        "Later", source "Later" 1 "theory Later where lemma identity: shows p ⇒ p by iprover ";
        "P", source "P" 1 "theory P where import Earlier ";
        "Q", source "Q" 1 "theory Q where import Later "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let wait control predicate =
        let deadline = patient_deadline () in
        while not (predicate ()) do
          Search_control.poll control;
          if Deadline.expired deadline then failwith "concurrent preparation barrier expired";
          Unix.sleepf 0.001
        done in
      let backend control _ _ document =
        if Theory_name.to_string document.Theory_syntax.name = "Later" then (
          Atomic.set entered true;
          wait control (fun () -> Atomic.get released));
        Ok None in
      let later = Domain.spawn (fun () ->
          Theory_loader.shared_check ~jobs:1 ~backend:(Theory_document.backend backend) ~proposals:[theory_name "Q"] authority ~read [theory_name "Q"]) in
      Fun.protect ~finally:(fun () -> Atomic.set released true) (fun () ->
          wait (Search_control.start Search_control.default) (fun () -> Atomic.get entered);
          ignore (success (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "P"] authority ~read [theory_name "P"])));
      ignore (success (Domain.join later));
      let steps = ref [] in
      ignore (success (Theory_loader.shared_check ~jobs:1 ~on_steps:(fun n -> steps := n :: !steps) ~root_results:false
                         ~proposals:[] authority ~read [theory_name "Later"]));
      check "a competing proposal does not discard the later import" (!steps = [0]);
      let entries = List.map (fun (observation : Theory_loader.observation) -> observation.name, observation.outcome)
          (Theory_loader.observations authority) in
      check "both unrelated imports remain canonical"
        (List.mem_assoc (theory_name "Earlier") entries && List.mem_assoc (theory_name "Later") entries);
      check "both proposals remain private"
        (not (List.mem_assoc (theory_name "P") entries) && not (List.mem_assoc (theory_name "Q") entries)));
  run "private import retention cannot replace a newer canonical dependency" (fun () ->
      let authority = Theory_loader.authority base in
      let ancestor = Atomic.make (source "A" 1 "theory A where data flag = Off | On nat ") in
      let entered = Atomic.make false and released = Atomic.make false in
      let read name = match Theory_name.to_string name with
        | "A" -> Ok (Atomic.get ancestor)
        | "B" -> Ok (source "B" 1 "theory B where import A data local = Here nat ")
        | "P" -> Ok (source "P" 1 "theory P where import B ")
        | _ -> Error "missing" in
      let backend control _ _ document =
        if Theory_name.to_string document.Theory_syntax.name = "B" then (
          Atomic.set entered true;
          let deadline = patient_deadline () in
          while not (Atomic.get released) do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "dependency publication barrier expired";
            Unix.sleepf 0.001
          done);
        Ok None in
      let private_check = Domain.spawn (fun () ->
          Theory_loader.shared_check ~jobs:1 ~backend:(Theory_document.backend backend) ~proposals:[theory_name "P"] authority ~read [theory_name "P"]) in
      let newest = Fun.protect ~finally:(fun () -> Atomic.set released true) (fun () ->
          let deadline = patient_deadline () in
          while not (Atomic.get entered) do
            if Deadline.expired deadline then failwith "private import never started";
            Unix.sleepf 0.001
          done;
          Atomic.set ancestor (source "A" 2 "theory A where data flag = Off | On | Maybe nat ");
          snd (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "A")))) in
      let outcomes = success (Domain.join private_check) in
      let private_root = success (Result.map_error fst (List.assoc (theory_name "P") outcomes)) in
      let private_b = List.assoc (theory_name "B") private_root.dependencies in
      let _, canonical_b = success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "B")) in
      check "a descendant of the obsolete dependency is not made canonical" (canonical_b.theory != private_b);
      check "the new dependency's nominal identity wins" (List.assoc (theory_name "A") canonical_b.dependencies == newest.theory));
  run "edited umbrellas join complete warm imports without replaying siblings" (fun () ->
      let authority = Theory_loader.authority base in
      let hub = ref (source "Hub" 1 "theory Hub where import A public import B public import Core public ") in
      let files = [
        "A", source "A" 1 "theory A where lemma a: shows p ⇒ p by iprover ";
        "B", source "B" 1 "theory B where lemma b: shows p ⇒ p by iprover ";
        "Core", source "Core" 1 "theory Core where lemma core: shows p ⇒ p by iprover "] in
      let read name = if Theory_name.to_string name = "Hub" then Ok !hub
        else match List.assoc_opt (Theory_name.to_string name) files with
          | Some source -> Ok source | None -> Error "missing" in
      List.iter (fun name -> ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name name)))) ["A"; "B"];
      let visited = ref [] in
      let backend _ _ _ document = visited := Theory_name.to_string document.Theory_syntax.name :: !visited; Ok None in
      let outcomes = success (Theory_loader.shared_check ~jobs:1 ~backend:(Theory_document.backend backend) ~proposals:[theory_name "Core"; theory_name "Hub"]
          authority ~read [theory_name "Core"; theory_name "Hub"]) in
      let first = success (Result.map_error fst (List.assoc (theory_name "Hub") outcomes)) in
      check "only the substantive proposal and exact umbrella reach the backend" (List.sort String.compare !visited = ["Core"; "Hub"]);
      check "the full warm sibling remains visible" (Option.is_some (Theory.resolve_fact first.theory (id "B.b")));
      hub := source "Hub" 2 "theory Hub where import A public ";
      let narrowed = success (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Hub"] authority ~read [theory_name "Hub"]) in
      let narrowed = success (Result.map_error fst (List.assoc (theory_name "Hub") narrowed)) in
      check "a removed import is removed from the exact new interface"
        (Option.is_none (Theory.resolve_fact narrowed.theory (id "B.b")));
      check "the retained import remains visible" (Option.is_some (Theory.resolve_fact narrowed.theory (id "A.a"))));
  run "edited nested umbrellas reuse warm siblings in dependency order" (fun () ->
      let authority = Theory_loader.authority base in
      let files = [
        "Sibling", source "Sibling" 1 "theory Sibling where lemma identity: shows p ⇒ p by iprover ";
        "Core", source "Core" 1 "theory Core where lemma core: shows p ⇒ p by iprover ";
        "Inner", source "Inner" 1 "theory Inner where import Core public import Sibling public ";
        "Outer", source "Outer" 1 "theory Outer where import Inner public "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Sibling")));
      let visited = ref [] in
      let backend _ _ _ document = visited := Theory_name.to_string document.Theory_syntax.name :: !visited; Ok None in
      let names = List.map theory_name ["Outer"; "Inner"; "Core"] in
      let outcomes = success (Theory_loader.shared_check ~jobs:1 ~backend:(Theory_document.backend backend)
          ~proposals:names authority ~read names) in
      check "nested roots do not replay the unchanged sibling"
        (List.sort String.compare !visited = ["Core"; "Inner"; "Outer"]);
      let outer = success (Result.map_error fst (List.assoc (theory_name "Outer") outcomes)) in
      check "the nested interface includes its complete sibling"
        (Option.is_some (Theory.resolve_fact outer.theory (id "Sibling.identity"))));
  run "edited nested umbrellas never accept incomplete cold joins" (fun () ->
      let authority = Theory_loader.authority base in
      let files = [
        "Bad", source "Bad" 1 "theory Bad where lemma bad: shows ⊥ by truth ";
        "Inner", source "Inner" 1 "theory Inner where import Bad public ";
        "Outer", source "Outer" 1 "theory Outer where import Inner public "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let outcomes = success (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Inner"; theory_name "Outer"]
          authority ~read [theory_name "Inner"; theory_name "Outer"]) in
      check "the outer root reports the omitted cold import's actual failure" (match List.assoc (theory_name "Outer") outcomes with
        | Error (diagnostic, _) -> Source.uri diagnostic.primary.source = "file:///Bad.grd"
        | Ok _ -> false));
  run "edited umbrellas refresh stale warm imports" (fun () ->
      let authority = Theory_loader.authority base in
      let sibling = ref (source "Sibling" 1 "theory Sibling where lemma identity: shows p ⇒ p by iprover ") in
      let read name = match Theory_name.to_string name with
        | "Sibling" -> Ok !sibling
        | "Hub" -> Ok (source "Hub" 1 "theory Hub where import Sibling public ")
        | _ -> Error "missing" in
      ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Sibling")));
      sibling := source "Sibling" 2 "theory Sibling where lemma bad: shows ⊥ by truth ";
      let outcomes = success (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Hub"] authority ~read [theory_name "Hub"]) in
      check "a stale successful sibling cannot hide a new failure" (match List.assoc (theory_name "Hub") outcomes with
        | Error (diagnostic, _) -> Source.uri diagnostic.primary.source = "file:///Sibling.grd"
        | Ok _ -> false));
  run "edited umbrellas detect conflicts between proposed and warm imports" (fun () ->
      let authority = Theory_loader.authority base in
      let instance = "instance Lib.pointed Lib.colour where def point : Lib.colour where point = Lib.Red by truth " in
      let files = [
        "Lib", source "Lib" 1 "theory Lib where class pointed α where point : α data colour = Red | Green nat ";
        "Left", source "Left" 1 ("theory Left where import Lib " ^ instance);
        "Right", source "Right" 1 ("theory Right where import Lib " ^ instance);
        "Hub", source "Hub" 1 "theory Hub where import Left import Right "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Left")));
      let outcomes = success (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Right"; theory_name "Hub"]
          authority ~read [theory_name "Right"; theory_name "Hub"]) in
      check "the complete join rejects conflicting instances" (match List.assoc (theory_name "Hub") outcomes with
        | Error (diagnostic, _) -> (Diagnostic.code_name diagnostic.code) = "import.conflict"
        | Ok _ -> false));
  run "edited umbrella fast paths preserve reserved names and discovery limits" (fun () ->
      let authority = Theory_loader.authority base in
      let files = [
        "Foundation", source "Foundation" 1 "theory Foundation where ";
        "Hub", source "Hub" 1 "theory Hub where import Foundation public ";
        "A", source "A" 1 "theory A where lemma identity: shows p ⇒ p by iprover ";
        "Limited", source "Limited" 1 "theory Limited where import A public ";
        "CycleA", source "CycleA" 1 "theory CycleA where import CycleB ";
        "CycleB", source "CycleB" 1 "theory CycleB where import CycleA "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let rejected code = function
        | Error (diagnostic : Diagnostic.t) -> (Diagnostic.code_name diagnostic.code) = code
        | Ok _ -> false in
      check "a source cannot shadow the built-in base through an edited umbrella"
        (rejected "import.reserved" (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Hub"] authority ~read [theory_name "Hub"]));
      check "explicit import-count limits remain enforced"
        (rejected "import.resource" (Theory_loader.shared_check ~jobs:1 ~max_theories:1
            ~proposals:[theory_name "Limited"] authority ~read [theory_name "Limited"]));
      check "explicit import-depth limits remain enforced"
        (rejected "import.resource" (Theory_loader.shared_check ~jobs:1 ~max_depth:1
            ~proposals:[theory_name "Limited"] authority ~read [theory_name "Limited"]));
      check "cycles between edited umbrellas remain rejected"
        (rejected "import.cycle" (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "CycleA"; theory_name "CycleB"]
            authority ~read [theory_name "CycleA"; theory_name "CycleB"])));
  run "edited umbrella checks respect changed implicit preludes" (fun () ->
      let authority = Theory_loader.authority base in
      let prelude = ref None in
      let read name = match Theory_name.to_string name with
        | "Prelude.Prelude" -> (match !prelude with Some source -> Ok source | None -> Error "missing")
        | "A" -> Ok (source "A" 1 "theory A where lemma identity: shows p ⇒ p by iprover ")
        | "Hub" -> Ok (source "Hub" 1 "theory Hub where import A public ")
        | _ -> Error "missing" in
      let _, old = success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "A")) in
      prelude := Some (source "Prelude.Prelude" 1 "theory Prelude.Prelude where data flag = Off | On nat ");
      let outcomes = success (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Hub"] authority ~read [theory_name "Hub"]) in
      let hub = success (Result.map_error fst (List.assoc (theory_name "Hub") outcomes)) in
      check "a newly introduced prelude invalidates the old sibling initialisation"
        (List.assoc (theory_name "A") hub.dependencies != old.theory));
  run "edited umbrella checks initialise host-backed imports freshly" (fun () ->
      let authority = Theory_loader.authority base in
      let initialisations = ref [] and closes = ref 0 in
      let read name = match Theory_name.to_string name with
        | "A" -> Ok (source "A" 1 "theory A where lemma identity: shows p ⇒ p by iprover ")
        | "Hub" -> Ok (source "Hub" 1 "theory Hub where import A public ")
        | _ -> Error "missing" in
      let backend _ _ _ document =
        initialisations := Theory_name.to_string document.Theory_syntax.name :: !initialisations;
        Ok (Some {
            Theory_document.declaration = (fun theory command ->
                Result.map (fun (result : Theory_document.result) -> result.theory, result.warnings)
                  (Theory_document.execute theory command));
            methods = (fun _ -> []);
            close = (fun () -> incr closes)}) in
      let _, before = success (Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend) authority ~read (theory_name "A")) in
      let outcomes = success (Theory_loader.shared_check ~jobs:1 ~backend:(Theory_document.backend backend) ~proposals:[theory_name "Hub"] authority ~read [theory_name "Hub"]) in
      let hub = success (Result.map_error fst (List.assoc (theory_name "Hub") outcomes)) in
      check "the non-reusable import is reinitialised" (List.filter ((=) "A") !initialisations = ["A"; "A"]);
      check "the root gets its own private host" (List.filter ((=) "Hub") !initialisations = ["Hub"]);
      check "all private hosts are closed" (!closes = 3);
      check "the old host-backed snapshot is not reused" (List.assoc (theory_name "A") hub.dependencies != before.theory));
  run "a join prefers the checked closure to warm entries published over another check" (fun () ->
      let authority = Theory_loader.authority base in
      let read name = match Theory_name.to_string name with
        | "X" -> Ok (source "X" 1 "theory X where data flag = Off | On nat ")
        | "A" -> Ok (source "A" 1 "theory A where import X ")
        | "B" -> Ok (source "B" 1 "theory B where import X ")
        | "U" -> Ok (source "U" 1 "theory U where import A import B ")
        | _ -> Error "missing" in
      let paused = Atomic.make false and resumed = Atomic.make false in
      (* Host-backed checks are not reusable, so each load checks X again. *)
      let backend control _ _ document =
        if Theory_name.to_string document.Theory_syntax.name = "A" then (
          Atomic.set paused true;
          let deadline = patient_deadline () in
          while not (Atomic.get resumed) do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "the competing load never finished";
            Unix.sleepf 0.001
          done);
        Ok (Some {
            Theory_document.declaration = (fun theory command ->
                Result.map (fun (result : Theory_document.result) -> result.theory, result.warnings)
                  (Theory_document.execute theory command));
            methods = (fun _ -> []);
            close = ignore}) in
      ignore (success (Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend) authority ~read (theory_name "B")));
      let prepare = Domain.spawn (fun () ->
          Theory_loader.shared_check_joining ~jobs:1 ~backend:(Theory_document.backend backend) ~proposals:[theory_name "A"] ~joins:[theory_name "U"] authority ~read [theory_name "A"]) in
      let deadline = patient_deadline () in
      while not (Atomic.get paused) do
        if Deadline.expired deadline then failwith "the proposal check never reached A";
        Unix.sleepf 0.001
      done;
      (* While the proposal is checked, another load publishes its own check
         of X and of B over it. *)
      ignore (success (Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend) authority ~read (theory_name "B")));
      Atomic.set resumed true;
      let _, joins = success (Domain.join prepare) in
      check "the join reports the stale warm import rather than a conflict"
        (match fst (List.assoc (theory_name "U") joins) with
         | Theory_loader.Joined {unloaded} -> List.map Theory_name.to_string unloaded = ["B"]
         | Join_failed diagnostic -> prerr_endline (Diagnostic.to_string diagnostic); false
         | Join_blocked _ -> false));
  run "edited umbrella checks preserve the default depth bound on base edges" (fun () ->
      let authority = Theory_loader.authority base in
      let read name =
        let key = Theory_name.to_string name in
        if key = "Hub" then Ok (source key 1 "theory Hub where import A0 public ")
        else if String.length key > 1 && key.[0] = 'A' then
          match int_of_string_opt (String.sub key 1 (String.length key - 1)) with
          | Some index when index < 255 ->
              let parent = if index = 254 then "Foundation" else "A" ^ string_of_int (index + 1) in
              Ok (source key 1 ("theory " ^ key ^ " where import " ^ parent ^ " public "))
          | _ -> Error "missing"
        else Error "missing" in
      ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "A0")));
      let nested_read name = match Theory_name.to_string name with
        | "Inner" -> Ok (source "Inner" 1 "theory Inner where import A1 public ")
        | "Outer" -> Ok (source "Outer" 1 "theory Outer where import Inner public ")
        | _ -> read name in
      check "nested edited roots preserve the combined default depth" (match
          Theory_loader.shared_check ~jobs:1 ~proposals:(List.map theory_name ["Inner"; "Outer"])
            authority ~read:nested_read (List.map theory_name ["Inner"; "Outer"]) with
        | Error diagnostic -> Diagnostic.code_name diagnostic.code = "import.resource"
        | Ok _ -> false);
      check "the additional root exceeds the default depth" (match
          Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Hub"] authority ~read [theory_name "Hub"] with
        | Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "import.resource"
        | Ok _ -> false));
  run "shared authority checks independently of the request budget" (fun () ->
      let authority = Theory_loader.authority base in
      let read name = if Theory_name.to_string name <> "A" then Error "missing"
        else Ok (source "A" 1 "theory A where lemma identity: shows p ⇒ p by (intro; assumption) ") in
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "a one-step request checks and publishes" (Result.is_ok (Theory_loader.shared_load ~control authority ~read (theory_name "A")));
      check "the published entry is reused" (match Theory_loader.shared_load ~on_steps:(fun n -> assert (n = 0)) authority ~read (theory_name "A") with
          | Ok _ -> true | Error _ -> false));
  run "parallel diamond retains nominal ancestors" (fun () ->
      let entered = Atomic.make 0 in
      let owner = Domain.self () in
      let files = [
        "Ancestor", "theory Ancestor where data flag = Off | On nat ";
        "A", "theory A where import Ancestor  ";
        "B", "theory B where import Ancestor  ";
        "Root", "theory Root where import B import A  "] in
      let read name =
        if Domain.self () <> owner then failwith "source reader escaped the coordinator";
        match List.assoc_opt (Theory_name.to_string name) files with
        | None -> Error "missing" | Some text -> Ok (source (Theory_name.to_string name) 1 text) in
      let backend control _ ancestors document =
        let name = Theory_name.to_string document.Theory_syntax.name in
        if name = "A" || name = "B" then (
          if List.length ancestors <> 1 then failwith "wrong transitive ancestor list";
          ignore (Atomic.fetch_and_add entered 1);
          let deadline = patient_deadline () in
          while Atomic.get entered < 2 do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "independent theories did not overlap";
            Unix.sleepf 0.001
          done);
        Ok None in
      let cache, _ = success (Theory_loader.load ~jobs:2 ~backend:(Theory_document.backend backend) (Theory_loader.create base) ~read (theory_name "Root")) in
      let entries = Theory_loader.entries cache in
      let a = List.assoc (theory_name "A") entries and b = List.assoc (theory_name "B") entries in
      check "diamond shares the actual ancestor"
        (List.assoc (theory_name "Ancestor") a.dependencies == List.assoc (theory_name "Ancestor") b.dependencies));
  run "streamed publication keeps verdicts when checked entries go" (fun () ->
      let files = [
        "Ancestor", "theory Ancestor where data flag = Off | On nat";
        "Left", "theory Left where import Ancestor";
        "Right", "theory Right where import Ancestor";
        "Good", "theory Good where import Left import Right";
        "Bad", "theory Bad where lemma bad: shows ⊥ by truth";
        "Root", "theory Root where import Bad import Good"] in
      let read theory =
        let name = Theory_name.to_string theory in
        match List.assoc_opt name files with
        | Some text -> Ok (source name 1 text)
        | None -> Error "missing" in
      let verdicts = List.map (fun (theory, status) ->
          Theory_name.to_string theory, match status with
          | Theory_loader.Passed -> "passed"
          | Failed diagnostic -> Diagnostic.code_name diagnostic.code
          | Blocked cause -> "blocked by " ^ Theory_name.to_string cause) in
      List.iter (fun jobs ->
          let confirmed = ref [] and lock = Mutex.create () in
          let on_checked theory _ = Mutex.protect lock (fun () ->
              confirmed := Theory_name.to_string theory :: !confirmed) in
          let root = theory_name "Root" in
          let _, retained = success (Theory_loader.check ~jobs (Theory_loader.create base) ~read root) in
          let streamed = success (Theory_loader.check_publication ~jobs ~on_checked base ~read root) in
          check "canonical verdicts agree with the ordinary loader" (verdicts streamed = verdicts retained);
          check_eq "all passing theories are delivered exactly once" ~show:(String.concat ", ")
            ["Ancestor"; "Good"; "Left"; "Right"] (List.sort String.compare !confirmed)) [1; 2]);
  run "a wide closure beneath one failed theory reports every theory blocked, in linear work" (fun () ->
      (* Layers of sixty theories, each importing two of the layer below; the
         first theory of the first layer fails. Imports may nest only so
         deep, so the closure is wide rather than a single chain. *)
      let width = 60 in
      let name layer position = Printf.sprintf "Cell%dc%d" layer position in
      let root = "Cap" in
      let blocked depth =
        let read theory =
          let key = Theory_name.to_string theory in
          let cell layer position =
            if layer = 0 && position = 0 then "theory " ^ key ^ " where lemma bad: shows ⊥ by truth"
            else if layer = 0 then "theory " ^ key ^ " where"
            else Printf.sprintf "theory %s where import %s import %s" key (name (layer - 1) position)
                (name (layer - 1) ((position + 1) mod width)) in
          if key = root then
            Ok (source key 1 ("theory Cap where" ^ String.concat "" (List.init width (fun position -> " import " ^ name (depth - 1) position))))
          else match Scanf.sscanf_opt key "Cell%dc%d" (fun layer position -> layer, position) with
            | Some (layer, position) when layer < depth && position < width -> Ok (source key 1 (cell layer position))
            | Some _ | None -> Error "missing" in
        Gc.full_major ();
        let before = Gc.allocated_bytes () in
        let closure = success (Theory_loader.check_publication ~jobs:1 ~on_checked:(fun _ _ -> ()) base ~read (theory_name root)) in
        let allocated = Gc.allocated_bytes () -. before in
        check_eq "every theory is reported" ~show:string_of_int (width * depth + 1) (List.length closure);
        check "each theory that imports the failed one is blocked by it"
          (List.for_all (fun (theory, status) -> match status with
               | Theory_loader.Failed _ -> Theory_name.to_string theory = name 0 0
               | Blocked cause -> Theory_name.to_string cause = name 0 0
               | Passed -> Theory_name.to_string theory <> root) closure);
        allocated in
      let shallow = blocked 30 and deep = blocked 60 in
      (* Twice the layers is twice the theories. Materialising each theory's
         ancestry would make the work four times as much. *)
      check (Printf.sprintf "work is linear in the closure (%.0f MB for 30 layers, %.0f MB for 60)" (shallow /. 1e6) (deep /. 1e6))
        (deep < 3. *. shallow));
  run "a publication holds the checked theories its unchecked importers still need, not the closure" (fun () ->
      (* An umbrella over a hundred leaves and a chain two hundred deep: the
         umbrella needs every leaf at once, while each link of the chain is
         needed only until the next begins. *)
      let leaves = 100 and links = 200 in
      let leaf index = Printf.sprintf "Leaf%d" index and link index = Printf.sprintf "Link%d" index in
      let read theory =
        let key = Theory_name.to_string theory in
        let text = match Scanf.sscanf_opt key "Leaf%d%!" Fun.id, Scanf.sscanf_opt key "Link%d%!" Fun.id with
          | Some index, _ when index < leaves -> Some ("theory " ^ key ^ " where def value : prop where value = ⊤")
          | _, Some 0 -> Some ("theory " ^ key ^ " where def value : prop where value = ⊤")
          | _, Some index when index < links -> Some ("theory " ^ key ^ " where import " ^ link (index - 1))
          | _, _ when key = "Top" ->
              Some ("theory Top where" ^ String.concat "" (List.init leaves (fun index -> " import " ^ leaf index))
                    ^ " import " ^ link (links - 1))
          | _, _ -> None in
        match text with Some text -> Ok (source key 1 text) | None -> Error "missing" in
      let delivered = ref [] and most = ref 0 and count = ref 0 and lock = Mutex.create () in
      let on_checked _ (checked : Theory_document.checked) =
        Mutex.protect lock (fun () ->
            incr count;
            let weak = Weak.create 1 in
            Weak.set weak 0 (Some checked.theory);
            delivered := weak :: !delivered;
            if !count mod 25 = 0 then begin
              Gc.full_major ();
              let alive = List.length (List.filter (fun weak -> Weak.check weak 0) !delivered) in
              most := max !most alive
            end) in
      let closure = success (Theory_loader.check_publication ~jobs:1 ~on_checked base ~read (theory_name "Top")) in
      check_eq "every theory passed" ~show:string_of_int (leaves + links + 1) (List.length (List.filter (fun (_, status) -> status = Theory_loader.Passed) closure));
      check (Printf.sprintf "at most the leaves and the link in hand are held at once (%d of %d)" !most (leaves + links))
        (!most <= leaves + 20));
  run "a publication keeps no document of a theory it has yet to check once discovery has read it" (fun () ->
      (* Two hundred theories of a hundred lemmas each. A parsed document is
         several times its source, so a load holding every document when
         discovery ends holds several times the closure's source: twelve
         times, when this was written. *)
      let theories = 200 and lemmas = 100 in
      let text index =
        let name = Printf.sprintf "Wide%d" index in
        "theory " ^ name ^ " where" ^ (if index > 0 then Printf.sprintf " import Wide%d" (index - 1) else "")
        ^ String.concat "" (List.init lemmas (fun lemma -> Printf.sprintf "\nlemma fact_%d: shows ⊤ by truth" lemma)) in
      let sources = Array.init theories (fun index -> source (Printf.sprintf "Wide%d" index) 1 (text index)) in
      let read theory = match Scanf.sscanf_opt (Theory_name.to_string theory) "Wide%d%!" Fun.id with
        | Some index when index < theories -> Ok sources.(index)
        | Some _ | None -> Error "missing" in
      let source_bytes = Array.fold_left (fun total source -> total + String.length (Source.text source)) 0 sources in
      Gc.full_major ();
      let before = (Gc.quick_stat ()).live_words in
      let held = ref 0 in
      let on_activity = function
        | Theory_loader.Closure _ -> Gc.full_major (); held := ((Gc.quick_stat ()).live_words - before) * (Sys.word_size / 8)
        | _ -> () in
      ignore (success (Theory_loader.check_publication ~jobs:1 ~on_activity ~on_checked:(fun _ _ -> ()) base ~read
                         (theory_name (Printf.sprintf "Wide%d" (theories - 1)))));
      (* The sources were made before the load, so they are not counted. *)
      check (Printf.sprintf "discovery keeps less than the sources it read (%d bytes more held, for %d bytes of source)"
               !held source_bytes)
        (!held < source_bytes));
  run "failure retains warm entries for later branches" (fun () ->
      let authority = Theory_loader.authority base in
      let old = source "B" 1 "theory B where data flag = Off | On nat " in
      let b = ref old and reached = Atomic.make false in
      let read name = match Theory_name.to_string name with
        | "B" -> Ok !b
        | "A" -> Ok (source "A" 1 "theory A where lemma bad: shows ⊥ by truth ")
        | "Root" -> Ok (source "Root" 1 "theory Root where import A import B  ")
        | _ -> Error "missing" in
      let _, before = success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "B")) in
      b := source "B" 2 "theory B where data flag = Off | On | Other nat ";
      (* A fails once its sibling B has begun, and B runs until the
         failure cancels it. *)
      let backend control _ _ document =
        let deadline = patient_deadline () in
        if Theory_name.to_string document.Theory_syntax.name = "A" then
          while not (Atomic.get reached) do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "sibling was not scheduled";
            Unix.sleepf 0.001
          done
        else (
          Atomic.set reached true;
          while true do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "the failure did not cancel its sibling";
            Unix.sleepf 0.001
          done);
        Ok None in
      let failed = Theory_loader.shared_load ~jobs:2 ~backend:(Theory_document.backend backend) authority ~read (theory_name "Root") in
      check "canonical failure belongs to A" (match failed with
          | Error diagnostic -> Source.uri diagnostic.primary.source = "file:///A.grd" | Ok _ -> false);
      b := old;
      let _, after = success (Theory_loader.shared_load ~jobs:2 authority ~read (theory_name "B")) in
      check "the cancelled sibling did not evict its previous nominal identity" (before.theory == after.theory));
  run "scheduling preserves propositions, grades and declaration support" (fun () ->
      let files = [
        "A", "theory A where lemma first: shows p ⇒ p by (intro; assumption) ";
        "B", "theory B where lemma second: shows p = p by (intro; refl) ";
        "Root", "theory Root where import A import B  lemma last: shows ⊤ by truth "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | None -> Error "missing" | Some text -> Ok (source (Theory_name.to_string name) 1 text) in
      let load jobs = snd (success (Theory_loader.load ~jobs (Theory_loader.create base) ~read (theory_name "Root"))) in
      let sequential = load 1 and parallel = load 4 in
      List.iter (fun name ->
          let facts entry = (Theory.fact entry.Theory_loader.theory (id name)).theorems in
          check (name ^ " retains its exact checked content")
            (List.for_all2 same_theorem (facts sequential) (facts parallel))) ["A.first"; "B.second"; "Root.last"]);
  run "public imports re-export theories to opens, transitively" (fun () ->
      (* A directory theory [Ops] gathers two theories that share a short
         name, re-exported in turn by [Top]; [Hidden] stays private to [Ops]. *)
      let library = [
        "Ops.List", {|theory Ops.List where
def sum_congruence : prop → prop where sum_congruence p = p
def list_only : prop → prop where list_only p = p
notation both : infixr "⋏" at 52 = (∧)|};
        "Ops.Set", "theory Ops.Set where def sum_congruence : prop → prop where sum_congruence p = p";
        "Hidden", "theory Hidden where def secret : prop → prop where secret p = p";
        "Ops", "theory Ops where import Ops.List public import Hidden import Ops.Set public";
        "Top", "theory Top where import Ops public"] in
      let load root =
        let files = ("Root", root) :: library in
        let read name = match List.assoc_opt (Theory_name.to_string name) files with
          | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
        Result.map snd (Theory_loader.load (Theory_loader.create base) ~read (theory_name "Root")) in
      let loads name root = match load root with
        | Ok _ -> check name true
        | Error diagnostic -> check (name ^ ": " ^ Diagnostic.to_string diagnostic) false in
      let fails name fragment root = match load root with
        | Ok _ -> check (name ^ " should fail") false
        | Error diagnostic -> check (name ^ ": " ^ diagnostic.message) (contains diagnostic.message fragment) in
      loads "opening a re-exporter opens the chain's names and notation"
        "theory Root where open import Top def use : prop → prop where use p = list_only p ⋏ Ops.Set.sum_congruence p";
      loads "an opened theory still opens itself and its re-exports without its own names"
        "theory Root where open import Ops def use : prop → prop where use p = list_only p";
      loads "qualified names of re-exported theories resolve without opening"
        "theory Root where import Top def use : prop → prop where use p = Ops.List.list_only p";
      fails "importing without opening opens nothing" "list_only, which is neither bound by its patterns nor a constant in scope"
        "theory Root where import Top def use : prop → prop where use p = list_only p";
      fails "re-exported notation needs an open, as a direct import's does" "⋏"
        "theory Root where import Top def use : prop where use = (⊤ ⋏ ⊤)";
      loads "opening through an alias follows re-exports"
        "theory Root where import Top as T open T def use : prop where use = (⊤ ⋏ ⊤)";
      loads "a clash between re-exported names is harmless until used"
        "theory Root where open import Top def use : prop → prop where use p = list_only p";
      fails "an ambiguous use names every candidate"
        "ambiguous identifier sum_congruence: Ops.List.sum_congruence, Ops.Set.sum_congruence"
        "theory Root where open import Top def use : prop → prop where use p = sum_congruence p";
      loads "a qualified use disambiguates"
        "theory Root where open import Top def use : prop → prop where use p = Ops.List.sum_congruence p";
      fails "a private import is not re-exported" "secret, which is neither bound by its patterns nor a constant in scope"
        "theory Root where open import Top def use : prop → prop where use p = secret p";
      loads "a private import's theory is still loaded under its own name"
        "theory Root where open import Top def use : prop → prop where use p = Hidden.secret p";
      loads "a public open import opens for the re-exporter too"
        "theory Root where open import Ops.List public def use : prop → prop where use p = list_only p";
      let read files name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
      check "public import cycles are rejected"
        (match Theory_loader.load (Theory_loader.create base) ~read:(read [
             "A", "theory A where import B public"; "B", "theory B where import A public"]) (theory_name "A") with
         | Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "import.cycle" | Ok _ -> false);
      let document = success (parse_theory (source "Ops" 1 (List.assoc "Ops" library))) in
      check "document imports record publicness in source order"
        (List.map (fun (import : Theory_syntax.import) -> Theory_name.to_string import.path, import.public) document.imports
         = ["Ops.List", true; "Hidden", false; "Ops.Set", true]);
      let aliased = success (parse_theory (source "Root" 1 "theory Root where open import Ops as O public")) in
      check "public follows an alias"
        (match aliased.imports, aliased.commands with
         | [{public = true; _}], [{node = Import {alias = Some "O"; opened = true; public = true; _}; _}] -> true
         | _ -> false);
      List.iter (fun text -> check ("malformed public import rejected: " ^ text)
          (Result.is_error (parse_theory (source "Root" 1 text))))
        ["theory Root where import A public as B";
         "theory Root where import A public public";
         "theory Root where namespace Inner where end import Root.Inner public";
         "theory Root where namespace Inner where end import Root.Inner"]);
  run "an import alias equal to the theory's own root never captures a canonical name" (fun () ->
      (* [A.Model] binds the alias [A] to [A.Basic], so [A.flag] is
         [A.Basic.flag], while the canonical names [A.Model.mark_eq], under
         which its [simp] attribute registers, and [A.Basic.flag] still name
         themselves. *)
      let files = [
        "A.Basic", "theory A.Basic where def flag : prop → prop where flag p = p";
        "A.Model", {|theory A.Model where
open import A.Basic as A
def mark : prop → prop where mark p = p
lemma mark_eq [simp]: shows mark p = p by (simp add: mark.def)
lemma marked: shows mark ⊤ by simp
lemma through_alias: shows A.flag p = p by (simp add: A.flag.def)
lemma canonical: shows A.Model.mark p = A.Basic.flag p by (simp add: A.Model.mark_eq A.Basic.flag.def)|}] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
      match Theory_loader.load (Theory_loader.create base) ~read (theory_name "A.Model") with
      | Ok (_, entry) ->
          check "the own simp lemma registers under its canonical name"
            (Option.is_some (Theory.resolve_fact entry.Theory_loader.theory (id "A.Model.mark_eq")))
      | Error diagnostic -> check ("loads: " ^ Diagnostic.to_string diagnostic) false);
  run "a theory sees its imports and their public exports, never a private import's" (fun () ->
      (* [Lib] declares a fact, an instance, a simp rule, introduction,
         elimination and calculation rules, a notation, a datatype with its
         case and induction theorems, a locale with a definition and an
         interpretation of it, a bundle and a method macro.
         [Public] re-exports it and [Chain] re-exports [Public]; [Private]
         imports it privately and [Mixed] re-exports [Private]. *)
      let library = [
        "Lib", {|theory Lib where
class pointed α where
  point : α
instance pointed prop where
  def point : prop where
    point = ⊤
by truth
def flag : prop → prop where flag p = p
def mark : prop → prop where mark p = p
def leads : prop → prop → prop where leads p q = (p ⇒ q)
lemma flag_eq [simp]: shows flag p = p by (simp add: flag.def)
lemma mark_intro [intro]: assumes h: p shows mark p using h by (simp add: mark.def)
lemma mark_elim [elim]: assumes h: mark p and k: p ⇒ q shows q using h k by (simp add: mark.def)
lemma leads_trans [trans]: assumes h: leads p q and k: leads q r shows leads p r using h k by (auto simp: leads.def)
notation both : infixr "⋏" at 52 = (∧)
data colour = Red | Green nat
locale Holds = fixes p : prop assumes holds: p where
  def witness : prop where witness = p
  lemma still: shows p by (rule holds)
end
interpretation Truly: Holds (⊤) by truth
bundle Fancy where
  notation fancy : prefix "♦" at 999 = flag
end
method closes = truth|};
        "Private", "theory Private where import Lib";
        "Public", "theory Public where import Lib public";
        "Chain", "theory Chain where import Public public";
        "Mixed", "theory Mixed where import Private public"] in
      let load root =
        let files = ("Root", root) :: library in
        let read name = match List.assoc_opt (Theory_name.to_string name) files with
          | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
        Result.map snd (Theory_loader.load (Theory_loader.create base) ~read (theory_name "Root")) in
      let loads name root = match load root with
        | Ok _ -> check name true
        | Error diagnostic -> check (name ^ ": " ^ Diagnostic.to_string diagnostic) false in
      let fails name fragment root = match load root with
        | Ok _ -> check (name ^ " should fail") false
        | Error diagnostic ->
            let shown = Diagnostic.to_string diagnostic in
            check (name ^ ": " ^ shown) (contains shown fragment) in
      let uses = [
        "a qualified fact", (fun importer -> "theory Root where import " ^ importer
          ^ " lemma use: shows Lib.flag ⊤ by (simp only: Lib.flag_eq)"),
        "unknown fact Lib.flag_eq; Lib.flag_eq is declared in Lib, which is not imported here";
        "an unqualified fact", (fun importer -> "theory Root where import " ^ importer
          ^ " open Lib lemma use: shows flag ⊤ by (simp only: flag_eq)"),
        "unknown fact flag_eq; Lib.flag_eq is declared in Lib, which is not imported here";
        "an instance", (fun importer -> "theory Root where import " ^ importer
          ^ " def use : prop where use = Lib.point"), "which is not visible here: import the theory that declares it";
        "a simp rule", (fun importer -> "theory Root where import " ^ importer
          ^ " lemma use: shows Lib.flag ⊤ by simp"),
        "no import makes visible register rules about the goal's operations: Lib (1 simp rule)";
        "a case theorem", (fun importer -> "theory Root where import " ^ importer
          ^ " lemma use: fixes c : Lib.colour shows c = c by (cases c) auto"),
        "no case theorem for Lib.colour; Lib.colour.cases is declared in Lib, which is not imported here";
        "an induction principle", (fun importer -> "theory Root where import " ^ importer
          ^ " lemma use: fixes c : Lib.colour shows c = c by (induct c) auto"),
        "no induction principle for Lib.colour; Lib.colour.induct is declared in Lib, which is not imported here";
        "a notation", (fun importer -> "theory Root where import " ^ importer
          ^ " open Lib def use : prop where use = (⊤ ⋏ ⊤)"), "⋏";
        "an introduction rule", (fun importer -> "theory Root where import " ^ importer
          ^ " lemma use: shows Lib.mark ⊤ by (rule; truth)"), "register rules about the goal's operations: Lib (";
        "an elimination rule", (fun importer -> "theory Root where import " ^ importer
          ^ " lemma use: assumes h: Lib.mark ⊥ shows ⊥ using h by auto"), "register rules about the goal's operations: Lib (";
        "a calculation rule", (fun importer -> "theory Root where import " ^ importer
          ^ " lemma use: assumes h: Lib.leads p q and k: Lib.leads q r shows Lib.leads p r\nproof -\n  have Lib.leads p q by (exact h)\n  also have Lib.leads q r by (exact k)\n  finally show ?thesis by (exact this)\nqed"), "no calculation rule composes these facts";
        "a locale", (fun importer -> "theory Root where import " ^ importer
          ^ " interpretation Again: Lib.Holds (⊤) by truth"), "unknown locale Lib.Holds";
        "an interpretation's facts", (fun importer -> "theory Root where import " ^ importer
          ^ " lemma use: shows ⊤ by (exact Lib.Truly.still)"), "Lib.Truly.still is declared in Lib, which is not imported here";
        "a definition view", (fun importer -> "theory Root where import " ^ importer
          ^ " def use : prop where use = Lib.Truly.witness"), "unknown qualified name Lib.Truly.witness";
        "a bundle", (fun importer -> "theory Root where import " ^ importer
          ^ " context includes Lib.Fancy where def use : prop where use = ♦ ⊤ end"), "unknown declaration bundle Lib.Fancy";
        "a method macro", (fun importer -> "theory Root where import " ^ importer
          ^ " lemma use: shows ⊤ by Lib.closes"), "unknown proof method Lib.closes"] in
      List.iter (fun (what, root, fragment) ->
          List.iter (fun importer -> loads (what ^ " is visible through " ^ importer) (root importer))
            ["Lib"; "Public"; "Chain"];
          List.iter (fun importer -> fails (what ^ " is not visible through " ^ importer) fragment (root importer))
            ["Private"; "Mixed"]) uses;
      fails "a misspelt namespace cannot be opened" "open: nothing is declared in a namespace Lbi"
        "theory Root where import Lib open Lbi";
      loads "a namespace reached only through a private import can be opened, for its constants"
        "theory Root where import Private open Lib def use : prop → prop where use p = flag p";
      loads "a privately imported theory's constants still elaborate, as the kernel's are global"
        "theory Root where import Private def use : prop → prop where use p = Lib.flag p";
      fails "an instance hidden by a private import cannot be declared again"
        "there is already an instance of Lib.pointed at prop: Lib."
        "theory Root where import Private instance Lib.pointed prop where\n  def point : prop where\n    point = ⊥\nby truth");
  run "a reading resting on an instance no import makes visible gives way to one that does not" (fun () ->
      (* [♯ n] reads as [Lib.mk n], whose [marked nat] instance [Private]
         imports privately, or as [same n]: with the instance hidden only
         the second stands, with it visible both do, and alone the first
         names the import it needs. *)
      let library = [
        "Lib", {|theory Lib where
class marked α where
  mk : α → prop
instance marked nat where
  def mk : nat → prop where
    mk n = ⊤
by truth|};
        "Private", "theory Private where import Lib"] in
      let load root =
        let files = ("Root", root) :: library in
        let read name = match List.assoc_opt (Theory_name.to_string name) files with
          | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
        Result.map snd (Theory_loader.load (Theory_loader.create base) ~read (theory_name "Root")) in
      let root importer ~both = String.concat "\n" (
          ["theory Root where import " ^ importer;
           "def same : nat → prop where same n = (n = n)";
           "notation marking : prefix \"♯\" at 999 = Lib.mk"]
          @ (if both then ["notation sameness : prefix \"♯\" at 999 = same"] else [])
          @ ["def use : nat → prop where use n = ♯ n";
             "lemma reads: shows use n = same n by (simp only: use.def)"]) in
      (match load (root "Private" ~both:true) with
       | Ok _ -> ()
       | Error diagnostic -> check ("the visible reading is taken: " ^ Diagnostic.to_string diagnostic) false);
      (match load (root "Lib" ~both:true) with
       | Ok _ -> check "with the instance visible both readings stand" false
       | Error diagnostic ->
           check ("with the instance visible both readings stand: " ^ Diagnostic.to_string diagnostic)
             (diagnostic.code = Diagnostic.Elaboration_ambiguous));
      (match load (root "Private" ~both:false) with
       | Ok _ -> check "a lone reading on a hidden instance names its import" false
       | Error diagnostic ->
           let shown = Diagnostic.to_string diagnostic in
           check ("a lone reading on a hidden instance names its import: " ^ shown)
             (contains shown "which is not visible here: import the theory that declares it")));
  run "a dictionary the context fixes at a compound type is the instance there" (fun () ->
      (* [M] fixes a [strong nat] dictionary, so [mk n] reads [marked nat]
         as [M]'s projection, whether the global [marked nat] instance is
         hidden, as when [Private] imports it, or visible: the reading does
         not change with the imports. Read at the global instance, the
         claim would not be its assumption. *)
      let library = [
        "Classes", "theory Classes where\nclass marked α where\n  mk : α → prop\nclass marked α ⇒ strong α where\n  sharp : α → prop";
        "Instances", "theory Instances where\nopen import Classes\ninstance marked nat where\n  def mk : nat → prop where\n    mk n = ⊤\nby truth";
        "Private", "theory Private where import Instances"] in
      let load importer =
        let root = String.concat "\n" [
            "theory Root where";
            "open import Classes";
            "import " ^ importer;
            "lemma local:";
            "    fixes M : strong nat";
            "      and n : nat";
            "  assumes given: @mk (@strong.super_marked M) n";
            "    shows mk n";
            "using given";
            "by assumption"] in
        let files = ("Root", root) :: library in
        let read name = match List.assoc_opt (Theory_name.to_string name) files with
          | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
        Result.map snd (Theory_loader.load (Theory_loader.create base) ~read (theory_name "Root")) in
      List.iter (fun (name, importer) ->
          check_ok name (load importer))
        ["over a hidden instance", "Private"; "over a visible instance", "Instances"]);
  run "independent instances of one class and head conflict at their join, naming both" (fun () ->
      let instance name = "theory " ^ name ^ " where import Lib\ninstance Lib.pointed Lib.colour where\n  def point : Lib.colour where\n    point = Lib.Red\nby truth" in
      let files = [
        "Lib", "theory Lib where\nclass pointed α where\n  point : α\ndata colour = Red | Green nat";
        "Left", instance "Left"; "Right", instance "Right";
        "Hidden", "theory Hidden where import Right";
        "Root", "theory Root where import Left import Hidden"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
      match Theory_loader.load (Theory_loader.create base) ~read (theory_name "Root") with
      | Ok _ -> check "the join should fail" false
      | Error diagnostic ->
          check diagnostic.message (contains diagnostic.message "conflicting imported instance Lib.pointed at Lib.colour: "
                                    && contains diagnostic.message "Left.pointed_colour"
                                    && contains diagnostic.message "Right.pointed_colour"));
  run "a goal whose dictionary rests on an instance only the ancestry imports" (fun () ->
      (* [Lib.anchored] is defined at every [framed] type, so unfolding it at
         [colour] reaches [point] through the superclass projections of the
         [framed] instance. The [marked] instance those projections rest on is
         declared in [Marked], which only [Framed] imports; its own
         superclass equation, recorded in the ancestry, grounds them. *)
      let files = [
        "Lib", {|theory Lib where
data colour = Red | Green nat
class pointed α where
  point : α
class pointed α ⇒ marked α where
  mark : α → α
class marked α ⇒ framed α where
  frame : α → α
def anchored : framed α ⇒ α → prop where
  anchored x = (x = point)|};
        "Pointed", {|theory Pointed where import Lib
instance Lib.pointed Lib.colour where
  def point : Lib.colour where
    point = Lib.Red
by truth|};
        "Marked", {|theory Marked where import Lib import Pointed
instance Lib.marked Lib.colour where
  def mark : Lib.colour → Lib.colour where
    mark x = x
by truth|};
        "Framed", {|theory Framed where import Lib import Marked
instance Lib.framed Lib.colour where
  def frame : Lib.colour → Lib.colour where
    frame x = x
by truth|}] in
      let root imports = "theory Root where import Lib import Pointed import Framed" ^ imports ^ {|
lemma use: shows Lib.anchored (Lib.point : Lib.colour) by (simp only: Lib.anchored.def; iprover)|} in
      let load imports =
        let files = ("Root", root imports) :: files in
        let read name = match List.assoc_opt (Theory_name.to_string name) files with
          | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
        Work_budget.with_limit ~steps:2_000_000 ~poll:ignore (fun () ->
            Theory_loader.load (Theory_loader.create base) ~read (theory_name "Root")) in
      check_ok "with the instance visible" (load " import Marked");
      check_ok "through the ancestry" (load ""));
  run "where theories retain structural scope errors" (fun () ->
      check "a duplicate import is a syntax error"
        (match parse_theory (source "Root" 1 "theory Root where import A import A  ") with
         | Error diagnostic -> Diagnostic.code_name diagnostic.code = "theory.syntax"
         | Ok _ -> false);
      List.iter (fun text -> check ("invalid imports or unclosed scopes fail: " ^ String.escaped text)
          (Result.is_error (parse_theory (source "Root" 1 text))))
        ["theory Root where import A as lower";
         "theory Root where namespace Inner where";
         "theory Root where namespace Inner where import A "];
      check "a scoped end does not close an implicit theory"
        (Result.is_ok (parse_theory (source "Root" 1
          "theory Root where namespace Inner where lemma first: shows ⊤ by truth end lemma last: shows ⊤ by truth"))));
  run "a defect of the checker fails one theory and blocks only its importers" (fun () ->
      let files = [
        "A", "theory A where lemma first: shows ⊤ by truth ";
        "B", "theory B where lemma second: shows ⊤ by truth ";
        "C", "theory C where import A ";
        "Root", "theory Root where import B import C "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
      (* The host of A raises from inside the checking of every command, as a
         defect of the checker would. *)
      let backend raised _ _ _ (document : Theory_syntax.t) =
        if Theory_name.to_string document.name <> "A" then Ok None
        else Ok (Some {Theory_document.declaration = (fun _ _ -> raise raised); methods = (fun _ -> raise raised);
                       close = ignore}) in
      List.iter (fun jobs ->
          let label text = Printf.sprintf "%s (%d jobs)" text jobs in
          match Theory_loader.check ~jobs ~backend:(Theory_document.backend (backend Not_found)) (Theory_loader.create base) ~read (theory_name "Root") with
          | Error diagnostic -> check (label ("the check completes: " ^ diagnostic.message)) false
          | Ok (_, closure) ->
              let status name = List.find_map (fun (theory, status) ->
                  if Theory_name.to_string theory = name then Some status else None) closure in
              check (label "the crash is one internal diagnostic of A") (match status "A" with
                  | Some (Theory_loader.Failed diagnostic) ->
                      (Diagnostic.code_name diagnostic.code) = "internal.exception" && Source.uri diagnostic.primary.source = "file:///A.grd"
                  | _ -> false);
              check (label "a theory that does not import A still checks") (status "B" = Some Theory_loader.Passed);
              check (label "the importers of A are blocked by it")
                (List.for_all (fun name -> match status name with
                     | Some (Theory_loader.Blocked by) -> Theory_name.to_string by = "A" | _ -> false) ["C"; "Root"])) [1; 2];
      (* Control is never contained: it reaches the caller. *)
      List.iter (fun jobs ->
          check (Printf.sprintf "a stack overflow propagates (%d jobs)" jobs)
            (match Theory_loader.check ~jobs ~backend:(Theory_document.backend (backend Stack_overflow)) (Theory_loader.create base) ~read (theory_name "Root") with
             | _ -> false
             | exception Stack_overflow -> true)) [1; 2]);
  run "a name read as a variable where a hidden constant was meant is reported before its proof ends" (fun () ->
      (* [Lib] is in the ancestry of [Root] through [Between], but no import
         of [Root] makes it visible: [beacon] there is a variable, and the
         statement is more general than meant, so its proof fails. *)
      let files root = [
        "Lib", "theory Lib where\ndef beacon : prop \u{2192} prop where beacon p = p\n";
        "Between", "theory Between where\nimport Lib\n";
        "Root", "theory Root where\nimport Between\n" ^ root ^ "\n"] in
      let observe root =
        let read name = match List.assoc_opt (Theory_name.to_string name) (files root) with
          | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
        let events = ref [] and lock = Mutex.create () in
        let on_activity activity = Mutex.protect lock (fun () -> events := activity :: !events) in
        let statuses = match Theory_loader.check ~jobs:1 ~on_activity (Theory_loader.create base) ~read (theory_name "Root") with
          | Ok (_, statuses) -> statuses
          | Error diagnostic -> failwith diagnostic.message in
        List.rev !events, List.assoc_opt "Root" (List.map (fun (name, status) -> Theory_name.to_string name, status) statuses) in
      let events, status = observe "lemma general: shows beacon p = p by refl" in
      let rec before_finished = function
        | [] -> []
        | Theory_loader.Finished name :: _ when Theory_name.to_string name = "Root" -> []
        | Theory_loader.Warned (name, warning) :: rest when Theory_name.to_string name = "Root" -> warning :: before_finished rest
        | _ :: rest -> before_finished rest in
      (match before_finished events with
       | [warning] ->
           check_eq "the warning is the hidden constant's" ~show:Fun.id "term.hidden_constant" (Diagnostic.code_name warning.code);
           check_eq "it is at the name" ~show:Fun.id "beacon" (Source.slice warning.primary);
           check ("it names the declaring theory: " ^ warning.message)
             (String.starts_with ~prefix:"\u{201C}beacon\u{201D} is bound as a variable here; Lib declares" warning.message)
       | found -> check (Printf.sprintf "one warning before Root finishes, not %d" (List.length found)) false);
      (match status with
       | Some (Theory_loader.Failed diagnostic) ->
           check "the failure carries the warning as a related location"
             (List.exists (fun (related : Diagnostic.related) -> Source.slice related.range = "beacon") diagnostic.related)
       | _ -> check "the general statement's proof fails" false);
      let events, _ = observe "lemma general: fixes beacon : prop \u{2192} prop shows beacon p = p by refl" in
      check "a fixed variable shadows the constant without a warning"
        (not (List.exists (function Theory_loader.Warned _ -> true | _ -> false) events)));
  run "a local claim that reads a hidden constant's name as a variable is refused before its proof runs" (fun () ->
      (* [Lib] is in the ancestry of [Root] through [Between], but no import
         of [Root] makes [beacon] visible. A statement so read is warned
         about; a local claim is refused, at the name, before its proof. *)
      let files root = [
        "Lib", "theory Lib where\ndef beacon : prop \u{2192} prop where beacon p = p\n";
        "Between", "theory Between where\nimport Lib\n";
        "Root", "theory Root where\nimport Between\n" ^ root ^ "\n"] in
      let status root =
        let read name = match List.assoc_opt (Theory_name.to_string name) (files root) with
          | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
        match Theory_loader.check ~jobs:1 (Theory_loader.create base) ~read (theory_name "Root") with
        | Ok (_, statuses) -> List.assoc_opt "Root" (List.map (fun (name, status) -> Theory_name.to_string name, status) statuses)
        | Error diagnostic -> failwith diagnostic.message in
      check "a statement that reads the name as a variable still checks"
        (status "lemma general: shows beacon p \u{21D2} beacon p by iprover" = Some Theory_loader.Passed);
      let refused label claim =
        match status ("lemma ident: shows q \u{21D2} q\nproof -\n  " ^ claim ^ "\n  show ?thesis by iprover\nqed") with
        | Some (Theory_loader.Failed diagnostic) ->
            check_eq (label ^ ": the code") ~show:Fun.id "term.hidden_constant" (Diagnostic.code_name diagnostic.code);
            check_eq (label ^ ": at the name") ~show:Fun.id "beacon" (Source.slice diagnostic.primary);
            check (label ^ ": naming the declaring theory: " ^ diagnostic.message)
              (Text.contains diagnostic.message "Lib declares a constant \u{201C}beacon\u{201D}")
        | _ -> check (label ^ " is refused") false in
      refused "a have" "have h: beacon p \u{21D2} beacon p by iprover";
      (* The claim is refused before its proof, which names no fact, is read. *)
      refused "a have whose proof would fail" "have h: beacon p = p\n    by (rule no_such_fact)";
      refused "an obtain" "obtain r where beacon r = r by iprover";
      refused "an assume" "assume h: beacon q";
      (match status "lemma ident: shows q \u{21D2} q\nproof -\n  have h: beacon q \u{21D2} beacon q for beacon : prop \u{2192} prop by iprover\n  show ?thesis by iprover\nqed" with
       | Some Theory_loader.Passed -> check "a variable the claim declares may share the name" true
       | Some (Theory_loader.Failed diagnostic) -> check ("a variable the claim declares may share the name: " ^ diagnostic.message) false
       | _ -> check "a variable the claim declares may share the name" false));
  run "a nested argument whose container a theory the ancestry lacks registers names that theory" (fun () ->
      (* [Boxes] registers the container of [Box]'s boxes, and nothing [Root]
         imports reaches it: the authority indexes the registration, so a
         datatype of [Root] nested in boxes is refused with the theory to
         import, and once it is imported, accepted. *)
      let files root = [
        "Box", "theory Box where\n/// A box.\ndata box α = Box α\n";
        "Boxes", "theory Boxes where\nimport Box\nopen import Function.Basic\nimport Relation.Basic as Relation\n\
                  deriving (map, member, every, Relation.related) for Box.box\n";
        "Root", "theory Root where\nimport Box\n" ^ root ^ "/// Trees in boxes.\ndata tree = Leaf | Node (Box.box tree)\n"] in
      (* The library supplies the derivations of the operations. *)
      let library = Graded_editor.Workspace.create "../src/mathematics" in
      let load ?(loaded = ["Boxes"]) root =
        let read name = match List.assoc_opt (Theory_name.to_string name) (files root) with
          | Some text -> Ok (source (Theory_name.to_string name) 1 text)
          | None -> Graded_editor.Workspace.read library name in
        let authority = Theory_loader.authority ~source_exists:(fun name -> Result.is_ok (read name)) base in
        List.iter (fun name -> ignore (success (Theory_loader.shared_load authority ~read (theory_name name)))) loaded;
        let workspace = Theory_loader.workspace authority ~read in
        workspace, Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Root") in
      let workspace, refused = load "" in
      check_eq "the workspace indexes the theory registering the container, not the one declaring the type"
        ~show:(String.concat ", ")
        ["Boxes"] (List.map Theory_name.to_string (workspace.containers (theory_name "Root") "Box.box"));
      (match refused with
       | Error diagnostic ->
           check ("the refusal names the import: " ^ diagnostic.message)
             (Text.contains diagnostic.message
                "no certified container for Box.box is in scope: Boxes registers one, which is not imported here: import it")
       | Ok _ -> check "a datatype nested in boxes without their container is refused" false);
      (match snd (load ~loaded:[] "") with
       | Error diagnostic ->
           check ("a theory the authority has not checked is not named: " ^ diagnostic.message)
             (not (Text.contains diagnostic.message "Boxes")
              && Text.contains diagnostic.message "derive or register its container")
       | Ok _ -> check "refused without the container" false);
      (match snd (load "import Boxes\n") with
       | Ok _ -> ()
       | Error diagnostic -> check ("the import it names is all the declaration needs: " ^ diagnostic.message) false));
  run "a name read as a variable where a theory the ancestry lacks declares a constant is reported" (fun () ->
      (* [Lib] is checked in the workspace but nothing [Root] imports reaches
         it: the authority knows its constants, so a compound name that [Root]
         leaves unbound is reported with the theory that declares it. *)
      let lib = "theory Lib where\ndef beacon_light : prop \u{2192} prop where beacon_light p = p\n\
                 def beacon : prop \u{2192} prop where beacon p = p\n" in
      let files root = [
        "Lib", lib;
        "Dependant", "theory Dependant where\nimport Root\ndef dependant_mark : prop \u{2192} prop where dependant_mark p = p\n";
        "Root", "theory Root where\n" ^ root ^ "\n"] in
      let warned ?(loaded = ["Lib"]) ?(gone = []) root =
        let source_exists name = List.mem_assoc (Theory_name.to_string name) (files root) && not (List.mem (Theory_name.to_string name) gone) in
        let authority = Theory_loader.authority ~source_exists base in
        let read name = match List.assoc_opt (Theory_name.to_string name) (files root) with
          | Some text -> Ok (source (Theory_name.to_string name) 1 text)
          | None -> Error "missing" in
        List.iter (fun name -> ignore (success (Theory_loader.shared_load authority ~read (theory_name name)))) loaded;
        let read name = if List.mem (Theory_name.to_string name) gone then Error "gone" else read name in
        let warnings = ref [] and lock = Mutex.create () in
        let on_activity = function
          | Theory_loader.Warned (name, warning) when Theory_name.to_string name = "Root" ->
              Mutex.protect lock (fun () -> warnings := warning :: !warnings)
          | _ -> () in
        ignore (Theory_loader.shared_load ~jobs:1 ~on_activity authority ~read (theory_name "Root"));
        List.rev !warnings in
      let general name = "lemma general: shows " ^ name ^ " p = p by refl" in
      (match warned (general "beacon_light") with
       | [warning] ->
           check_eq "the warning is the hidden constant's" ~show:Fun.id "term.hidden_constant" (Diagnostic.code_name warning.code);
           check_eq "it is at the name" ~show:Fun.id "beacon_light" (Source.slice warning.primary);
           check_eq "it names the declaring theory" ~show:Fun.id
             "\u{201C}beacon_light\u{201D} is bound as a variable here; Lib declares a constant \u{201C}beacon_light\u{201D}: import it to use the constant"
             warning.message
       | found -> check (Printf.sprintf "one warning, not %d" (List.length found)) false);
      check "a variable whose type no constant of that name fits is not reported"
        (warned "lemma general: shows beacon_light p q" = []);
      check "the variables of a definition's equations are deliberate, so are not reported"
        (warned "def user_apply : (prop \u{2192} prop) \u{2192} prop \u{2192} prop where user_apply beacon_light p = beacon_light p" = []);
      check "a single word is an ordinary variable name, not reported"
        (warned (general "beacon") = []);
      check "a theory the authority has not checked is not named" (warned ~loaded:[] (general "beacon_light") = []);
      check "a theory the workspace no longer has is not named"
        (warned ~gone:["Lib"] (general "beacon_light") = []);
      (let authority = Theory_loader.authority base in
       let read name = match List.assoc_opt (Theory_name.to_string name) (files "") with
         | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
       ignore (success (Theory_loader.shared_load authority ~read (theory_name "Dependant")));
       let named asking = (Theory_loader.workspace authority ~read).constants (theory_name asking) "dependant_mark"
                          |> List.map (fun (_, owner, _) -> Theory_name.to_string owner) in
       check_eq "a theory importing the asking one cannot be imported by it" ~show:(String.concat ", ") [] (named "Root");
       check_eq "a theory not importing the asking one can" ~show:(String.concat ", ") ["Dependant"] (named "Lib"));
      check "a fixed variable shadows the constant without a warning"
        (warned "lemma general: fixes beacon_light : prop \u{2192} prop shows beacon_light p = p by refl" = []);
      let after_import = warned ~loaded:[] "open import Lib\nlemma general: shows beacon_light p = p by refl" in
      check "an import makes the constant visible, with nothing to report" (after_import = []);
      (* The same holds for a type, which an unknown name makes a type variable. *)
      let types text =
        let files = ["Lib", "theory Lib where\ndata holder_kind = Wrapped nat\ndata kind = Plain nat\n";
                     "Root", "theory Root where\n" ^ text ^ "\n"] in
        let authority = Theory_loader.authority ~source_exists:(fun name -> List.mem_assoc (Theory_name.to_string name) files) base in
        let read name = match List.assoc_opt (Theory_name.to_string name) files with
          | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
        ignore (success (Theory_loader.shared_load authority ~read (theory_name "Lib")));
        let warnings = ref [] and lock = Mutex.create () in
        let on_activity = function
          | Theory_loader.Warned (name, warning) when Theory_name.to_string name = "Root" ->
              Mutex.protect lock (fun () -> warnings := warning :: !warnings)
          | _ -> () in
        ignore (Theory_loader.shared_load ~jobs:1 ~on_activity authority ~read (theory_name "Root"));
        List.rev !warnings in
      (match types "lemma general: fixes x : holder_kind shows x = x by refl" with
       | [warning] ->
           check_eq "a type of a theory never imported is reported" ~show:Fun.id
             "\u{201C}holder_kind\u{201D} is bound as a type variable here; Lib declares a type \u{201C}holder_kind\u{201D}: import it to use the type"
             warning.message
       | found -> check (Printf.sprintf "one type warning, not %d" (List.length found)) false);
      check "a single-word type name is an ordinary type variable, not reported"
        (types "lemma general: fixes x : kind shows x = x by refl" = []);
      (* A republished theory replaces what it declared. *)
      let authority = Theory_loader.authority base in
      let changed = ref false in
      let read name = match Theory_name.to_string name with
        | "Lib" -> Ok (source "Lib" (if !changed then 2 else 1)
                         (if !changed then "theory Lib where\ndef beacon_dark : prop \u{2192} prop where beacon_dark p = p\n" else lib))
        | _ -> Error "missing" in
      let elsewhere written = (Theory_loader.workspace authority ~read).constants (theory_name "Root") written
                              |> List.map (fun (constant, owner, _) -> Ident.to_string constant ^ " in " ^ Theory_name.to_string owner) in
      ignore (success (Theory_loader.shared_load authority ~read (theory_name "Lib")));
      check_eq "a published theory's constants are indexed" ~show:(String.concat ", ") ["Lib.beacon_light in Lib"] (elsewhere "beacon_light");
      changed := true;
      ignore (success (Theory_loader.shared_load authority ~read (theory_name "Lib")));
      check_eq "a constant the theory no longer declares is forgotten" ~show:(String.concat ", ") [] (elsewhere "beacon_light");
      check_eq "a constant it now declares is known" ~show:(String.concat ", ") ["Lib.beacon_dark in Lib"] (elsewhere "beacon_dark"));
  run "a constant generated to build a declaration is never the constant a variable meant" (fun () ->
      (* [Lib]'s datatype has a recursion graph [flag.internal.graph] and
         [Lib] a constant [beacon], neither visible in [Root]; a variable
         named [graph] there is reported for neither, one named [beacon]
         for the constant. Each is applied, as the constants are, so that
         its type is no reason to pass it over. The same holds when [Lib] is imported unopened. *)
      let observe root lib_import =
        let files = [
          "Lib", "theory Lib where\ndata flag = On | Off nat\ndef beacon : prop \u{2192} prop where beacon p = p\n";
          "Between", "theory Between where\nimport Lib\n";
          "Root", "theory Root where\n" ^ lib_import ^ "\n" ^ root ^ "\n"] in
        let read name = match List.assoc_opt (Theory_name.to_string name) files with
          | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
        let warnings = ref [] and lock = Mutex.create () in
        let on_activity = function
          | Theory_loader.Warned (name, warning) when Theory_name.to_string name = "Root" ->
              Mutex.protect lock (fun () -> warnings := warning :: !warnings)
          | _ -> () in
        ignore (Theory_loader.check ~jobs:1 ~on_activity (Theory_loader.create base) ~read (theory_name "Root"));
        List.map (fun (warning : Diagnostic.t) -> Source.slice warning.primary) !warnings in
      List.iter (fun lib_import ->
          check_eq ("a variable named like a generated constant is not reported, with " ^ lib_import)
            ~show:(String.concat ", ") [] (observe "lemma general: shows graph x = graph x by refl" lib_import);
          check_eq ("a variable named like an interface constant still is, with " ^ lib_import)
            ~show:(String.concat ", ") ["beacon"] (observe "lemma general: shows beacon p = beacon p by refl" lib_import))
        ["import Between"; "import Lib"]);
  run "a cancelled check keeps the theories it finished" (fun () ->
      (* Aslow precedes B in canonical order and never finishes, so B and
         its import A finish behind it; the check is then cancelled. *)
      let authority = Theory_loader.authority base in
      let files = [
        "A", source "A" 1 "theory A where lemma identity: shows p ⇒ p by iprover ";
        "Aslow", source "Aslow" 1 "theory Aslow where ";
        "B", source "B" 1 "theory B where import A ";
        "R", source "R" 1 "theory R where import B import Aslow "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let backend control _ _ document =
        if Theory_name.to_string document.Theory_syntax.name = "Aslow" then (
          let deadline = patient_deadline () in
          while true do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "the check was never cancelled";
            Unix.sleepf 0.001
          done);
        Ok None in
      let finished = Atomic.make false in
      let on_activity = function
        | Theory_loader.Finished name when Theory_name.to_string name = "B" -> Atomic.set finished true
        | _ -> () in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> Atomic.get finished)} in
      let cancelled = match Theory_loader.shared_check ~jobs:2 ~backend:(Theory_document.backend backend) ~on_activity ~control ~proposals:[] authority ~read [theory_name "R"] with
        | exception Search_control.Cancelled -> true
        | _ -> false in
      check "the check is cancelled" cancelled;
      let observed = List.filter_map (fun (observation : Theory_loader.observation) ->
          if Option.is_some observation.outcome then Some (Theory_name.to_string observation.name) else None)
          (Theory_loader.observations authority) in
      check ("the finished theories are retained: " ^ String.concat ", " observed)
        (List.sort compare observed = ["A"; "B"]));
  run "checks and loads proceed while another load is mid-check" (fun () ->
      (* The editor's load stays in its check of Held until released; a
         preparation and another load meanwhile take their snapshots,
         check, and publish, without waiting for it. *)
      let authority = Theory_loader.authority base in
      let checking = Atomic.make false and release = Atomic.make false in
      let files = [
        "Held", source "Held" 1 "theory Held where lemma identity: shows p ⇒ p by iprover ";
        "C", source "C" 1 "theory C where lemma identity: shows p ⇒ p by iprover ";
        "D", source "D" 1 "theory D where import C "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let backend control _ _ document =
        if Theory_name.to_string document.Theory_syntax.name = "Held" then (
          Atomic.set checking true;
          let deadline = patient_deadline () in
          while not (Atomic.get release) do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "the held check was never released";
            Unix.sleepf 0.001
          done);
        Ok None in
      let finished = Atomic.make false in
      let editor = Domain.spawn (fun () ->
          let loaded = Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend) ~requester:"the editor" authority ~read (theory_name "Held") in
          Atomic.set finished true;
          loaded) in
      Fun.protect ~finally:(fun () -> Atomic.set release true) (fun () ->
          let deadline = patient_deadline () in
          while not (Atomic.get checking) do
            if Deadline.expired deadline then failwith "the editor's load never began its check";
            Unix.sleepf 0.001
          done;
          (* Were either to wait for the editor's load, it would wait until
             the deadline, and be cancelled. *)
          let deadline = patient_deadline () in
          let control = Search_control.start {Search_control.default with cancelled = (fun () -> Deadline.expired deadline)} in
          let waited = ref [] in
          let on_activity = function Theory_loader.Waiting holder -> waited := holder :: !waited | _ -> () in
          check "a preparation checks while the editor's load is mid-check"
            (match Theory_loader.shared_check ~jobs:1 ~control ~on_activity ~proposals:[theory_name "D"] authority ~read [theory_name "D"] with
             | Ok [_, Ok _] -> true | _ -> false);
          check "another load checks while the editor's load is mid-check"
            (Result.is_ok (Theory_loader.shared_load ~jobs:1 ~control ~on_activity authority ~read (theory_name "C")));
          check ("neither waited for the editor: " ^ String.concat ", " !waited)
            (not (List.exists (fun holder -> String.starts_with ~prefix:"the editor" holder) !waited));
          check "the editor's load is still checking" (not (Atomic.get finished)));
      check "the editor's load completes" (Result.is_ok (Domain.join editor));
      let retained = List.filter_map (fun (observation : Theory_loader.observation) ->
          if Option.is_some observation.outcome then Some (Theory_name.to_string observation.name) else None)
          (Theory_loader.observations authority) in
      check ("every load published what it checked: " ^ String.concat ", " retained)
        (List.sort compare retained = ["C"; "Held"]));
  run "overlapping loads check a shared theory once" (fun () ->
      let authority = Theory_loader.authority base in
      let files = [
        "Ancestor", source "Ancestor" 1 "theory Ancestor where lemma identity: shows p ⇒ p by iprover ";
        "Left", source "Left" 1 "theory Left where import Ancestor ";
        "Right", source "Right" 1 "theory Right where import Ancestor "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      (* The first load's check of the ancestor lasts until the second
         awaits it; were the second to wait for the first instead, neither
         would finish before the deadline. *)
      let checks = Atomic.make 0 and awaited = Atomic.make None in
      let backend control _ _ document =
        if Theory_name.to_string document.Theory_syntax.name = "Ancestor" then (
          ignore (Atomic.fetch_and_add checks 1);
          let deadline = patient_deadline () in
          while Option.is_none (Atomic.get awaited) do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "the second load never awaited the ancestor";
            Unix.sleepf 0.001
          done);
        Ok None in
      let on_activity = function
        | Theory_loader.Awaiting (name, requester) when Theory_name.to_string name = "Ancestor" -> Atomic.set awaited (Some requester)
        | _ -> () in
      let left = Domain.spawn (fun () ->
          Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend) ~requester:"the editor" authority ~read (theory_name "Left")) in
      let deadline = patient_deadline () in
      while Atomic.get checks = 0 do
        if Deadline.expired deadline then failwith "the first load never reached the ancestor";
        Unix.sleepf 0.001
      done;
      let right = Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend) ~on_activity authority ~read (theory_name "Right") in
      let left = Domain.join left in
      check "both loads complete" (Result.is_ok left && Result.is_ok right);
      check "the ancestor is checked once" (Atomic.get checks = 1);
      check_eq "the wait names whose check it awaits" ~show:(Option.value ~default:"none") (Some "the editor")
        (Atomic.get awaited);
      let ancestor = function
        | Ok (_, (entry : Theory_loader.entry)) -> Some (List.assoc (theory_name "Ancestor") entry.dependencies)
        | Error _ -> None in
      check "both depend on one ancestor"
        (match ancestor left, ancestor right with Some a, Some b -> a == b | _ -> false));
  run "an awaited load following a speculative check awaits that check's load" (fun () ->
      let authority = Theory_loader.authority base in
      let files = [
        "Ancestor", source "Ancestor" 1 "theory Ancestor where lemma identity: shows p ⇒ p by iprover ";
        "Left", source "Left" 1 "theory Left where import Ancestor ";
        "Right", source "Right" 1 "theory Right where import Ancestor "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let checks = Atomic.make 0 and awaited = Atomic.make false in
      let backend control _ _ document =
        if Theory_name.to_string document.Theory_syntax.name = "Ancestor" then (
          ignore (Atomic.fetch_and_add checks 1);
          let deadline = patient_deadline () in
          while not (Atomic.get awaited) do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "the second load never awaited the ancestor";
            Unix.sleepf 0.001
          done);
        Ok None in
      let on_activity = function
        | Theory_loader.Awaiting (name, _) when Theory_name.to_string name = "Ancestor" -> Atomic.set awaited true
        | _ -> () in
      let speculative = Theory_scheduler.speculative () in
      let left = Domain.spawn (fun () -> Theory_scheduler.within speculative (fun () ->
          Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend) ~requester:"the editor" authority ~read
            (theory_name "Left"))) in
      let deadline = patient_deadline () in
      while Atomic.get checks = 0 do
        if Deadline.expired deadline then failwith "the first load never reached the ancestor";
        Unix.sleepf 0.001
      done;
      check "the editor's load starts speculative" (not (Theory_scheduler.is_awaited speculative));
      let right = Theory_scheduler.within (Theory_scheduler.awaited ()) (fun () ->
          Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend) ~on_activity authority ~read
            (theory_name "Right")) in
      let left = Domain.join left in
      check "both loads complete" (Result.is_ok left && Result.is_ok right);
      check "the ancestor is checked once" (Atomic.get checks = 1);
      check "the awaited follower made the leading load awaited" (Theory_scheduler.is_awaited speculative));
  run "overlapping loads stopped by one failure report the same prefix" (fun () ->
      let authority = Theory_loader.authority base in
      let read name = if Theory_name.to_string name <> "Broken" then Error "missing"
        else Ok (source "Broken" 1 "theory Broken where data local = Here nat lemma false: shows ⊥ proof - qed ") in
      let checks = Atomic.make 0 and awaited = Atomic.make false in
      let backend control _ _ _ =
        ignore (Atomic.fetch_and_add checks 1);
        let deadline = patient_deadline () in
        while not (Atomic.get awaited) do
          Search_control.poll control;
          if Deadline.expired deadline then failwith "the second load never awaited the check";
          Unix.sleepf 0.001
        done;
        Ok None in
      let load ?on_activity () =
        let prefix = ref None in
        ignore (Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend) ?on_activity ~on_failure:(fun p -> prefix := Some p)
                  authority ~read (theory_name "Broken"));
        !prefix in
      let first = Domain.spawn (fun () -> load ()) in
      let deadline = patient_deadline () in
      while Atomic.get checks = 0 do
        if Deadline.expired deadline then failwith "the first load never began its check";
        Unix.sleepf 0.001
      done;
      let second = load ~on_activity:(function Theory_loader.Awaiting _ -> Atomic.set awaited true | _ -> ()) () in
      let first = Domain.join first in
      check "the failing theory is checked once" (Atomic.get checks = 1);
      check "both loads report one prefix" (match first, second with
          | Some a, Some b -> a == b
          | _ -> false));
  run "a load does not clobber what another published meanwhile" (fun () ->
      (* The editor's load of Root, over A, lasts until released; meanwhile
         A changes and another load publishes the new A and B. *)
      let authority = Theory_loader.authority base in
      let a = Atomic.make (source "A" 1 "theory A where data flag = Off | On nat ") in
      let read name = match Theory_name.to_string name with
        | "A" -> Ok (Atomic.get a)
        | "B" -> Ok (source "B" 1 "theory B where lemma identity: shows p ⇒ p by iprover ")
        | "Root" -> Ok (source "Root" 1 "theory Root where import A ")
        | _ -> Error "missing" in
      let checking = Atomic.make false and release = Atomic.make false in
      let backend control _ _ document =
        if Theory_name.to_string document.Theory_syntax.name = "Root" then (
          Atomic.set checking true;
          let deadline = patient_deadline () in
          while not (Atomic.get release) do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "the editor's check was never released";
            Unix.sleepf 0.001
          done);
        Ok None in
      let editor = Domain.spawn (fun () ->
          Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend) ~requester:"the editor" authority ~read (theory_name "Root")) in
      let newer = Fun.protect ~finally:(fun () -> Atomic.set release true) (fun () ->
          let deadline = patient_deadline () in
          while not (Atomic.get checking) do
            if Deadline.expired deadline then failwith "the editor's load never reached Root";
            Unix.sleepf 0.001
          done;
          Atomic.set a (source "A" 2 "theory A where data flag = Off | On | Other nat ");
          ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "B")));
          snd (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "A")))) in
      ignore (success (Domain.join editor));
      let published = List.filter_map (fun (observation : Theory_loader.observation) ->
          Option.map (fun theory -> Theory_name.to_string observation.name, theory) observation.outcome)
          (Theory_loader.observations authority) in
      check "the newer A is still published" (match List.assoc_opt "A" published with
          | Some theory -> theory == newer.theory | None -> false);
      check "B, published meanwhile, is kept" (List.mem_assoc "B" published);
      check "Root, checked over the superseded A, is not published" (not (List.mem_assoc "Root" published));
      let steps = ref [] in
      ignore (success (Theory_loader.shared_load ~jobs:1 ~on_steps:(fun n -> steps := n :: !steps) authority ~read (theory_name "A")));
      check "the newer A is reused as published" (!steps = [0]));
  run "every command of a theory is reported as it begins, with where it is" (fun () ->
      let root = source "Root" 1
          "theory Root where\nlemma first: shows p ⇒ p by iprover\nlemma second: shows q ⇒ q by iprover\n" in
      let read name = if Theory_name.to_string name = "Root" then Ok root else Error "missing" in
      let commands = ref [] in
      let on_activity = function
        | Theory_loader.Commands (_, checked, next) ->
            commands := (checked, Option.map (fun range -> (Source.position root range.Source.start).line) next) :: !commands
        | _ -> () in
      ignore (success (Theory_loader.load ~jobs:1 ~on_activity (Theory_loader.create base) ~read (theory_name "Root")));
      check_eq "each command is announced before it is checked, and the end after the last"
        ~show:(fun reported -> String.concat "; " (List.map (fun (checked, line) ->
            Printf.sprintf "%d at %s" checked (match line with Some line -> string_of_int line | None -> "end")) reported))
        [0, Some 1; 1, Some 2; 2, None] (List.rev !commands));
  run "only a requested theory is checked with its proofs observed, the others when asked" (fun () ->
      let proofs = "lemma identity: shows p ⇒ p by (intro; assumption)\nlemma second: shows q ⇒ q by (intro; assumption)\n" in
      let a = ref (source "A" 1 ("theory A where\n" ^ proofs)) in
      let root = source "Root" 1 "theory Root where\nimport A\nlemma again: shows r ⇒ r by (intro; assumption)\n" in
      let read name = match Theory_name.to_string name with "A" -> Ok !a | "Root" -> Ok root | _ -> Error "missing" in
      let snapshots (entry : Theory_loader.entry) =
        List.concat_map (fun (result : Theory_document.result) -> Theory_document.snapshots result.proof) (Option.get (Theory_loader.checked entry)).results in
      (* The observations of a theory checked as the requested one. *)
      let direct () =
        let _, entry = success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (theory_name "A")) in
        snapshots entry in
      let describe snapshots = List.map (fun (snapshot : Proof_check.snapshot) ->
          snapshot.range.start, snapshot.range.stop, snapshot.proof.start, snapshot.proof.stop, snapshot.focused, List.length snapshot.goals) snapshots in
      let expected = describe (direct ()) in
      check "a proof is observed" (expected <> []);
      let cache, importer = success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (theory_name "Root")) in
      let dependency = List.assoc (theory_name "A") (Theory_loader.entries cache) in
      let pending (entry : Theory_loader.entry) = List.exists (fun (result : Theory_document.result) -> Theory_document.pending result.proof)
          (Option.get (Theory_loader.checked entry)).results in
      check "the requested theory is observed as it is checked" (snapshots importer <> [] && not (pending importer));
      check "a theory it imports is not" (pending dependency);
      check "a theory it imports gives the observations it would have as the requested theory"
        (describe (snapshots dependency) = expected);
      check "after which it is" (not (pending dependency));
      check "and the same ones again" (describe (snapshots dependency) = expected);
      check "its theorems and declarations do not depend on them"
        (List.length (List.filter_map (fun (result : Theory_document.result) -> result.theorem) (Option.get (Theory_loader.checked dependency)).results) = 2
         && (Theory.fact importer.theory (id "A.second")).theorems <> []);
      (* Documentation above the header moves every command: the observations of the reused ones are moved too. *)
      a := source "A" 2 ("/// Moved down.\ntheory A where\n" ^ proofs);
      let expected = describe (direct ()) in
      let cache, shifted = success (Theory_loader.load ~jobs:1 cache ~read (theory_name "Root")) in
      ignore shifted;
      let dependency = List.assoc (theory_name "A") (Theory_loader.entries cache) in
      check "an edited theory's unchanged commands are still not observed" (pending dependency);
      check "an edited theory's observations are those of its new text" (describe (snapshots dependency) = expected));

  run "a proposal check verifies its unchanged imports and declines the edited target and its dependants" (fun () ->
      let sessions = ref [] in
      let verifier (input : Theory_loader.verification_input) =
        sessions := Theory_name.to_string input.verification_document.name :: !sessions;
        Some Theory_loader.{observe_proved = ignore; complete_theory = ignore; close_verification = ignore;
          image = None; interface = None; exportable = false; install_exported = (fun ~linked:_ _ _ -> None); install = (fun _ _ -> None)} in
      let read name = match Theory_name.to_string name with
        | "Base" -> Ok (source "Base" 1 "theory Base where lemma known: shows ⊤ by truth")
        | "Edited" -> Ok (source "Edited" 2 "theory Edited where import Base lemma changed: shows ⊤ by truth")
        | "Above" -> Ok (source "Above" 1 "theory Above where import Edited lemma later: shows ⊤ by truth")
        | _ -> Error "missing" in
      let authority = Theory_loader.authority ~verifier base in
      let outcomes = success (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Edited"] authority ~read [theory_name "Edited"; theory_name "Above"]) in
      check "the proposal and its dependant check" (List.for_all (fun (_, outcome) -> Result.is_ok outcome) outcomes);
      check_eq "only the unchanged import has a verification session" ~show:(String.concat ", ") ["Base"] (List.rev !sessions);
      sessions := [];
      ignore (success (Theory_loader.shared_load ~jobs:1 ~publish:false (Theory_loader.authority ~verifier base) ~read (theory_name "Above")));
      check_eq "a private load verifies everything beneath its root" ~show:(String.concat ", ") ["Base"; "Edited"] (List.rev !sessions));

  run "the warm cache keeps the most recently used entries within its retention" (fun () ->
      let read name =
        let name = Theory_name.to_string name in
        if String.starts_with ~prefix:"Recent" name then Ok (source name 1 ("theory " ^ name ^ " where def value : prop where value = ⊤"))
        else Error "missing" in
      let authority = Theory_loader.authority ~retention:4 base in
      let weak = Weak.create 5 in
      let load index =
        let _, entry = success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name ("Recent" ^ string_of_int index))) in
        Weak.set weak index (Some entry.theory) in
      let populate () =
        for index = 0 to 3 do load index done;
        (* Reusing the oldest entry makes it the most recently used. *)
        load 0;
        load 4 in
      populate ();
      Domain_cache.clear (); (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      check_eq "the retention bounds the strongly owned entries" ~show:string_of_int 4 (Theory_loader.cache_usage authority).hot;
      check "a reused entry is kept" (Weak.check weak 0);
      check "the least recently used entry is evicted" (not (Weak.check weak 1));
      check "more recently published entries are kept" (Weak.check weak 2 && Weak.check weak 3 && Weak.check weak 4));

  run "the warm cache evicts a theory nothing warm imports, never an import a warm theory still holds" (fun () ->
      let read name = match Theory_name.to_string name with
        | "Bottom" -> Ok (source "Bottom" 1 "theory Bottom where def low : prop where low = ⊤")
        | "Middle" -> Ok (source "Middle" 1 "theory Middle where import Bottom def mid : prop where mid = ⊤")
        | "Summit" -> Ok (source "Summit" 1 "theory Summit where import Middle def high : prop where high = ⊤")
        | "Aside" -> Ok (source "Aside" 1 "theory Aside where def apart : prop where apart = ⊤")
        | _ -> Error "missing" in
      let authority = Theory_loader.authority ~retention:3 base in
      let weak = Weak.create 2 in
      let populate () =
        let _, summit = success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Summit")) in
        Weak.set weak 0 (Some summit.theory);
        check_eq "a theory and its imports are owned together" ~show:string_of_int 3 (Theory_loader.cache_usage authority).hot;
        ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Aside"))) in
      populate ();
      Domain_cache.clear (); (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      check_eq "the retention still bounds the owned entries" ~show:string_of_int 3 (Theory_loader.cache_usage authority).hot;
      check "the theory nothing imports went, though its imports were used before it" (not (Weak.check weak 0)));

  run "an unrelated load leaves evicted theory metadata weak" (fun () ->
      let authority = Theory_loader.authority ~retention:1 base in
      let read name = match Theory_name.to_string name with
        | ("Retired" | "Warm" | "Pending") as key ->
            Ok (source key 1 ("theory " ^ key ^ " where def value : prop where value = ⊤"))
        | _ -> Error "missing" in
      let load ?backend name =
        snd (success (Theory_loader.shared_load ~jobs:1 ?backend authority ~read (theory_name name))) in
      let weak = Weak.create 1 in
      let owner = ref (Some (load "Retired").theory) in
      Weak.set weak 0 !owner;
      ignore (load "Warm");
      check_eq "one entry is kept hot" ~show:string_of_int 1 (Theory_loader.cache_usage authority).hot;
      let entered = Atomic.make false and released = Atomic.make false in
      let backend = Theory_document.backend (fun control _ _ _ ->
          Atomic.set entered true;
          let deadline = patient_deadline () in
          while not (Atomic.get released) do
            Search_control.poll control;
            if Deadline.expired deadline then failwith "pending load was never released";
            Unix.sleepf 0.001
          done;
          Ok None) in
      let pending = Domain.spawn (fun () -> load ~backend "Pending") in
      Fun.protect ~finally:(fun () ->
          Atomic.set released true;
          ignore (Domain.join pending)) (fun () ->
          let deadline = patient_deadline () in
          while not (Atomic.get entered) do
            if Deadline.expired deadline then failwith "pending load never reached checking";
            Unix.sleepf 0.001
          done;
          check "the retired theory was live when the load began" (Weak.check weak 0);
          owner := None;
          Domain_cache.clear (); Gc.full_major (); Gc.full_major ();
          check "the load does not hold the unrelated theory" (not (Weak.check weak 0))));

  run "the warm cache keeps what its estimated memory allows" (fun () ->
      let text name = "theory " ^ name ^ " where def value : prop where value = ⊤" in
      let read name =
        let name = Theory_name.to_string name in
        if String.starts_with ~prefix:"Sized" name then Ok (source name 1 (text name)) else Error "missing" in
      (* Room for two of these theories, each kept with its results, by
         whatever the estimate per byte of source is: measure one. *)
      let probe = Theory_loader.authority base in
      ignore (success (Theory_loader.shared_load ~jobs:1 probe ~read (theory_name "Sized9")));
      let one = (Theory_loader.cache_usage probe).hot_bytes in
      let authority = Theory_loader.authority ~retained_bytes:(2 * one + one / 2) base in
      let load index =
        snd (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name ("Sized" ^ string_of_int index)))) in
      let weak = Weak.create 4 in
      let populate () = for index = 0 to 3 do Weak.set weak index (Some (load index).theory) done in
      populate ();
      Domain_cache.clear (); (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      let usage = Theory_loader.cache_usage authority in
      check_eq "the estimate bounds the strongly owned entries" ~show:string_of_int 2 usage.hot;
      check "the least recently used entries are evicted" (not (Weak.check weak 0) && not (Weak.check weak 1));
      check "the most recent are kept" (Weak.check weak 2 && Weak.check weak 3);
      let small = Theory_loader.authority ~retained_bytes:1 base in
      ignore (success (Theory_loader.shared_load ~jobs:1 small ~read (theory_name "Sized0")));
      check_eq "the entry most recently used is kept whatever its size" ~show:string_of_int 1
        (Theory_loader.cache_usage small).hot);

  run "pressure relief evicts the least recently used quarter and keeps the latest roots" (fun () ->
      let read name =
        let name = Theory_name.to_string name in
        if String.starts_with ~prefix:"Pressure" name then Ok (source name 1 ("theory " ^ name ^ " where def value : prop where value = ⊤"))
        else Error "missing" in
      let authority = Theory_loader.authority base in
      let weak = Weak.create 40 in
      let populate () =
        for index = 0 to 39 do
          let _, entry = success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name ("Pressure" ^ string_of_int index))) in
          Weak.set weak index (Some entry.theory)
        done in
      populate ();
      let trimmed = Option.get (Theory_loader.relieve_pressure authority) in
      check_eq "a quarter of the hot entries go" ~show:string_of_int 10 trimmed.hot;
      check_eq "the rest stay owned" ~show:string_of_int 30 (Theory_loader.cache_usage authority).hot;
      Domain_cache.clear (); (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      check "the least recently used entries are released"
        (List.for_all (fun index -> not (Weak.check weak index)) (List.init 10 Fun.id));
      check "the others survive" (List.for_all (Weak.check weak) (List.init 30 (fun index -> index + 10)));
      let again = Option.get (Theory_loader.relieve_pressure authority) in
      check "relief continues incrementally, sparing the latest loads' roots"
        (again.hot = 8 && (Theory_loader.cache_usage authority).hot = 22
         && List.for_all (Weak.check weak) (List.init 16 (fun index -> index + 24))));

  run "cache usage reports hot and live canonical entries separately" (fun () ->
      let read name =
        let name = Theory_name.to_string name in
        if String.starts_with ~prefix:"Usage" name then Ok (source name 1 ("theory " ^ name ^ " where def value : prop where value = ⊤"))
        else Error "missing" in
      let authority = Theory_loader.authority ~retention:2 base in
      let held = List.init 4 (fun index ->
          snd (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name ("Usage" ^ string_of_int index))))) in
      Gc.full_major ();
      let usage = Theory_loader.cache_usage authority in
      check_eq "the authority owns its retention" ~show:string_of_int 2 usage.hot;
      check_eq "every entry a context still holds is live canonical metadata" ~show:string_of_int 4 usage.canonical;
      check_eq "each keeps its commands' results" ~show:string_of_int 4 usage.with_results;
      ignore (Sys.opaque_identity held));

  run "an edited umbrella over a cold import is checked once on the ordinary path" (fun () ->
      let read name = match Theory_name.to_string name with
        | "Cold" -> Ok (source "Cold" 1 "theory Cold where lemma known: shows ⊤ by truth")
        | "Warm" -> Ok (source "Warm" 1 "theory Warm where lemma other: shows ⊤ by truth")
        | "Umbrella" -> Ok (source "Umbrella" 2 "theory Umbrella where import Cold public import Warm public")
        | _ -> Error "missing" in
      let authority = Theory_loader.authority base in
      ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Warm")));
      let checking = ref [] in
      let on_activity = function Theory_loader.Checking name -> checking := Theory_name.to_string name :: !checking | _ -> () in
      let outcomes = success (Theory_loader.shared_check ~jobs:1 ~on_activity ~proposals:[theory_name "Umbrella"] authority ~read [theory_name "Umbrella"]) in
      check "the umbrella checks" (match outcomes with [_, Ok entry] -> List.length entry.dependencies = 2 | _ -> false);
      check_eq "the cold import and the umbrella are each checked once" ~show:(String.concat ", ") ["Cold"; "Umbrella"]
        (List.sort compare !checking));

  run "an import read at another revision of the same text is shared, a root only at its own" (fun () ->
      let text = "theory Shared where lemma known: shows ⊤ by truth" in
      let reader version name = match Theory_name.to_string name with
        | "Shared" -> Ok (source "Shared" version text)
        | ("Left" | "Right") as root -> Ok (source root 1 ("theory " ^ root ^ " where import Shared lemma more: shows ⊤ by truth"))
        | _ -> Error "missing" in
      let authority = Theory_loader.authority base in
      let checking = ref [] in
      let on_activity = function Theory_loader.Checking name -> checking := Theory_name.to_string name :: !checking | _ -> () in
      let _, left = success (Theory_loader.shared_load ~jobs:1 authority ~read:(reader 5) (theory_name "Left")) in
      let _, right = success (Theory_loader.shared_load ~jobs:1 ~on_activity authority ~read:(reader 0) (theory_name "Right")) in
      check_eq "the overlay's check of the import serves the disk reader" ~show:(String.concat ", ") ["Right"] !checking;
      check "both roots import the same theory"
        (List.assoc (theory_name "Shared") left.dependencies == List.assoc (theory_name "Shared") right.dependencies);
      let _, root = success (Theory_loader.shared_load ~jobs:1 authority ~read:(reader 0) (theory_name "Shared")) in
      check "a root reports its own revision"
        (match Theory_loader.checked root with Some checked -> Source.version checked.document.source = 0 | None -> false));

  run "a failing load is rejected with its first canonical failure and reports only its prefix" (fun () ->
      let read name = match Theory_name.to_string name with
        | "Bad" -> Ok (source "Bad" 1 "theory Bad where lemma good: shows ⊤ by truth lemma bad: shows ⊥ by truth")
        | "Good" -> Ok (source "Good" 1 "theory Good where lemma fine: shows ⊤ by truth")
        | "Later" -> Ok (source "Later" 1 "theory Later where import Good lemma fine: shows ⊤ by truth")
        | "Worse" -> Ok (source "Worse" 1 "theory Worse where lemma worse: shows ⊥ by truth")
        | "Root" -> Ok (source "Root" 1 "theory Root where import Bad import Later import Worse")
        | _ -> Error "missing" in
      List.iter (fun jobs ->
          let authority = Theory_loader.authority base in
          let prefixes = ref [] in
          let on_failure (prefix : Theory_document.prefix) = prefixes := Theory_name.to_string prefix.document.name :: !prefixes in
          (match Theory_loader.shared_load ~jobs ~on_failure authority ~read (theory_name "Root") with
           | Error diagnostic -> check "the first canonical failure rejects the load" (Source.uri diagnostic.primary.source = "file:///Bad.grd")
           | Ok _ -> check "the load fails" false);
          check_eq "only the first canonical failure reports its prefix" ~show:(String.concat ", ") ["Bad"] !prefixes) [1; 2]);

  run "a theory published by another load after the snapshot is reused without a pool task" (fun () ->
      let shared = source "Published" 1 "theory Published where lemma known: shows ⊤ by truth" in
      let read name = match Theory_name.to_string name with
        | "Published" -> Ok shared
        | "Root" -> Ok (source "Root" 1 "theory Root where import Published")
        | _ -> Error "missing" in
      let authority = Theory_loader.authority base in
      let concurrent = ref None and queued = ref [] in
      let on_activity = function
        | Theory_loader.Closure _ when Option.is_none !concurrent ->
            concurrent := Some (snd (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Published"))))
        | Queued name -> queued := Theory_name.to_string name :: !queued
        | _ -> () in
      let _, root = success (Theory_loader.shared_load ~jobs:2 ~on_activity authority ~read (theory_name "Root")) in
      check_eq "only the root takes a pool place" ~show:(String.concat ", ") ["Root"] !queued;
      check "the concurrently published theory is the one imported"
        (List.assoc (theory_name "Published") root.dependencies == (Option.get !concurrent).theory));

  run "an applied proposal is promoted to the canonical entry its importers reuse" (fun () ->
      let old_text = "theory Edited where import Base lemma old: shows ⊤ by truth"
      and new_text = "theory Edited where import Base lemma changed: shows ⊤ by truth" in
      let disk = ref old_text in
      let files name = match Theory_name.to_string name with
        | "Base" -> Ok (source "Base" 0 "theory Base where lemma known: shows ⊤ by truth")
        | "Above" -> Ok (source "Above" 0 "theory Above where import Edited lemma later: shows ⊤ by truth")
        | "Edited" -> Ok (source "Edited" 0 !disk)
        | _ -> Error "missing" in
      let proposed name = if Theory_name.to_string name = "Edited" then Ok (source "Edited" 1 new_text) else files name in
      let authority = Theory_loader.authority base in
      ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read:files (theory_name "Above")));
      let proposal = match success (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Edited"] authority ~read:proposed [theory_name "Edited"; theory_name "Above"]) with
        | (_, Ok entry) :: _ -> entry
        | _ -> failwith "the proposal did not check" in
      check_eq "an unapplied proposal is not promoted" ~show:string_of_int 0 (Theory_loader.promote_proposals authority ~read:files);
      let trimmed = Option.get (Theory_loader.relieve_pressure ~keep_proposals:true authority) in
      check "apply admission keeps the checked proposal, and the warm theories a recent root still holds"
        (trimmed.hot = 0 && trimmed.proposals = 0 && (Theory_loader.cache_usage authority).proposals = 1
         && (Theory_loader.cache_usage authority).hot = 3);
      disk := new_text;
      check_eq "the applied proposal is promoted" ~show:string_of_int 1 (Theory_loader.promote_proposals authority ~read:files);
      let checking = ref [] in
      let on_activity = function Theory_loader.Checking name -> checking := Theory_name.to_string name :: !checking | _ -> () in
      let _, above = success (Theory_loader.shared_load ~jobs:1 ~on_activity authority ~read:files (theory_name "Above")) in
      check_eq "an importer reuses the applied check" ~show:(String.concat ", ") ["Above"] !checking;
      check "over the proposal's theory" (List.assoc (theory_name "Edited") above.dependencies == proposal.theory);
      check_eq "a promoted proposal is no longer retained" ~show:string_of_int 0 (Theory_loader.cache_usage authority).proposals);

  run "an applied batch reuses the checked unchanged theory between two edited theories" (fun () ->
      let lower = theory_name "Lower" and upper = theory_name "Upper" and above = theory_name "Above" in
      let applied = ref false in
      let read ~edited name = match Theory_name.to_string name with
        | "Lower" -> Ok (source "Lower" 0 (if edited then
            "theory Lower where lemma changed: shows ⊤ by truth" else
            "theory Lower where lemma previous: shows ⊤ by truth"))
        | "Bridge" -> Ok (source "Bridge" 0 "theory Bridge where import Lower lemma bridge: shows ⊤ by truth")
        | "Upper" -> Ok (source "Upper" 0 (if edited then
            "theory Upper where import Bridge lemma changed: shows ⊤ by truth" else
            "theory Upper where import Bridge lemma previous: shows ⊤ by truth"))
        | "Above" -> Ok (source "Above" 0 "theory Above where import Upper lemma above: shows ⊤ by truth")
        | _ -> Error "missing" in
      let disk theory = read ~edited:!applied theory in
      let authority = Theory_loader.authority base in
      ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read:disk above));
      let outcomes = success (Theory_loader.shared_check ~jobs:1 ~proposals:[lower; upper] authority
          ~read:(read ~edited:true) [lower; upper; above]) in
      let checked name = success (Result.map_error fst (List.assoc name outcomes)) in
      let proposal = checked upper in
      let promoted () = Theory_loader.promote_proposals authority ~read:disk in
      check_eq "no checked proposal is promoted before application" ~show:string_of_int 0 (promoted ());
      applied := true;
      check_eq "both edited theories and their bridge are promoted" ~show:string_of_int 3 (promoted ());
      let checking = ref [] in
      let on_activity = function
        | Theory_loader.Checking name -> checking := Theory_name.to_string name :: !checking
        | _ -> () in
      let _, above_entry = success (Theory_loader.shared_load ~jobs:1 ~on_activity authority ~read:disk above) in
      check_eq "an unrelated downstream check is not kept as a proposal" ~show:(String.concat ", ") ["Above"] !checking;
      check "the new importer uses the previously checked upper theory"
        (List.assoc upper above_entry.dependencies == proposal.theory));

  (* A load that read a theory before an edit was applied, and finishes
     after it, may still publish what it checked: here the edit's proposal
     cannot be promoted, since another edit changed an import meanwhile.
     A later load of the new text must check it again, never take the old
     theory, and a new importer of the edited constant must check. *)
  run "a load that read the text an applied edit replaced serves no later load" (fun () ->
      let disk = Hashtbl.create 4 and disk_lock = Mutex.create () in
      let write name text = Mutex.protect disk_lock (fun () -> Hashtbl.replace disk name text) in
      let files name = match Mutex.protect disk_lock (fun () -> Hashtbl.find_opt disk (Theory_name.to_string name)) with
        | Some text -> Ok (source (Theory_name.to_string name) 0 text)
        | None -> Error "missing" in
      let edited = "theory Edited where import Lower def edited : prop → prop where edited p = p"
      and user = "theory User where open import Edited def used : prop where used = edited ⊤" in
      write "Lower" "theory Lower where lemma before: shows ⊤ by truth";
      write "Edited" "theory Edited where import Lower def edited : prop where edited = ⊤";
      let authority = Theory_loader.authority base in
      ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read:files (theory_name "Edited")));
      let proposed name = match Theory_name.to_string name with
        | "Edited" -> Ok (source "Edited" 1 edited)
        | "User" -> Ok (source "User" 1 user)
        | _ -> files name in
      ignore (success (Theory_loader.shared_check ~jobs:1 ~proposals:[theory_name "Edited"; theory_name "User"] authority
                         ~read:proposed [theory_name "Edited"; theory_name "User"]));
      write "Lower" "theory Lower where lemma after: shows ⊤ by truth";
      ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read:files (theory_name "Lower")));
      (* The stale load waits, having read the old text, until the edit is applied. *)
      let reached = Atomic.make false and released = Atomic.make false in
      let on_activity = function
        | Theory_loader.Checking name when Theory_name.to_string name = "Edited" ->
            Atomic.set reached true;
            let deadline = patient_deadline () in
            while not (Atomic.get released) do
              if Deadline.expired deadline then failwith "the stale load was never released";
              Unix.sleepf 0.001
            done
        | _ -> () in
      let stale = Domain.spawn (fun () ->
          Theory_loader.shared_load ~jobs:1 ~on_activity ~requester:"the stale load" authority ~read:files (theory_name "Edited")) in
      let deadline = patient_deadline () in
      while not (Atomic.get reached) do
        if Deadline.expired deadline then failwith "the stale load never checked the old text";
        Unix.sleepf 0.001
      done;
      write "Edited" edited; write "User" user;
      check_eq "the proposal over the superseded import is not promoted" ~show:string_of_int 0
        (Theory_loader.promote_proposals authority ~read:files);
      Atomic.set released true;
      ignore (success (Domain.join stale));
      let _, current = success (Theory_loader.shared_load ~jobs:1 authority ~read:files (theory_name "Edited")) in
      check "a later load takes the new text"
        (match Theory_loader.checked current with Some checked -> Source.text checked.document.source = edited | None -> false);
      check "with the new declaration, not the old proposition"
        (not (Kernel.type_equal (Theory.constant_interface current.theory (id "Edited.edited")) Kernel.prop_type));
      match success (Theory_loader.shared_check ~jobs:1 ~proposals:[] authority ~read:files [theory_name "User"]) with
      | [_, Ok _] -> ()
      | [_, Error (diagnostic, _)] -> check ("the new importer checks: " ^ Diagnostic.to_string diagnostic) false
      | _ -> check "one outcome" false);

  run "diagnostic owner lookups never read through the load's reader" (fun () ->
      let reads = ref [] in
      let read name =
        reads := Theory_name.to_string name :: !reads;
        match Theory_name.to_string name with
        | "Lib" -> Ok (source "Lib" 1 "theory Lib where def beacon_light : prop → prop where beacon_light p = p")
        | "Root" -> Ok (source "Root" 1 "theory Root where lemma general: shows beacon_light p = beacon_light p by (intro; refl)")
        | _ -> Error "missing" in
      let authority = Theory_loader.authority ~source_exists:(fun name -> Theory_name.to_string name = "Lib") base in
      ignore (success (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Lib")));
      reads := [];
      let warned = ref false in
      let on_activity = function Theory_loader.Warned (_, warning) -> warned := warning.code = Diagnostic.Term_hidden_constant | _ -> () in
      ignore (success (Theory_loader.shared_load ~jobs:1 ~on_activity authority ~read (theory_name "Root")));
      check "the hidden constant is reported" !warned;
      check "the declaring theory was never read for the diagnostic" (not (List.mem "Lib" !reads)));
  run "a consumed closure is handed over in import order and released as it goes" (fun () ->
      let read name = match Theory_name.to_string name with
        | "Lib" -> Ok (source "Lib" 1 "theory Lib where def lib : prop where lib = ⊤")
        | "Middle" -> Ok (source "Middle" 1 "theory Middle where import Lib def middle : prop where middle = ⊤")
        | "Root" -> Ok (source "Root" 1 "theory Root where import Middle def root : prop where root = ⊤")
        | _ -> Error "missing" in
      let seen = ref [] and lib = Weak.create 1 and released = ref false in
      let consumer name (checked : Theory_document.checked) =
        seen := Theory_name.to_string name :: !seen;
        match Theory_name.to_string name with
        | "Lib" -> Weak.set lib 0 (Some checked)
        | "Root" -> Gc.full_major (); released := not (Weak.check lib 0)
        | _ -> () in
      ignore (success (Theory_loader.consume ~jobs:1 (Theory_loader.create base) ~read (theory_name "Root") consumer));
      check_eq "each theory reaches the consumer once, after its imports" ~show:(String.concat " ")
        ["Lib"; "Middle"; "Root"] (List.rev !seen);
      check "a theory's checked result does not outlive its handover" !released);
  run "a check shows each theory to on_checked once, before its importers, and can release its document" (fun () ->
      let files = [
        "Lib", "theory Lib where def lib : prop where lib = ⊤";
        "Left", "theory Left where import Lib def west : prop where west = ⊤";
        "Right", "theory Right where import Lib def east : prop where east = ⊤";
        "Broken", "theory Broken where import Lib lemma wrong: shows ⊥ by truth";
        "Above", "theory Above where import Broken";
        "Root", "theory Root where import Left import Right import Above"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
      let imports = ["Left", ["Lib"]; "Right", ["Lib"]; "Lib", []] in
      List.iter (fun jobs ->
          List.iter (fun (release, release_name) ->
              let label text = Printf.sprintf "%s (%d jobs, release %s)" text jobs release_name in
              let lock = Mutex.create () and seen = ref [] in
              let on_checked name (checked : Theory_document.checked) =
                check (label "the document handed over is the theory's") (checked.document.name = name);
                Mutex.protect lock (fun () -> seen := Theory_name.to_string name :: !seen) in
              let loader, closure = success (Theory_loader.check ~jobs ~on_checked ~release
                                               (Theory_loader.create base) ~read (theory_name "Root")) in
              let order = List.rev !seen in
              check_eq (label "each theory that checked is seen once, and no other") ~show:(String.concat " ")
                ["Left"; "Lib"; "Right"] (List.sort compare order);
              List.iter (fun (name, before) ->
                  let position name = List.find_index (( = ) name) order in
                  List.iter (fun import -> check (label (import ^ " is seen before " ^ name)) (position import < position name)) before)
                imports;
              check (label "the failure and what it blocks are reported as ever")
                (List.for_all (fun (name, status) -> match Theory_name.to_string name, status with
                     | ("Broken"), Theory_loader.Failed _ | ("Above" | "Root"), Theory_loader.Blocked _
                     | ("Lib" | "Left" | "Right"), Theory_loader.Passed -> true
                     | _ -> false) closure);
              check (label "the returned entries keep what the release leaves")
                (List.for_all (fun (_, (entry : Theory_loader.entry)) -> match release, entry.held with
                     | Theory_loader.Keep, Whole checked -> checked.results <> []
                     | Results, Without_results checked -> checked.results = []
                     | Documents, Released -> true
                     | (Keep | Results | Documents), (Base | Whole _ | Without_results _ | Released) -> false)
                   (List.filter (fun (name, _) -> List.mem_assoc (Theory_name.to_string name) imports) (Theory_loader.entries loader)));
              (* A warm theory taken unchanged is seen too, unless its results
                 went; an import released to its results is taken without
                 checking it again, one released with its document is checked
                 again, and a released theory requested again is checked
                 again. *)
              seen := [];
              let checking = ref [] in
              let on_activity = function
                | Theory_loader.Checking name -> Mutex.protect lock (fun () -> checking := Theory_name.to_string name :: !checking)
                | _ -> () in
              ignore (success (Theory_loader.check ~jobs ~on_checked ~on_activity loader ~read (theory_name "Left")));
              check_eq (label "a recheck shows the theories it takes unchanged or checks") ~show:(String.concat " ")
                (match release with Results -> ["Left"] | Keep | Documents -> ["Left"; "Lib"]) (List.sort compare !seen);
              check_eq (label "a recheck checks only what it requests or what was released whole")
                ~show:(String.concat " ")
                (match release with Keep -> [] | Results -> ["Left"] | Documents -> ["Left"; "Lib"])
                (List.sort compare !checking))
            [Theory_loader.Keep, "keep"; Results, "results"; Documents, "documents"]) [1; 3];
      List.iter (fun jobs ->
          check (Printf.sprintf "an exception from on_checked ends the check (%d jobs)" jobs)
            (match Theory_loader.check ~jobs ~on_checked:(fun _ _ -> raise Exit) (Theory_loader.create base) ~read (theory_name "Left") with
             | _ -> false
             | exception Exit -> true)) [1; 2]);
  run "a check releasing whole keeps of each import only what importers read, and they join the same" (fun () ->
      (* A locale, its facts carried across an interpretation, notation and
         an umbrella re-exporting both: what an importer joins of each. *)
      let files = [
        "Lib", "theory Lib where\ndef lib_value : prop where lib_value = ⊤\n\
                notation lib_word : \"lib_word\" at 1001 = lib_value\n\
                locale Base = fixes p : prop assumes h : p where\n  lemma first: shows p by exact h\nend";
        "Mid", "theory Mid where\nopen import Lib\ncontext Lib.Base where\n  lemma later: shows p ∧ p by (split; exact h)\nend\n\
                interpretation Instance: Lib.Base (⊤) by truth\n\
                def mid_value : prop where mid_value = lib_word";
        "Umbrella", "theory Umbrella where\nimport Lib public\nimport Mid public";
        "Root", "theory Root where\nopen import Umbrella\n\
                 lemma unfolded: shows mid_value = lib_word by (simp add: mid_value.def)\n\
                 lemma carried: shows ⊤ ∧ ⊤ by (exact Instance.later)"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some text -> Ok (source (Theory_name.to_string name) 1 text) | None -> Error "missing" in
      let named = Hashtbl.create 8 in
      List.iter (fun (name, _) -> match read (theory_name name) with
          | Ok source -> Hashtbl.replace named (Source.identity source) (theory_name name)
          | Error _ -> ()) files;
      let digest checked = Theory_interface.digest ~imported:(fun source -> Hashtbl.find_opt named (Source.identity source)) checked in
      let checked release =
        let lock = Mutex.create () and seen = ref [] in
        let on_checked name (checked : Theory_document.checked) =
          Mutex.protect lock (fun () -> seen := (Theory_name.to_string name, checked) :: !seen) in
        let loader, closure = success (Theory_loader.check ~jobs:1 ~on_checked ~release (Theory_loader.create base) ~read
                                         (theory_name "Root")) in
        check "every theory passes" (List.for_all (fun (_, status) -> match status with
            | Theory_loader.Passed -> true | Failed _ | Blocked _ -> false) closure);
        loader, List.sort (fun (a, _) (b, _) -> compare a b) !seen in
      let _, kept = checked Theory_loader.Keep and loader, released = checked Theory_loader.Documents in
      let facts (checked : Theory_document.checked) =
        List.sort compare (List.map (fun (fact : Theory.fact) -> Ident.to_string fact.name) (Theory.facts checked.theory)) in
      List.iter2 (fun (name, kept) (_, released) ->
          check (name ^ " has the facts it has when every theory is kept") (facts kept = facts released);
          check (name ^ " has the interface it has when every theory is kept") (digest kept = digest released)) kept released;
      let entries = List.map (fun (name, entry) -> Theory_name.to_string name, entry) (Theory_loader.entries loader) in
      check "no import's entry outlives the theories importing it"
        (List.for_all (fun name -> not (List.mem_assoc name entries)) ["Lib"; "Mid"; "Umbrella"]);
      match List.assoc_opt "Root" entries with
      | Some ({held = Released; _} as entry) ->
          check "the requested theory's entry keeps none of the facts its imports joined" (Theory.facts entry.theory = [])
      | Some _ | None -> check "the requested theory's entry is released whole" false);

  run "a theory held after its load keeps no checked document of its ancestry" (fun () ->
      (* A chain of theories, each importing the one before and declaring a
         definition, a lemma, a simplification rule and a proof method. *)
      let count = 8 in
      let name index = Printf.sprintf "Link%d" index in
      let text index =
        let own = name index in
        Printf.sprintf "theory %s where\n%s\
                        def %s_value : prop → prop where %s_value p = p\n\
                        lemma %s_apply: fixes p : prop shows %s_value p = p by (simp add: %s_value.def)\n\
                        declare %s_apply [simp]\n\
                        method %s_closing = truth\n"
          own (if index = 0 then "" else "import " ^ name (index - 1) ^ "\n")
          (String.lowercase_ascii own) (String.lowercase_ascii own) (String.lowercase_ascii own)
          (String.lowercase_ascii own) (String.lowercase_ascii own) (String.lowercase_ascii own) (String.lowercase_ascii own) in
      let read theory =
        let text = List.find_map (fun index -> if Theory_name.to_string theory = name index then Some (text index) else None)
            (List.init count Fun.id) in
        Option.to_result ~none:"missing" (Option.map (source (Theory_name.to_string theory) 1) text) in
      let load () =
        let loaded, entry = Theory_loader.load ~jobs:2 (Theory_loader.create base) ~read (theory_name (name (count - 1)))
                            |> success in
        let checked = List.filter_map (fun (_, (entry : Theory_loader.entry)) -> Theory_loader.checked entry) (Theory_loader.entries loaded) in
        let documents = Weak.create (List.length checked) and results = Weak.create (List.length checked) in
        List.iteri (fun index (checked : Theory_document.checked) ->
            Weak.set documents index (Some checked); Weak.set results index (Some checked.results)) checked;
        entry.theory, documents, results in
      let held, documents, results = load () in
      Gc.full_major ();
      check "every theory of the chain was checked" (Weak.length documents = count);
      let alive weak = List.length (List.filter (Weak.check weak) (List.init (Weak.length weak) Fun.id)) in
      check (Printf.sprintf "no checked document survives the load (%d of %d do)" (alive documents) count)
        (alive documents = 0);
      check (Printf.sprintf "no command results survive the load (%d of %d do)" (alive results) count)
        (alive results = 0);
      check "the held theory still has what its import declared"
        (Option.is_some (Theory.find_macro held (id "Link6.link6_closing")));
      ignore (Sys.opaque_identity held));

  run "a warm theory over a superseded import is no longer kept" (fun () ->
      (* Base ← Middle_i ← Top_i: each top is loaded and released, and so
         kept warm. Base then changes, and one top is loaded again: every
         other warm theory was checked over the old Base, and a load can
         never take it again, so nothing keeps the old Base alive. *)
      let tops = 6 in
      let base_version = ref 1 and old_base = Weak.create 1 in
      let read name =
        let name = Theory_name.to_string name in
        match String.split_on_char '_' name with
        | ["Base"] -> Ok (source name !base_version
                            (Printf.sprintf "theory Base where\n/// Version %d.\ndef base_value : prop where base_value = ⊤\n" !base_version))
        | ["Middle"; index] -> Ok (source name 1 (Printf.sprintf
                                    "theory %s where\nimport Base\ndef middle_value%s : prop where middle_value%s = Base.base_value\n" name index index))
        | ["Top"; index] -> Ok (source name 1 (Printf.sprintf
                                 "theory %s where\nimport Middle_%s\ndef top_value : prop where top_value = ⊤\n" name index))
        | _ -> Error "missing" in
      let authority = Theory_loader.authority base in
      let shared name = snd (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name name) |> success) in
      let load index = shared ("Top_" ^ string_of_int index) in
      Weak.set old_base 0 (Some (List.assoc (theory_name "Base") (shared "Middle_1").dependencies));
      for index = 1 to tops do ignore (load index) done;
      base_version := 2;
      ignore (load 1);
      Domain_cache.clear (); Gc.full_major (); Gc.full_major ();
      let usage = Theory_loader.cache_usage authority in
      check (Printf.sprintf "only the reloaded tower stays warm (%d warm)" usage.hot) (usage.hot = 3);
      check "the superseded Base is collected" (not (Weak.check old_base 0)));

  run "a theory kept for its importers answers a request again under the identity they hold" (fun () ->
      let files = [
        "Lib", source "Lib" 1 "theory Lib where\ndata flag = Off | On nat\nlemma identity: shows p ⇒ p by iprover\n";
        "Top", source "Top" 1 "theory Top where\nimport Lib\nlemma again: shows p ⇒ p by iprover\n"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let authority = Theory_loader.authority base in
      let _, top = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Top") |> success in
      let held = List.assoc (theory_name "Lib") top.dependencies in
      check "an import keeps no command results"
        ((Theory_loader.cache_usage authority).with_results = 1);
      let _, lib = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Lib") |> success in
      check "asked about its commands, the theory has their results again"
        (match Theory_loader.checked lib with Some checked -> checked.results <> [] | None -> false);
      check "and is the theory its importer holds" (lib.theory == held);
      let steps = ref [] in
      let _, again = Theory_loader.shared_load ~jobs:1 ~on_steps:(fun n -> steps := n :: !steps) authority ~read (theory_name "Top")
                     |> success in
      check "so the importer is taken as it was" (again.theory == top.theory && List.for_all (( = ) 0) !steps));

  run "a theory asked about again shares the import join its importers hold" (fun () ->
      (* Lib joins four imports; Top imports Lib, which so keeps no command
         results. Asked about its commands, Lib is checked again, and its
         importers keep the theory they hold: the two share the join of
         Lib's imports, so that what the importers' theory alone holds is
         no more than Lib's own declarations. *)
      let dependency index =
        let name = Printf.sprintf "Dep%d" index in
        name, source name 1 (Printf.sprintf "theory %s where\n%s" name
                               (String.concat "" (List.init 40 (fun constant ->
                                    Printf.sprintf "def value%d_%d : prop where value%d_%d = ⊤\n" index constant index constant)))) in
      let files = List.init 4 dependency @ [
          "Lib", source "Lib" 1 "theory Lib where\nimport Dep0\nimport Dep1\nimport Dep2\nimport Dep3\n\
                                 def flag : prop where flag = ⊤\nlemma identity: shows p ⇒ p by iprover\n";
          "Top", source "Top" 1 "theory Top where\nimport Lib\nlemma again: shows p ⇒ p by iprover\n"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let authority = Theory_loader.authority base in
      let _, top = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Top") |> success in
      let held = List.assoc (theory_name "Lib") top.dependencies in
      let _, lib = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Lib") |> success in
      check "the theory answering is the one its importer holds" (lib.theory == held);
      let checked = match Theory_loader.checked lib with Some checked -> checked | None -> failwith "no checked document" in
      let words value = 8 * Obj.reachable_words (Obj.repr value) in
      let importers_alone = words (held, checked) - words checked and own = words checked - words checked.initial in
      measure "an answering check over a theory its importers hold: %d bytes held by the importers' theory alone, %d by the check's own"
        importers_alone own;
      check (Printf.sprintf "the importers' theory alone holds no more than the check's own (%d and %d bytes)" importers_alone own)
        (importers_alone <= own);
      ignore (Sys.opaque_identity top));

  run "the authority keeps the command results of few theories" (fun () ->
      let read name =
        let name = Theory_name.to_string name in
        if String.starts_with ~prefix:"Asked" name then Ok (source name 1 ("theory " ^ name ^ " where lemma identity: shows p ⇒ p by iprover"))
        else Error "missing" in
      let authority = Theory_loader.authority base in
      for index = 1 to 40 do
        ignore (Theory_loader.shared_load ~jobs:1 authority ~read (theory_name ("Asked" ^ string_of_int index)) |> success)
      done;
      let usage = Theory_loader.cache_usage authority in
      check (Printf.sprintf "the 16 asked about last keep their results (%d of %d do)" usage.with_results usage.canonical)
        (usage.with_results = 16 && usage.canonical = 40));

  run "under memory restraint a load waits for the loads started before it" (fun () ->
      (* On a host too small for anything, the oldest load goes on, so
         nothing waits for ever, while a load started after it queues
         nothing until it has finished. *)
      let files = [
        "Slow", source "Slow" 1 "theory Slow where lemma identity: shows p ⇒ p by iprover ";
        "Later", source "Later" 1 "theory Later where lemma identity: shows p ⇒ p by iprover "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let entered = Atomic.make false and released = Atomic.make false and queued_later = Atomic.make false in
      let wait predicate =
        let deadline = patient_deadline () in
        while not (predicate ()) do
          if Deadline.expired deadline then failwith "restrained load barrier expired";
          Unix.sleepf 0.001
        done in
      let backend _ _ _ document =
        if Theory_name.to_string document.Theory_syntax.name = "Slow" then (
          Atomic.set entered true; wait (fun () -> Atomic.get released));
        Ok None in
      let authority = Theory_loader.authority base in
      let restore () = Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0) in
      Fun.protect ~finally:(fun () -> Atomic.set released true; restore ()) (fun () ->
          Runtime_memory.install_host ~physical_bytes:1024 ~footprint:(fun () -> 0) ~available:(fun () -> 0);
          let slow = Domain.spawn (fun () ->
              Theory_loader.shared_load ~jobs:1 ~backend:(Theory_document.backend backend) authority ~read (theory_name "Slow")) in
          wait (fun () -> Atomic.get entered);
          let later = Domain.spawn (fun () ->
              Theory_loader.shared_load ~jobs:1 ~on_activity:(function
                  | Queued name when Theory_name.to_string name = "Later" -> Atomic.set queued_later true
                  | _ -> ()) authority ~read (theory_name "Later")) in
          Unix.sleepf 0.3;
          check "the later load queues nothing while the older one runs" (not (Atomic.get queued_later));
          Atomic.set released true;
          ignore (success (Domain.join slow));
          ignore (success (Domain.join later));
          check "then it runs" (Atomic.get queued_later)));
  finish ()
