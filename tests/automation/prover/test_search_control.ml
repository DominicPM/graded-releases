(** One search cannot consume another search's budget or redirect its trace. *)
open Graded
open Check

let proposition text = Statement.conclusion (Parser.parse_statement Logical_syntax.initial text)

let () =
  run "a bulk charge polls and runs out where as many steps would" (fun () ->
      (* Nested scopes of different allowances and cadences, a measured scope
         and an uncharged section between them, and a poll that cancels:
         the polls each scope sees, in order, the step at which a budget
         runs out or a poll cancels, and what the measured scope counts are
         those of single steps, whether that step falls at the end of a bulk
         run or inside one. *)
      let trace ~outer ~outer_every ~inner ~inner_every ~cancel_at charge_all =
        let events = ref [] and inner_polls = ref 0 and counted = ref 0 in
        let note event = events := event :: !events in
        let outcome = match
            Work_budget.with_limit ~steps:outer ~poll_every:outer_every ~observe:(fun () -> note "observe")
              ~poll:(fun () -> note "outer") (fun () ->
                let (), count = Work_budget.measured (fun () ->
                    Work_budget.with_limit ~steps:inner ~poll_every:inner_every ~poll:(fun () ->
                        incr inner_polls; note "inner";
                        if !inner_polls = cancel_at then raise Exit) (fun () ->
                        charge_all 40; note "mark";
                        Work_budget.uncharged (fun () -> charge_all 9);
                        note "mark"; charge_all 100; note "mark"; charge_all 1)) in
                counted := count)
          with
          | () -> "finished"
          | exception Work_budget.Exhausted -> "exhausted"
          | exception Exit -> "cancelled" in
        outcome, !counted, List.rev !events in
      let stepwise count = for _ = 1 to count do Work_budget.step () done in
      List.iter (fun (outer, outer_every, inner, inner_every, cancel_at, expected) ->
          let configuration = Printf.sprintf "outer %d/%d, inner %d/%d, cancel at poll %d"
              outer outer_every inner inner_every cancel_at in
          let single = trace ~outer ~outer_every ~inner ~inner_every ~cancel_at stepwise in
          let bulk = trace ~outer ~outer_every ~inner ~inner_every ~cancel_at Work_budget.charge in
          let outcome, _, _ = single in
          check (configuration ^ ": the bulk charge is the steps' charge") (bulk = single);
          check (configuration ^ ": " ^ expected) (outcome = expected))
        [ 1000, 7, 95, 3, 0, "exhausted";     (* the inner budget runs out inside the 100 *)
          60, 1, 1000, 4, 0, "exhausted";     (* the outer one does, polling at every step *)
          1000, 5, 142, 10, 0, "finished";    (* the inner one, charged once on entry, lasts exactly *)
          1000, 6, 1000, 3, 9, "cancelled";   (* a poll cancels part way through a bulk run *)
          1000, 1, 1000, 1, 0, "finished" ]); (* cadence one: no step is quiet *)
  run "nested work scopes unwrap only their own callback fault after cleanup" (fun () ->
      let error = Failure "outer poll" in
      let calls = ref 0 and transported = ref false in
      check "an inner scope cannot expose its parent's fault to a Failure handler"
        (match Work_budget.with_limit ~steps:max_int ~poll:(fun () ->
             incr calls; if !calls = 3 then raise error) (fun () ->
             try Work_budget.with_limit ~steps:max_int ~poll:ignore Work_budget.step
             with actual ->
               transported := actual != error && Control_exception.is_control actual
                   && not (Control_exception.confined actual) && Control_exception.exhaustion actual = None;
               raise actual) with
         | _ -> false | exception actual -> actual == error);
      check "pending callback transport is propagated, not confined as a new diagnostic" !transported;
      check "cleanup restores every underlying active scope" (not (Work_budget.active ()));
      let recovered = Work_budget.with_limit ~steps:3 ~poll:ignore (fun () -> Work_budget.step (); 7) in
      check "a later independent scope works normally" (recovered = 7);
      let count = ref 0 in
      check "wrapping callbacks changes neither counter charges nor exhaustion"
        (match Work_budget.with_limit ~steps:3 ~poll:ignore (fun () ->
             for _ = 1 to 4 do Work_budget.step (); incr count done) with
         | _ -> false | exception Work_budget.Exhausted -> !count = 2));
  run "callback guards cannot postpone pending poll transport past its owner" (fun () ->
      let error = Failure "owned optional refusal" and calls = ref 0 in
      check "a callback guard outside the work owner preserves the owner boundary"
        (match Callback_guard.protect (fun () -> Work_budget.step ()) (fun callback ->
             Work_budget.with_limit ~steps:max_int ~poll:(fun () ->
                 incr calls; if !calls = 2 then raise error) (fun () -> callback ())) with
         | _ -> false | exception actual -> actual == error);
      check "the owner is already closed when the original callback fault returns" (not (Work_budget.active ())));
  run "retired poll scopes retain no callback capture on success or failure" (fun () ->
      List.iter (fun failure ->
          let weak = Weak.create 1 in
          let once () =
            let captured = Bytes.make 131072 'p' in
            Weak.set weak 0 (Some captured);
            let poll () =
              check "the running poll genuinely captures its payload"
                (match Weak.get weak 0 with Some actual -> actual == captured | None -> false);
              Option.iter raise failure in
            (match Work_budget.with_limit ~steps:4 ~poll (fun () -> Work_budget.step ()) with
             | () -> check "the successful poll scope completes" (failure = None)
             | exception actual -> check "the requested callback failure escapes unchanged"
                   (Option.exists (fun expected -> actual == expected) failure)) in
          once ();
          Gc.full_major (); Gc.full_major ();
          check "closed scope markers cannot pin retired callback graphs" (not (Weak.check weak 0));
          check "fault cleanup leaves no active work scope" (not (Work_budget.active ())))
        [None; Some Out_of_memory; Some (Failure "retired poll")]);
  run "a batched charge consumes as many steps as single charges" (fun () ->
      let polls = ref 0 in
      let control = Search_control.start {Search_control.default with
          max_steps = 100; cancelled = (fun () -> incr polls; false)} in
      Search_control.charge control 0;
      check "an empty charge neither polls nor consumes" (!polls = 1 && Search_control.used control = 0);
      Search_control.charge control 10;
      Search_control.charge control 54;
      check "a batch polls only where one of its steps would"
        (!polls = 2 && Search_control.used control = 64);
      Search_control.charge control 1;
      check "the next tick period polls again" (!polls = 3);
      check "an oversized charge spends the rest of the budget and refuses"
        (match Search_control.charge control 50 with
         | () -> false | exception Search_control.Resource_limit _ -> Search_control.used control = 100);
      invalid_with "a negative charge is refused"
        "a search step charge must not be negative"
        (fun () -> Search_control.charge control (-1)));
  run "a resource limit is told by its cause and never by the wording of its message" (fun () ->
      let cause_of action = match action () with
        | _ -> None | exception Search_control.Resource_limit {cause; _} -> Some cause in
      let control = Search_control.start {Search_control.default with max_steps = 2} in
      Search_control.step control;
      Search_control.step control;
      check "spending the request's steps reports the cause Steps"
        (cause_of (fun () -> Search_control.step control) = Some Control_exception.Steps);
      check "a limit of another kind reports Allowance unless it names a cause"
        (cause_of (fun () -> Search_control.exceeded "a visit limit") = Some Control_exception.Allowance
         && cause_of (fun () -> Search_control.exceeded ~cause:Control_exception.Memory "memory") = Some Control_exception.Memory);
      let spent = match Control_exception.limit ~cause:Control_exception.Steps "x" with
        | Control_exception.Resource_limit limit -> limit | _ -> {Control_exception.cause = Allowance; message = ""} in
      let extended = Control_exception.extend spent " (and more)" in
      check "extending a limit appends to its message and keeps its cause"
        (extended.cause = Control_exception.Steps && extended.message = "x (and more)");
      let wording = ref "" in
      check "a limit worded like the step budget's, of another cause, is not step exhaustion"
        (match Search_control.detached ~steps:3 (fun () ->
             (match Search_control.step (Search_control.start {Search_control.default with max_steps = 1}) with
              | () -> () | exception Search_control.Resource_limit {message; _} -> wording := message);
             Search_control.exceeded !wording) with
         | _ -> false | exception Search_control.Resource_limit {cause; _} -> cause = Control_exception.Allowance);
      let request = Search_control.start Search_control.default in
      check "while spending the detached count itself is, whatever the message is extended to"
        (Search_control.detached ~steps:2 (fun () ->
             try while true do Search_control.step request done
             with Search_control.Resource_limit limit ->
               raise (Search_control.Resource_limit (Control_exception.extend limit " in other words"))) = None);
      check "and a limit of cause Steps that is not the detached count's propagates"
        (match Search_control.detached ~steps:3 (fun () -> Search_control.exceeded ~cause:Control_exception.Steps "any words at all") with
         | _ -> false | exception Search_control.Resource_limit {cause; _} -> cause = Control_exception.Steps));
  run "work limits meter productive charges independently of cancellation polls" (fun () ->
      let polls = ref 0 in
      let control = Search_control.start {Search_control.default with
          max_steps = 3; cancelled = (fun () -> incr polls; false)} in
      let limited = Failure "private work limit" in
      let exhausted () = limited in
      Search_control.with_work_limit ~steps:2 ~exhausted control (fun supplied ->
          check "the exact caller control is preserved" (supplied == control);
          for _ = 1 to 1000 do Search_control.poll supplied done;
          Work_budget.step ());
      check "pure polls and work charges do not consume caller search steps" (Search_control.used control = 0);
      let before = !polls in
      Search_control.with_work_limit ~steps:65 ~exhausted control (fun _ ->
          for _ = 1 to 62 do Work_budget.step () done;
          check "partial work batches do not poll the request" (!polls = before + 1);
          Work_budget.step ();
          check "the sixty-fourth charge polls once" (!polls = before + 2));
      check "a successful scope polls once at completion" (!polls = before + 3);
      let operations = ref 0 in
      check "explicit native charges exhaust the private allowance"
        (match Search_control.with_work_limit ~steps:3 ~exhausted control (fun supplied ->
             for _ = 1 to 10 do
               Work_budget.step (); Search_control.step supplied; incr operations
             done) with
         | _ -> false | exception error -> error == limited && !operations = 2);
      check "productive native steps still charge the caller" (Search_control.used control = 2);
      check "the independent caller search allowance is enforced"
        (try Search_control.with_work_limit ~steps:100 ~exhausted control (fun supplied ->
             Search_control.step supplied; Search_control.step supplied); false
         with Search_control.Resource_limit _ -> Search_control.used control = 3);
      let parent = Failure "parent work callback" in
      check "a parent work callback failure is not relabelled"
        (let fail = ref false in
         match Work_budget.with_limit ~steps:100 ~poll:(fun () -> if !fail then raise parent) (fun () ->
             Search_control.with_work_limit ~steps:100 ~exhausted control (fun _ ->
                 fail := true; Work_budget.step ())) with
         | _ -> false | exception error -> error == parent);
      check "the parent work allowance remains independently bounded"
        (try Work_budget.with_limit ~steps:3 ~poll:ignore (fun () ->
             Search_control.with_work_limit ~steps:100 ~exhausted control (fun _ ->
                 for _ = 1 to 10 do Work_budget.step () done)); false
         with Work_budget.Exhausted -> true));

  run "work-limit cancellation faults and failure cleanup preserve ownership" (fun () ->
      let stopped = ref false and fault = ref None in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          Option.iter raise !fault; !stopped)} in
      let limited = Failure "private work limit" in
      let scope steps action = Search_control.with_work_limit ~steps ~exhausted:(fun () -> limited) control action in
      check "cancellation wins over local exhaustion"
        (try scope 1 (fun _ -> stopped := true; Work_budget.step ()); false
         with Search_control.Cancelled -> true);
      stopped := false;
      check "short successful work cannot escape newly cancelled requests"
        (try scope 10 (fun _ -> stopped := true); false with Search_control.Cancelled -> true);
      stopped := false;
      let charges = ref 0 in
      check "productive work observes cancellation within the first batch"
        (try scope 1000 (fun _ -> stopped := true;
             for _ = 1 to 1000 do incr charges; Work_budget.step () done); false
         with Search_control.Cancelled -> !charges = 63);
      stopped := false;
      let failures = [Out_of_memory; Stack_overflow; Work_budget.Exhausted;
          Control_exception.limit "foreign resource"; Failure "foreign fault"] in
      List.iter (fun foreign ->
          fault := Some foreign;
          check "entry callback faults retain exception identity"
            (match scope 10 ignore with _ -> false | exception error -> error == foreign);
          fault := None;
          check "batched cancellation callback faults retain exception identity"
            (match scope 100 (fun _ -> fault := Some foreign;
                 for _ = 1 to 64 do Work_budget.step () done) with
             | _ -> false | exception error -> error == foreign);
          fault := None;
          check "successful return callback faults retain exception identity"
            (match scope 10 (fun _ -> fault := Some foreign) with
             | _ -> false | exception error -> error == foreign);
          fault := None;
          check "action faults retain identity without a final poll"
            (match scope 10 (fun _ -> fault := Some limited; raise foreign) with
             | _ -> false | exception error -> error == foreign);
          fault := None;
          scope 2 (fun _ -> Work_budget.step ())) failures;
      let factory_fault = Failure "exhaustion factory fault" in
      check "exhaustion factory faults propagate unchanged"
        (match Search_control.with_work_limit ~steps:1 ~exhausted:(fun () -> raise factory_fault)
             control (fun _ -> Work_budget.step ()) with
         | _ -> false | exception error -> error == factory_fault);
      let weak = Weak.create 1 in
      let failed () =
        let payload = Bytes.make 65536 'w' in
        Weak.set weak 0 (Some payload);
        let owned = Search_control.start {Search_control.default with cancelled = (fun () -> Bytes.length payload < 0)} in
        try Search_control.with_work_limit ~steps:10
              ~exhausted:(fun () -> ignore (Sys.opaque_identity payload); limited)
              owned (fun _ -> raise Out_of_memory) with Out_of_memory -> () in
      failed (); (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      check "failed work scopes release the control and exhaustion callback" (not (Weak.check weak 0));
      scope 2 (fun _ -> Work_budget.step ()));

  run "bounded polling batches observation without batching work limits" (fun () ->
      let polls = ref 0 in
      Search_control.with_batched_poll ~poll:(fun () -> incr polls) (fun charge ->
          check "the external request is polled before work starts" (!polls = 1);
          for _ = 1 to 63 do charge () done;
          check "the first partial batch makes no repeated external calls" (!polls = 1);
          charge ();
          check "the sixty-fourth charge observes the request" (!polls = 2));
      check "successful completion polls even a partial final batch" (!polls = 3);
      let operations = ref 0 in
      check "a parent work allowance still exhausts on its exact charge"
        (try Work_budget.with_limit ~steps:4 ~poll:ignore (fun () ->
             Search_control.with_batched_poll ~poll:ignore (fun poll ->
                 Work_budget.with_limit ~steps:1000 ~poll (fun () ->
                     for _ = 1 to 10 do Work_budget.step (); incr operations done))); false
         with Work_budget.Exhausted -> !operations = 2);
      let charges = ref 0 and stopped = ref false in
      check "cancellation arrives no later than sixty-four charged operations"
        (try Search_control.with_batched_poll ~poll:(fun () -> if !stopped then raise Search_control.Cancelled)
             (fun poll -> stopped := true; for _ = 1 to 1000 do incr charges; poll () done); false
         with Search_control.Cancelled -> !charges = 64);
      check "short successful work cannot escape a newly cancelled request"
        (try stopped := false;
             Search_control.with_batched_poll ~poll:(fun () -> if !stopped then raise Search_control.Cancelled)
               (fun _ -> stopped := true); false
         with Search_control.Cancelled -> true);
      let foreign = Failure "poll callback identity" in
      check "a final polling exception retains its exact identity"
        (match Search_control.with_batched_poll ~poll:(fun () -> incr polls; if !polls > 4 then raise foreign)
             (fun _ -> ()) with
         | _ -> false | exception error -> error == foreign);
      check "an action exception is never replaced by a final callback failure"
        (match Search_control.with_batched_poll ~poll:ignore (fun _ -> raise foreign) with
         | _ -> false | exception error -> error == foreign);
      let weak = Weak.create 1 in
      let failed () =
        let payload = Bytes.make 65536 'p' in
        Weak.set weak 0 (Some payload);
        try Search_control.with_batched_poll ~poll:(fun () -> ignore (Sys.opaque_identity payload))
              (fun _ -> raise Out_of_memory) with Out_of_memory -> () in
      failed (); Gc.full_major (); Gc.full_major ();
      check "failure leaves no globally retained request callback" (not (Weak.check weak 0)));

  run "worker trace forwarding records an engine event only once" (fun () ->
      let delivered = ref [] in
      let request = Search_control.start {Search_control.default with max_steps = 17;
          trace = Some (fun event -> delivered := event :: !delivered)} in
      let worker = Search_control.worker request ~cancelled:(fun () -> false)
          ~trace:(Some (Search_control.forward_trace request)) in
      check "a worker preserves the request's configured allowance"
        (Search_control.maximum_steps worker = 17);
      let result, report = Proof_trace.record ~level:Proof_trace.Events Proof_trace.Engine "forwarded" (fun () ->
          Search_control.report worker ~engine:"test" "one event") in
      check "forwarded event reaches the request trace callback" (List.length !delivered = 1);
      check "forwarding succeeds" (Result.is_ok result);
      check "forwarding does not duplicate structured recorder events" (List.length report.root.children = 1));
  run "worker exhaustion classification does not allocate another diagnostic" (fun () ->
      let exceptions = [|Out_of_memory; Stack_overflow; Work_budget.Exhausted;
          Control_exception.limit "bounded"; Control_exception.Cancelled;
          Sys.Break; Not_found; Failure "foreign"|] in
      Array.iter (fun error ->
          check "the allocation-free guard preserves reporting and propagation policy"
            (Control_exception.confined error =
             (not (Control_exception.is_control error) || Option.is_some (Control_exception.exhaustion error)))) exceptions;
      let classify = Sys.opaque_identity Control_exception.confined in
      let before = Gc.allocated_bytes () in
      for _ = 1 to 1000 do
        for index = 0 to Array.length exceptions - 1 do
          ignore (Sys.opaque_identity (classify exceptions.(index)))
        done
      done;
      check "recovering guards do not construct resource-reporting records"
        (Gc.allocated_bytes () -. before < 1024.));

  run "callback allocation failure restores polling roots and releases its captures" (fun () ->
      let weak = Weak.create 1 in
      let exercise () =
        let payload = Bytes.make 65536 'x' in
        Weak.set weak 0 (Some payload);
        let fail = ref false and calls = ref 0 in
        let control = Search_control.start {Search_control.default with cancelled = (fun () ->
            incr calls;
            if !fail && Bytes.length payload > 0 then raise Out_of_memory;
            false)} in
        fail := true;
        check "callback allocation failure propagates unchanged"
          (try Search_control.poll control; false with Out_of_memory -> true);
        fail := false;
        let before = !calls in
        Search_control.poll control;
        check "the failed callback is polled again instead of remaining suppressed" (!calls = before + 1) in
      exercise ();
      Domain_cache.clear (); (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      check "no polling root retains the retired callback payload" (not (Weak.check weak 0)));

  run "allocation failure restores nested reconstruction ownership" (fun () ->
      let stopped = ref false in
      let old = Search_control.start {Search_control.default with cancelled = (fun () -> !stopped)} in
      let outer = Search_control.start Search_control.default and inner = Search_control.start Search_control.default in
      stopped := true;
      Search_control.reconstruct outer (fun () ->
          check "the inner reconstruction preserves the original allocation failure"
            (match Search_control.reconstruct inner (fun () -> raise Out_of_memory) with
             | _ -> false | exception Out_of_memory -> true);
          Search_control.step old;
          check "inner cleanup preserves the outer request's budget"
            (Search_control.used outer = 1));
      check "the nested override never charged the inner request" (Search_control.used inner = 0);
      check "outer cleanup restores the old control's cancellation"
        (try Search_control.poll old; false with Search_control.Cancelled -> true);
      let weak = Weak.create 1 in
      let exercise () =
        let payload = Bytes.make 65536 'x' in
        Weak.set weak 0 (Some payload);
        let request = Search_control.start {Search_control.default with cancelled = (fun () -> Bytes.length payload < 0)} in
        check "failed reconstruction preserves allocation failure"
          (match Search_control.reconstruct request (fun () -> raise Out_of_memory) with
           | _ -> false | exception Out_of_memory -> true) in
      exercise ();
      Domain_cache.clear (); (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      check "no reconstruction root retains a retired request" (not (Weak.check weak 0)));

  run "cancellation callbacks can perform observed work without reentry" (fun () ->
      let active = ref false and calls = ref 0 in
      let nested = Search_control.start {Search_control.default with cancelled = (fun () -> incr calls; false)} in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          if !active then begin
            Search_control.poll nested;
            for _ = 1 to 200 do Work_budget.step () done
          end;
          false)} in
      active := true;
      let before = !calls in
      Search_control.observe control (fun () -> for _ = 1 to 64 do Work_budget.step () done);
      check "another control still polls" (!calls = before + 1);
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      Search_control.observe control (fun () ->
          cancelled := true;
          (try Search_control.poll control with Search_control.Cancelled -> ());
          check "caught cancellation is polled again during work"
            (match (for _ = 1 to 200 do Work_budget.step () done) with
             | exception Search_control.Cancelled -> true
             | () -> false)));

  run "uncharged work is not metered but still observes cancellation" (fun () ->
      let stopped = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !stopped)} in
      let charges = ref 0 in
      let uncharged scope =
        try scope (fun () -> Work_budget.uncharged (fun () ->
            stopped := true;
            for _ = 1 to 1000 do incr charges; Work_budget.step () done)); false
        with Search_control.Cancelled -> !charges < 1000 in
      check "an observing scope notices cancellation within uncharged work"
        (uncharged (Search_control.observe control));
      stopped := false; charges := 0;
      let exhausted () = Failure "private work limit" in
      check "so does a work limit, which charges none of it"
        (uncharged (fun action -> Search_control.with_work_limit ~steps:10 ~exhausted control (fun _ -> action ())));
      stopped := false;
      let polls = ref 0 in
      Work_budget.with_limit ~steps:10 ~poll:(fun () -> incr polls) (fun () ->
          Work_budget.uncharged (fun () -> for _ = 1 to 1000 do Work_budget.step () done));
      check "a metering scope counts none of it" (!polls = 1));

  run "fresh budgets for each invocation" (fun () ->
      let theorem control = Tactics.prove ~bound:World.intuitionistic (proposition "p ⇒ p")
          (Iprover.iprover ~control []) in
      let probe = Search_control.start Search_control.default in
      ignore (theorem probe);
      let needed = Search_control.used probe in
      check "the proof consumes search work" (needed > 0);
      let config = {Search_control.default with max_steps = max 1 needed} in
      let first = Search_control.start config and second = Search_control.start config in
      check "first proof" (World.equal (Kernel.grade (theorem first)) World.intuitionistic);
      check "second proof has its own counter" (World.equal (Kernel.grade (theorem second)) World.intuitionistic);
      check "each counter accounts for a full proof"
        (Search_control.used first = needed && Search_control.used second = needed));

  run "resource failures bypass tactic alternatives" (fun () ->
      let control = {Search_control.default with max_steps = 1} in
      let fallback = ref false in
      let tactic = Tactics.orelse (Iprover.iprover ~control:(Search_control.start control) [])
          (fun goal -> fallback := true; Tactics.all_tac goal) in
      let exhausted = match tactic (Tactics.mk_goal ~bound:World.choice (proposition "p ⇒ p")) with
        | _ -> false
        | exception Search_control.Resource_limit _ -> true in
      check "budget exhaustion preserved" exhausted;
      check "alternative not attempted" (not !fallback));

  run "parallel cancellation remains local" (fun () ->
      let goal = Tactics.mk_goal ~bound:World.choice (proposition "p ⇒ p") in
      let cancelled = Domain.spawn (fun () ->
          match Blast.blast ~control:(Search_control.start
              {Search_control.default with cancelled = (fun () -> true)}) [] goal with
          | _ -> false
          | exception Search_control.Cancelled -> true) in
      let completed = Domain.spawn (fun () ->
          let theorem = Tactics.prove ~bound:World.choice (proposition "p ⇒ p") (Iprover.iprover []) in
          World.equal (Kernel.grade theorem) World.intuitionistic) in
      check "cancelled search stops" (Domain.join cancelled);
      check "other search completes" (Domain.join completed));

  run "trace delivery is explicit" (fun () ->
      let events = ref [] in
      let control = {Search_control.default with trace = Some (fun event -> events := event :: !events)} in
      ignore (Tactics.prove ~bound:World.choice (proposition "p ⇒ p") (Iprover.iprover ~control:(Search_control.start control) []));
      check "trace callback receives engine identity" (not (List.is_empty !events) &&
        List.for_all (fun event -> event.Search_control.engine = "iprover") !events));
  run "simplification and search share an explicit request control" (fun () ->
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      Search_control.step control;
      let exhausted action = match action () with
        | _ -> false
        | exception Search_control.Resource_limit _ -> true in
      check "search does not reset the budget" (exhausted (fun () ->
          Iprover.iprover ~control [] (Tactics.mk_goal ~bound:World.choice Syntax.truth_term)));
      check "simplification does not reset the budget" (exhausted (fun () ->
          Simp.simp_conversion (Simp.with_control Simp.empty_ss control) Syntax.truth_term)));
  run "shared requests retain the simplifier's local cap and charge both counters" (fun () ->
      let visits = ref 0 in
      let simpset = Simp.configure Simp.empty_ss {Search_control.default with max_steps = 4}
          |> fun ss -> Simp.add_proc ss "reenter" None (fun active term ->
              incr visits;
              if !visits > 20 then failwith "local simplifier limit was bypassed";
              Simp.simp_conversion active term) in
      let control = Search_control.start {Search_control.default with max_steps = 12} in
      check "the request exposes its immutable configured allowance"
        (Search_control.maximum_steps control = 12);
      let shared = Simp.with_control simpset control in
      let exhaust () = try ignore (Simp.simp_conversion shared Syntax.truth_term); false
        with Search_control.Resource_limit {message; _} ->
          String.starts_with ~prefix:"simplifier work budget exhausted: one simplification may take 4 steps, and the request has taken " message in
      check "nested conversions cannot reset the local cap" (exhaust () && !visits = 4);
      check "the next conversion gets a fresh local cap" (exhaust () && !visits = 8);
      for _ = 1 to 4 do Search_control.step control done;
      check "both conversions also consumed the request budget"
        (try Search_control.step control; false with Search_control.Resource_limit _ -> true);
      let smaller = Search_control.start {Search_control.default with max_steps = 2} in
      visits := 0;
      check "a smaller request cap still wins"
        (try ignore (Simp.simp_conversion (Simp.with_control simpset smaller) Syntax.truth_term); false
         with Search_control.Resource_limit _ -> !visits = 2));
  run "local simplifier exhaustion and cancellation bypass fallback tactics" (fun () ->
      let cancelled = ref false and visits = ref 0 and fallback = ref false in
      let simpset = Simp.configure Simp.empty_ss {Search_control.default with max_steps = 4}
          |> fun ss -> Simp.add_proc ss "reenter" None (fun active term ->
              incr visits;
              if !visits = 2 then cancelled := true;
              Simp.simp_conversion active term) in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let tactic = Tactics.orelse (Simp.simp_tac_ss (Simp.with_control simpset control))
          (fun goal -> fallback := true; Tactics.all_tac goal) in
      check "shared cancellation propagates through recursive conversions"
        (try ignore (tactic (Tactics.mk_goal ~bound:World.choice Syntax.truth_term)); false with Search_control.Cancelled -> true);
      check "cancellation is not ordinary tactic failure" (not !fallback);
      cancelled := false; visits := 0;
      let control = Search_control.start {Search_control.default with max_steps = 100} in
      let tactic = Tactics.orelse (Simp.simp_tac_ss (Simp.with_control simpset control))
          (fun goal -> fallback := true; Tactics.all_tac goal) in
      check "local exhaustion propagates through recursive conversions"
        (try ignore (tactic (Tactics.mk_goal ~bound:World.choice Syntax.truth_term)); false with Search_control.Resource_limit _ -> !visits = 4);
      check "local exhaustion is not ordinary tactic failure" (not !fallback));
  run "saved reconstruction uses new request controls without losing local caps" (fun () ->
      let stopped = ref false in
      let old = Search_control.start {Search_control.default with cancelled = (fun () -> !stopped)} in
      stopped := true;
      let request = Search_control.start {Search_control.default with max_steps = 3} in
      Search_control.reconstruct request (fun () ->
          Search_control.step old;
          let local = Search_control.start {Search_control.default with max_steps = 1} in
          Search_control.step local;
          check "a fresh local cap is still enforced"
            (try Search_control.step local; false with Search_control.Resource_limit _ -> true));
      check "reconstruction charged the new request" (Search_control.used request = 1);
      check "the old request was not mutated" (Search_control.used old = 0);
      check "the override was restored" (try Search_control.poll old; false with Search_control.Cancelled -> true);
      let one = Domain.spawn (fun () ->
          let fresh = Search_control.start {Search_control.default with max_steps = 1} in
          Search_control.reconstruct fresh (fun () -> Search_control.step old);
          Search_control.used fresh) in
      let two = Domain.spawn (fun () ->
          let fresh = Search_control.start {Search_control.default with max_steps = 2} in
          Search_control.reconstruct fresh (fun () -> Search_control.step old; Search_control.step old);
          Search_control.used fresh) in
      check "parallel reconstruction has independent counters" (Domain.join one = 1 && Domain.join two = 2));
  run "detached work draws on its own count and still observes cancellation" (fun () ->
      let stopped = ref false in
      let request = Search_control.start {Search_control.default with max_steps = 5;
                                           cancelled = (fun () -> !stopped)} in
      let view = Search_control.worker ~every_step:true request ~cancelled:(fun () -> Search_control.poll request; false)
          ~trace:None in
      Search_control.step request;
      check "steps through the request and its views are not the request's"
        (Search_control.detached ~steps:10 (fun () ->
             let later = Search_control.worker request ~cancelled:(fun () -> false) ~trace:None in
             for _ = 1 to 3 do Search_control.step request; Search_control.step view; Search_control.step later done)
         = Some ()
         && Search_control.used request = 1);
      check "a spent count gives no result and leaves the request's steps"
        (Search_control.detached ~steps:3 (fun () -> while true do Search_control.step view done) = None
         && Search_control.used request = 1);
      check "also where a search adds what it had done to the message"
        (Search_control.detached ~steps:3 (fun () ->
             try while true do Search_control.step view done
             with Search_control.Resource_limit limit ->
               raise (Search_control.Resource_limit (Control_exception.extend limit " (a search used 3 steps)"))) = None);
      check "while another limit with a message of its own propagates"
        (match Search_control.detached ~steps:3 (fun () -> Search_control.exceeded "a visit limit") with
         | _ -> false
         | exception Search_control.Resource_limit _ -> true);
      check "a request started within keeps its own count, whose limit propagates"
        (match Search_control.detached ~steps:10 (fun () ->
             let local = Search_control.start {Search_control.default with max_steps = 1} in
             Search_control.step local; Search_control.step local) with
         | _ -> false
         | exception Search_control.Resource_limit _ -> true);
      stopped := true;
      check "the request's cancellation reaches detached work through a view"
        (match Search_control.detached ~steps:10 (fun () -> Search_control.step view) with
         | _ -> false
         | exception Search_control.Cancelled -> true);
      stopped := false;
      Search_control.step request;
      check "the request's own count is restored" (Search_control.used request = 2);
      check "a request's exhaustion propagates even once the scope's count is spent"
        (match Search_control.detached ~steps:1 (fun () ->
             Search_control.step view;
             let local = Search_control.start {Search_control.default with max_steps = 1} in
             Search_control.step local; Search_control.step local) with
         | _ -> false
         | exception Search_control.Resource_limit _ -> true);
      check "a nested scope draws on its own count and leaves the outer scope's"
        (Search_control.detached ~steps:3 (fun () ->
             let inner = Search_control.detached ~steps:2 (fun () -> while true do Search_control.step view done) in
             for _ = 1 to 3 do Search_control.step view done;
             inner) = Some None
         && Search_control.detached ~steps:3 (fun () ->
             ignore (Search_control.detached ~steps:2 (fun () -> Search_control.step view));
             for _ = 1 to 4 do Search_control.step view done) = None
         && Search_control.used request = 2));
  run "limited work draws on the request's count and on an allowance of its own" (fun () ->
      let request = Search_control.start {Search_control.default with max_steps = 20} in
      let view = Search_control.worker request ~cancelled:(fun () -> false) ~trace:None in
      check "an attempt within its allowance is charged to the request"
        (Search_control.limited ~steps:5 (fun () -> for _ = 1 to 5 do Search_control.step view done) = Some ()
         && Search_control.used request = 5);
      check "a spent allowance gives no result, and what it spent stays spent"
        (Search_control.limited ~steps:3 (fun () -> while true do Search_control.step request done) = None
         && Search_control.used request = 9);
      check "also where a search adds what it had done to the message"
        (Search_control.limited ~steps:2 (fun () ->
             try while true do Search_control.step view done
             with Search_control.Resource_limit message ->
               raise (Search_control.Resource_limit (Control_exception.extend message " (a search used 3 steps)"))) = None);
      check "the request's exhaustion propagates from within an attempt"
        (match Search_control.limited ~steps:100 (fun () -> while true do Search_control.step request done) with
         | _ -> false
         | exception Search_control.Resource_limit _ -> true);
      let request = Search_control.start {Search_control.default with max_steps = 100} in
      check "an inner allowance ends only the inner attempt"
        (Search_control.limited ~steps:10 (fun () ->
             let inner = Search_control.limited ~steps:2 (fun () -> while true do Search_control.step request done) in
             Search_control.step request;
             inner) = Some None);
      check "an outer allowance still ends an attempt nested within it"
        (Search_control.limited ~steps:3 (fun () ->
             Search_control.limited ~steps:10 (fun () -> while true do Search_control.step request done)) = None);
      check "work within a detached scope is charged to its count and to the allowance"
        (Search_control.limited ~steps:3 (fun () ->
             Search_control.detached ~steps:50 (fun () -> while true do Search_control.step request done)) = None));
  run "worker views share accounting but replace callbacks" (fun () ->
      let caller = Domain.self () and wrong = Atomic.make false and reports = Atomic.make 0 in
      let owned () = if Domain.self () <> caller then Atomic.set wrong true in
      let control = Search_control.start {Search_control.max_steps = 1003;
          cancelled = (fun () -> owned (); false); trace = Some (fun _ -> owned ())} in
      let views = List.init 4 (fun _ -> Search_control.worker control ~cancelled:(fun () -> false)
          ~trace:(Some (fun _ -> ignore (Atomic.fetch_and_add reports 1)))) in
      let workers = List.map (fun local -> Domain.spawn (fun () ->
          let steps = ref 0 in
          (try while true do Search_control.step local; incr steps done with Search_control.Resource_limit _ -> ());
          Search_control.report local ~engine:"test" "finished";
          !steps)) views in
      let charged = List.fold_left (fun total worker -> total + Domain.join worker) 0 workers in
      check "shared counter never overshoots" (charged = 1003 && Search_control.used control = 1003);
      check "parent callbacks were not run by workers" (not (Atomic.get wrong) && Atomic.get reports = 4);
      Search_control.quiet (List.hd views);
      check "trace suppression is shared" (not (Search_control.tracing control) && List.for_all (fun view -> not (Search_control.tracing view)) views);
      check "explicit progress retains its sink" (Search_control.has_trace control));
  run "observed work that charges no search step stops when cancelled" (fun () ->
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      (* The printer reads each display back, charging only the work budget. *)
      let display () = for _ = 1 to 100 do
          ignore (Printer.string_of_term (Printer.options Logical_syntax.initial) (proposition "p ∧ q ⇒ q ∧ p")) done in
      display ();
      check "observed, it is cancelled" (match Search_control.observe control display with
        | () -> false
        | exception Search_control.Cancelled -> true));
  run "an exhausted kernel work budget passes through failure containment" (fun () ->
      check "the kernel's exhaustion is control" (Control_exception.is_control Work_budget.Exhausted);
      (* Checking a command turns every exception that is not control into a
         diagnostic for that command alone.  Exhaustion must instead end the
         whole bounded computation, reaching the scope that set the budget. *)
      let base = Theory.import ~name:(Theory_name.of_string "Bounded") (Foundation.create (Bootstrap.create ())) [] in
      let body = "lemma first: fixes p : prop shows p ⇒ p by iprover\n\
                  lemma second: fixes q : prop shows q ⇒ q by iprover" in
      let checked, needed = work (fun () -> check_theory base "Bounded" body) in
      check_ok "the theory checks without a bound" checked;
      let outcome =
        match Work_budget.with_limit ~steps:(needed / 2) ~poll:ignore (fun () ->
            match check_theory base "Bounded" body with
            | Ok _ -> "checked"
            | Error _ -> "a diagnostic"
            | exception exn when not (Control_exception.is_control exn) -> "contained") with
        | result -> result
        | exception Work_budget.Exhausted -> "exhausted" in
      check_eq "the bounded check ends exhausted" ~show:Fun.id "exhausted" outcome);
  finish ()
