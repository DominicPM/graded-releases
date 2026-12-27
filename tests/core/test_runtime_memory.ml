(** A reusable heap is not a permanently exhausted heap. *)
open Graded
open Check

let restore () = Runtime_memory.configure ~mebibytes:8192

let () =
  run "a footprint retaining a passed peak returns near the live data, without host pressure" (fun () ->
      let mib = 1024 * 1024 in
      let physical = Graded_host.Process_memory.physical_bytes () in
      Fun.protect
        ~finally:(fun () ->
            Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0); restore ();
            Runtime_memory.For_test.forget_compactions ())
        (fun () ->
          Runtime_memory.For_test.forget_compactions ();
          Runtime_memory.configure ~mebibytes:0;
          Runtime_memory.install_host ~physical_bytes:physical ~footprint:Graded_host.Process_memory.footprint_bytes
            ~available:(fun () -> physical);
          (* A peak of about 768 MiB of small blocks on four domains, as the
             domains of a check allocate, of which a hundredth survives. *)
          let peak () =
            let blocks = Array.init (192 * mib / 64) (fun index -> Array.make 7 index) in
            Array.init (Array.length blocks / 100) (fun index -> blocks.(index * 100)) in
          let survivors = List.map Domain.join (List.init 4 (fun _ -> Domain.spawn peak)) in
          Gc.full_major ();
          let live = (Gc.stat ()).live_words * (Sys.word_size / 8) in
          let footprint () = Graded_host.Process_memory.footprint_bytes () in
          let before = footprint () in
          check "the sparse and released pools stay in the footprint, beyond the live data" (Runtime_memory.retaining ());
          check "the host's share is no pressure" (not (Runtime_memory.footprint_pressured ()));
          let compactions = (Gc.quick_stat ()).compactions in
          Runtime_memory.reclaim ();
          let after = footprint () in
          check "relief compacts the heap" ((Gc.quick_stat ()).compactions > compactions);
          check "the footprint returns within three times the live data and 512 MiB"
            (after <= 3 * live + 512 * mib && before - after >= 384 * mib && not (Runtime_memory.retaining ()));
          ignore (Sys.opaque_identity survivors)));

  run "collections the guard starts are recorded with their cause and the work they held up" (fun () ->
      let idle = Runtime_memory.working_domains () in
      let nested = Runtime_memory.working (fun () -> Runtime_memory.working Runtime_memory.working_domains) in
      check "a working domain is counted once, however deeply it nests" (nested = idle + 1);
      check "leaving the outermost scope stops counting it" (Runtime_memory.working_domains () = idle);
      check "an exception leaves the scope too"
        ((try Runtime_memory.working (fun () -> if Sys.opaque_identity true then raise Exit) with Exit -> ());
         Runtime_memory.working_domains () = idle);
      let before = Runtime_memory.pauses () in
      let compacted = Runtime_memory.working (fun () -> Runtime_memory.compact ~reason:"a test") in
      let after = Runtime_memory.pauses () in
      check "the compaction ran" compacted;
      check "it is recorded once, with its cause and the domain it held up"
        (after.count = before.count + 1
         && match after.latest with
         | Some {compaction = true; cause = Runtime_memory.Requested "a test"; working; seconds; _} ->
             working = idle + 1 && seconds >= 0.
         | Some _ | None -> false);
      check "the longest pause is at least the latest"
        (match after.longest, after.latest with
         | Some longest, Some latest -> longest.seconds >= latest.seconds
         | _ -> false));

  run "fragmented free capacity does not latch pressure or the hard guard" (fun () ->
      let settings = Gc.get () in
      Gc.set {settings with max_overhead = 1000000};
      Fun.protect ~finally:(fun () -> Gc.set settings; restore ()) (fun () ->
          Gc.full_major ();
          let base = Runtime_memory.usage () in
          let count = max 700000 (base.live_bytes / 20) in
          let populate () =
            let all = Array.init count (fun index -> Array.make 5 index) in
            Gc.full_major ();
            Array.init (count / 100) (fun index -> all.(index * 100)) in
          let survivors = populate () in
          Gc.full_major (); Gc.full_major ();
          let stat = Runtime_memory.usage () in
          let mib = 1024 * 1024 in
          let budget = max 16 ((2 * stat.live_bytes + mib - 1) / mib) in
          Runtime_memory.configure ~mebibytes:budget;
          let use = Runtime_memory.usage () in
          check "the fixture retains allocated capacity beyond its configured budget" (use.heap_bytes > budget * mib);
          check "the live-data estimate remains below admission pressure" (use.estimated_live_bytes < budget * mib * 3 / 4);
          check "reusable capacity does not deny work" (not (Runtime_memory.pressured ()) && not (Runtime_memory.exhausted ()));
          let control = Search_control.start Search_control.default in
          Search_control.poll control;
          ignore (Sys.opaque_identity survivors)));

  run "discarded major allocations cannot falsely exhaust configured live memory" (fun () ->
      let settings = Gc.get () in
      Gc.set {settings with space_overhead = 1000000; max_overhead = 1000000};
      Fun.protect ~finally:(fun () -> Gc.set settings; restore ()) (fun () ->
          Gc.full_major ();
          let mib = 1024 * 1024 in
          let live = (Gc.quick_stat ()).live_words * (Sys.word_size / 8) in
          let budget = live / mib + 4 in
          Runtime_memory.configure ~mebibytes:budget;
          ignore (Runtime_memory.usage ());
          let discarded () =
            for index = 0 to 95 do
              ignore (Sys.opaque_identity (Array.make 16384 index))
            done in
          discarded ();
          let before = Runtime_memory.usage () in
          (* Natural cycles may complete while building the fixture. The
             relevant contract is that the estimate exceeds the allowance
             even though its unreachable allocations can still be reclaimed. *)
          check "allocation accounting crosses the configured allowance"
            (before.estimated_live_bytes >= budget * mib);
          check "collection confirms that discarded arrays are not occupied proof data"
            (not (Runtime_memory.exhausted ()));
          let after = Runtime_memory.usage () in
          check "the refusal path actually confirmed a fresh GC sample"
            (after.major_collections > before.major_collections && after.live_bytes < budget * mib);
          let forced = (Gc.quick_stat ()).forced_major_collections in
          for _ = 1 to 1000 do ignore (Runtime_memory.exhausted ()) done;
          check "ordinary polls do not force collection repeatedly"
            ((Gc.quick_stat ()).forced_major_collections = forced)));

  run "GC confirmation completes while a client mutex blocks another domain" (fun () ->
      let settings = Gc.get () in
      Gc.set {settings with space_overhead = 1000000};
      Fun.protect ~finally:(fun () -> Gc.set settings; restore ()) (fun () ->
          Gc.full_major ();
          let mib = 1024 * 1024 in
          let live = (Gc.quick_stat ()).live_words * (Sys.word_size / 8) in
          Runtime_memory.configure ~mebibytes:(live / mib + 4);
          ignore (Runtime_memory.usage ());
          let mutex = Mutex.create () and waiting = Atomic.make false in
          Mutex.lock mutex;
          let other = Domain.spawn (fun () ->
              Atomic.set waiting true;
              Mutex.lock mutex;
              Mutex.unlock mutex) in
          while not (Atomic.get waiting) do Domain.cpu_relax () done;
          let discard () = for index = 0 to 95 do ignore (Sys.opaque_identity (Array.make 16384 index)) done in
          discard ();
          let accepted = not (Runtime_memory.exhausted ()) in
          Mutex.unlock mutex;
          Domain.join other;
          check "a blocked peer and held client lock do not deadlock confirmation" accepted));

  run "an explicit collection invalidates a stale high live-data confirmation" (fun () ->
      Gc.full_major ();
      let mib = 1024 * 1024 in
      let live = (Gc.quick_stat ()).live_words * (Sys.word_size / 8) in
      Runtime_memory.configure ~mebibytes:(live / mib + 2);
      Fun.protect ~finally:restore (fun () ->
          ignore (Runtime_memory.usage ());
          let held = ref (Some (Array.make (1024 * 1024) 0)) in
          ignore (Sys.opaque_identity held);
          check "the original reachable array genuinely exceeds the budget" (Runtime_memory.exhausted ());
          held := None;
          Gc.full_major ();
          check "collection after releasing roots restores work without changing the budget"
            (not (Runtime_memory.exhausted ()))));

  run "recovery is local and preserves cancellation and exceptions" (fun () ->
      let held = Array.make (2 * 1024 * 1024) 0 in
      Gc.full_major ();
      Runtime_memory.configure ~mebibytes:1;
      Fun.protect ~finally:restore (fun () ->
          check "actually live data still exhausts its allowance" (Runtime_memory.exhausted ());
          check "confirmed admission pressure still rejects genuinely retained data"
            (Runtime_memory.confirmed_pressure ());
          let control = Search_control.start Search_control.default in
          Runtime_memory.with_recovery (fun () ->
              Search_control.poll control;
              Runtime_memory.with_recovery (fun () -> Search_control.poll control);
              check "nested recovery restores its enclosing permission" (not (Runtime_memory.exhausted ()));
              let other = Domain.spawn Runtime_memory.exhausted in
              check "another domain never inherits recovery permission" (Domain.join other));
          check "the ordinary guard returns after recovery" (Runtime_memory.exhausted ());
          check "a recovery exception preserves its identity"
            (try Runtime_memory.with_recovery (fun () -> if Sys.opaque_identity true then raise Exit); false with Exit -> true);
          check "an exception cannot leave recovery enabled" (Runtime_memory.exhausted ());
          let stopped = ref false in
          let control = Search_control.start {Search_control.default with cancelled = (fun () -> !stopped)} in
          stopped := true;
          check "recovery does not waive cancellation"
            (try Runtime_memory.with_recovery (fun () -> Search_control.poll control); false with Search_control.Cancelled -> true);
          ignore (Sys.opaque_identity held)));

  run "major allocation since the baseline is charged before another major cycle" (fun () ->
      let settings = Gc.get () in
      Gc.set {settings with space_overhead = 1000000};
      Fun.protect ~finally:(fun () -> Gc.set settings; restore ()) (fun () ->
          Gc.full_major ();
          Runtime_memory.configure ~mebibytes:8192;
          let observed = ref false in
          let held = Array.init 16 (fun _ ->
              let before = Runtime_memory.usage () in
              let value = Array.make 16384 0 in
              let after = Runtime_memory.usage () in
              if before.major_collections = after.major_collections then (
                observed := true;
                check "new major allocation is counted despite the old completed-cycle baseline"
                  (after.estimated_live_bytes >= before.estimated_live_bytes + 16384 * (Sys.word_size / 8)));
              value) in
          check "the fixture observes allocation without a completed major cycle" !observed;
          ignore (Sys.opaque_identity held)));

  run "guard polling keeps its temporary allocation bounded" (fun () ->
      Fun.protect ~finally:restore (fun () ->
          Runtime_memory.configure ~mebibytes:8192;
          ignore (Runtime_memory.usage ());
          let before = Gc.allocated_bytes () in
          for _ = 1 to 1000 do ignore (Runtime_memory.exhausted ()) done;
          let bytes = Gc.allocated_bytes () -. before in
          (* Include counter/stat records and a little epoch-transition slack;
             constructing a public usage record and a fresh DLS option/pair
             at each guard poll exceeded this bound on supported OCaml. *)
          check "configured polling avoids repeated unused metadata records"
            (bytes < float_of_int (1000 * 44 * (Sys.word_size / 8) + 4096));
          Runtime_memory.configure ~mebibytes:0;
          let before = Gc.allocated_bytes () in
          for _ = 1 to 1000 do ignore (Runtime_memory.exhausted ()) done;
          check "disabled guards do not sample or allocate per poll"
            (Gc.allocated_bytes () -. before < 4096.)));

  run "owned domains seed before their first user allocation" (fun () ->
      let settings = Gc.get () in
      Gc.set {settings with space_overhead = 1000000};
      Fun.protect ~finally:(fun () -> Gc.set settings; restore ()) (fun () ->
          let prepare () =
            Gc.full_major ();
            let live = (Gc.quick_stat ()).live_words * (Sys.word_size / 8) in
            Runtime_memory.configure ~mebibytes:(live / (1024 * 1024) + 2);
            ignore (Runtime_memory.usage ()) in
          let allocate_then_poll () =
            let before = (Gc.quick_stat ()).major_collections in
            let held = Array.init 32 (fun _ -> Array.make 16384 0) in
            let after = (Gc.quick_stat ()).major_collections in
            let exhausted = Runtime_memory.exhausted () in
            ignore (Sys.opaque_identity held);
            before, after, exhausted in
          prepare ();
          let before, after, exhausted = Domain.join (Domain_budget.spawn allocate_then_poll) in
          check_eq "new-domain fixture allocates before its first user poll without a major cycle"
            ~show:string_of_int before after;
          check "owned-domain initial allocation is charged" exhausted));

  run "a confirmed high sample keeps refusing across a later collection that still finds it" (fun () ->
      Gc.full_major ();
      let mib = 1024 * 1024 in
      let live = (Gc.quick_stat ()).live_words * (Sys.word_size / 8) in
      Runtime_memory.configure ~mebibytes:(live / mib + 2);
      Fun.protect ~finally:restore (fun () ->
          ignore (Runtime_memory.usage ());
          let held = ref (Some (Array.make (1024 * 1024) 0)) in
          ignore (Sys.opaque_identity held);
          check "the reachable array is confirmed above the budget" (Runtime_memory.exhausted ());
          (match Runtime_memory.exhaustion () with
           | Some (Live_data {live_bytes; budget_bytes}) ->
               check "the live-data report states the budget and the data above it" (live_bytes >= budget_bytes)
           | Some (Footprint _) | None -> check "the guard names live data as what it reached" false);
          (* A cycle the guard did not force supersedes the confirmation's
             epoch while the throttle withholds another forced collection. *)
          Gc.major ();
          check "an unforced completed cycle that still finds it does not lift the refusal"
            (Runtime_memory.exhausted () && Runtime_memory.confirmed_pressure ());
          held := None;
          Gc.major (); Gc.major ();
          check "a later completed cycle below the budget lifts it" (not (Runtime_memory.exhausted ()))));

  (* Physical memory far beyond this process: only the injected footprint
     can reach the threshold. *)
  let physical = 1_000_000_000_000 in
  let footprint = ref 0 and samples = ref 0 in
  let host percent =
    footprint := physical / 100 * percent;
    Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> incr samples; !footprint) ~available:(fun () -> 0) in
  let without_host () = Runtime_memory.install_host ~physical_bytes:0 ~footprint:(fun () -> 0) ~available:(fun () -> 0); restore () in

  run "no budget stands unless one is asked for" (fun () ->
      Fun.protect ~finally:without_host (fun () ->
          host 10;
          Runtime_memory.configure ~mebibytes:0;
          let use = Runtime_memory.usage () in
          check "without an explicit limit nothing is budgeted"
            (use.limit_bytes = None && use.budget_source = Runtime_memory.Disabled
             && use.physical_bytes = Some physical && use.footprint_bytes = Some (physical / 10));
          Runtime_memory.configure ~mebibytes:4096;
          check "an explicit limit is the budget"
            ((Runtime_memory.usage ()).budget_source = Runtime_memory.Explicit
             && (Runtime_memory.usage ()).limit_bytes = Some (4096 * 1024 * 1024))));

  run "the process footprint is pressure to relieve and never stops work" (fun () ->
      Fun.protect ~finally:without_host (fun () ->
          Runtime_memory.configure ~mebibytes:0;
          host 40;
          check "a footprint below 45% of physical memory is not pressure" (not (Runtime_memory.footprint_pressured ()));
          host 50;
          check "45% is pressure to relieve, which restrains nothing"
            (Runtime_memory.footprint_pressured () && not (Runtime_memory.pressured ()));
          host 69;
          check "below 70% the footprint is not dangerous" (not (Runtime_memory.footprint_dangerous ()));
          host 84;
          check "near exhausting the host it is dangerous, yet restrains nothing while live data is far below it"
            (Runtime_memory.footprint_dangerous () && not (Runtime_memory.live_dangerous ())
             && not (Runtime_memory.pressured ()));
          host 85;
          check "at 85% it restrains work whatever live data is, and says so"
            (not (Runtime_memory.live_dangerous ()) && Runtime_memory.pressured ()
             && match Runtime_memory.restraint () with
             | Some (Runtime_memory.Host_footprint _) -> true
             | Some (Runtime_memory.Near_budget _ | Runtime_memory.Host_live _ | Runtime_memory.Host_available _)
             | None -> false)));

  run "pressure asks the registered owners to drop disposable state, once a second, and forgets collected owners" (fun () ->
      Fun.protect ~finally:without_host (fun () ->
          Runtime_memory.configure ~mebibytes:0;
          let relieved = ref 0 in
          let owner = ref (Some (ref 0)) in
          (match !owner with Some owner -> Runtime_memory.register_relief owner (fun _ -> incr relieved) | None -> ());
          host 10;
          Runtime_memory.relieve ();
          check "no pressure drops nothing" (!relieved = 0);
          host 50;
          Runtime_memory.relieve ();
          check "a footprint under relief pressure asks the owner" (!relieved = 1);
          Runtime_memory.relieve ();
          check "and not again within the second" (!relieved = 1);
          Unix.sleepf 1.1;
          Runtime_memory.relieve ();
          check "but again after it" (!relieved = 2);
          owner := None;
          Gc.full_major ();
          Unix.sleepf 1.1;
          Runtime_memory.relieve ();
          check "a collected owner is not asked" (!relieved = 2)));

  run "a host short of available memory restrains work, whoever holds it" (fun () ->
      (* Physical memory far beyond this process, of which the injected
         share is available: neither live data nor the footprint restrains. *)
      Fun.protect ~finally:without_host (fun () ->
          Runtime_memory.configure ~mebibytes:0;
          let available percent =
            Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> physical / 10)
              ~available:(fun () -> physical / 100 * percent) in
          available 21;
          check "a fifth of the host available restrains nothing"
            (not (Runtime_memory.host_short ()) && not (Runtime_memory.pressured ())
             && (Runtime_memory.usage ()).available_bytes = Some (physical / 100 * 21));
          available 19;
          check "less restrains work, and says why"
            (Runtime_memory.host_short () && Runtime_memory.pressured ()
             && not (Runtime_memory.live_dangerous ()) && not (Runtime_memory.footprint_dangerous ())
             && match Runtime_memory.restraint () with
             | Some (Runtime_memory.Host_available {available_bytes; _}) -> available_bytes = physical / 100 * 19
             | Some (Runtime_memory.Near_budget _ | Runtime_memory.Host_live _ | Runtime_memory.Host_footprint _)
             | None -> false);
          available 0;
          check "a host that reports no available memory is not short of it"
            (not (Runtime_memory.host_short ()) && (Runtime_memory.usage ()).available_bytes = None)));

  run "live data near exhausting the host restrains work, and never refuses or stops it" (fun () ->
      Fun.protect ~finally:without_host (fun () ->
          Runtime_memory.configure ~mebibytes:0;
          (* Physical memory of a quarter of the live data's size: the live
             data is beyond all of it, whatever the footprint, and stays so
             unless a collection finds three quarters of it garbage. *)
          let live = (Runtime_memory.usage ()).estimated_live_bytes in
          Runtime_memory.install_host ~physical_bytes:(live / 4) ~footprint:(fun () -> 0) ~available:(fun () -> 0);
          let control = Search_control.start Search_control.default in
          check "it restrains work, and never refuses or stops it"
            (Runtime_memory.live_dangerous () && Runtime_memory.pressured ()
             && not (Runtime_memory.footprint_dangerous ())
             && not (Runtime_memory.confirmed_pressure ()) && not (Runtime_memory.exhausted ())
             && (try Search_control.poll control; true with Search_control.Resource_limit _ -> false));
          Runtime_memory.install_host ~physical_bytes:(live * 100) ~footprint:(fun () -> live * 84) ~available:(fun () -> 0);
          check "a hundredth of physical memory restrains nothing, even beside a dangerous footprint"
            (Runtime_memory.footprint_dangerous () && not (Runtime_memory.pressured ()))));

  run "live data restrains work once the footprint it implies nears physical memory" (fun () ->
      let settings = Gc.get () in
      Fun.protect ~finally:(fun () -> Gc.set settings; without_host ()) (fun () ->
          Runtime_memory.configure ~mebibytes:0;
          Gc.set {settings with space_overhead = 60};
          Gc.full_major ();
          let live = (Runtime_memory.usage ()).estimated_live_bytes in
          (* With free space of 60% beside it, live data of half physical
             memory implies a footprint of 80% of it. *)
          Runtime_memory.install_host ~physical_bytes:(live * 2) ~footprint:(fun () -> 0) ~available:(fun () -> 0);
          check "live data of half physical memory restrains work" (Runtime_memory.live_dangerous ());
          Runtime_memory.install_host ~physical_bytes:(live * 4) ~footprint:(fun () -> 0) ~available:(fun () -> 0);
          check "a quarter implies 40% and restrains nothing" (not (Runtime_memory.live_dangerous ()))));

  run "the host's limit judges the live data a collection confirms, not garbage, confirming once a rest" (fun () ->
      (* A completed cycle samples 128 MiB that are then discarded, so the
         estimate counts them until the next cycle, as a server's counts
         the garbage a cycle has not swept. Nothing allocates enough
         meanwhile to complete another. The limit lies halfway between the
         live data and the estimate. *)
      let settings = Gc.get () in
      Fun.protect ~finally:(fun () -> Gc.set settings; without_host ()) (fun () ->
          Runtime_memory.configure ~mebibytes:0;
          Gc.set {settings with space_overhead = 100};
          Gc.full_major ();
          let mib = 1024 * 1024 in
          let live = (Runtime_memory.usage ()).estimated_live_bytes in
          let garbage = 128 * mib in
          let discarded () =
            let held = ref (Some (Array.init (garbage / (16384 * 8)) (fun index -> Array.make 16384 index))) in
            Gc.major ();
            held := None;
            (Runtime_memory.usage ()).estimated_live_bytes in
          let forced () = (Gc.quick_stat ()).forced_major_collections in
          let limit = live + garbage / 2 in
          let host_for limit = Runtime_memory.install_host ~physical_bytes:(limit / 70 * 200) ~footprint:(fun () -> 0) ~available:(fun () -> 0) in
          host_for limit;
          check "the fixture's estimate is beyond the limit" (discarded () > limit);
          check "an estimate no collection has confirmed restrains work"
            (Runtime_memory.pressured () && match Runtime_memory.restraint () with
             | Some (Runtime_memory.Host_live {confirmed = false; _}) -> true
             | Some (Runtime_memory.Near_budget _ | Runtime_memory.Host_live _ | Runtime_memory.Host_footprint _
                    | Runtime_memory.Host_available _)
             | None -> false);
          let before = forced () in
          Runtime_memory.reclaim ();
          check "relief confirms it by a full collection, which finds the live data below the limit"
            (forced () > before && not (Runtime_memory.pressured ()));
          check "the fixture's estimate is beyond the limit again" (discarded () > limit);
          let before = forced () in
          check "garbage restrains nothing while the confirmation is fresh" (not (Runtime_memory.pressured ()));
          Runtime_memory.reclaim ();
          check "and relief collects no more within the confirmation's rest" (forced () = before);
          host_for (live / 2);
          check "confirmed live data beyond the limit restrains work, and the restraint gives it"
            (Runtime_memory.pressured () && match Runtime_memory.restraint () with
             | Some (Runtime_memory.Host_live {confirmed = true; live_bytes; _}) -> live_bytes < limit
             | Some (Runtime_memory.Near_budget _ | Runtime_memory.Host_live _ | Runtime_memory.Host_footprint _
                    | Runtime_memory.Host_available _)
             | None -> false)));

  run "a protected host has no budget unless one is asked for, and then stops at a footprint a compaction leaves" (fun () ->
      Fun.protect ~finally:without_host (fun () ->
          host 10;
          Runtime_memory.configure ~mebibytes:0;
          Runtime_memory.protect_host ();
          host 99;
          check "asked for none, there is neither a budget nor a stop, whatever the footprint"
            (let use = Runtime_memory.usage () in
             use.limit_bytes = None && use.budget_source = Runtime_memory.Disabled
             && use.footprint_stop_bytes = None && Runtime_memory.exhaustion () = None);
          host 10;
          Runtime_memory.configure ~mebibytes:(physical / 100 * 30 / (1024 * 1024));
          Runtime_memory.protect_host ();
          let stop = 2 * (physical / 100 * 30 / (1024 * 1024) * 1024 * 1024) in
          check "a budget asked for stands, with a footprint stop of twice it"
            (let use = Runtime_memory.usage () in
             use.budget_source = Runtime_memory.Explicit && use.footprint_stop_bytes = Some stop);
          host 59;
          check "a footprint below the stop stops nothing" (Runtime_memory.exhaustion () = None);
          host 61;
          let compactions = (Gc.quick_stat ()).compactions in
          (match Runtime_memory.exhaustion () with
           | Some (Footprint {footprint_bytes; stop_bytes}) ->
               check "a footprint a compaction leaves at its stop stops work, saying both"
                 (footprint_bytes = physical / 100 * 61 && stop_bytes = stop
                  && (Gc.quick_stat ()).compactions > compactions)
           | Some (Live_data _) | None -> check "the footprint stops work" false);
          let compactions = (Gc.quick_stat ()).compactions in
          let control = Search_control.start Search_control.default in
          check "it keeps stopping work, as a memory limit, without compacting again"
            ((try Search_control.poll control; false with
               | Search_control.Resource_limit {cause = Control_exception.Memory; _} -> true)
             && (Gc.quick_stat ()).compactions = compactions);
          let before = (Gc.quick_stat ()).compactions in
          Runtime_memory.install_host ~physical_bytes:physical ~available:(fun () -> 0)
            ~footprint:(fun () -> physical / 100 * (if (Gc.quick_stat ()).compactions > before then 40 else 61));
          check "a footprint a compaction brings back below its stop stops nothing"
            (Runtime_memory.exhaustion () = None && (Gc.quick_stat ()).compactions > before);
          Runtime_memory.configure ~mebibytes:600_000;
          Runtime_memory.protect_host ();
          check "a large budget asked for has a stop of at most 80% of physical memory"
            (let use = Runtime_memory.usage () in
             use.limit_bytes = Some (600_000 * 1024 * 1024) && use.footprint_stop_bytes = Some (physical / 100 * 80));
          Runtime_memory.configure ~mebibytes:8192;
          check "configuring a budget again removes the stop" ((Runtime_memory.usage ()).footprint_stop_bytes = None)));

  run "hot polls sample the footprint at most every 250 ms" (fun () ->
      Fun.protect ~finally:without_host (fun () ->
          host 10;
          Runtime_memory.configure ~mebibytes:0;
          samples := 0;
          let started = Unix.gettimeofday () in
          for _ = 1 to 10000 do ignore (Runtime_memory.footprint_pressured ()) done;
          let elapsed = Unix.gettimeofday () -. started in
          check "polls share cached samples"
            (!samples >= 1 && !samples <= 1 + int_of_float (Float.ceil (elapsed /. 0.25)))));

  run "a live heap above the footprint backstop skips automatic compaction while the host has room" (fun () ->
      let settings = Gc.get () in
      Gc.set {settings with space_overhead = 120; max_overhead = 1000000};
      Fun.protect
        ~finally:(fun () -> without_host (); Runtime_memory.reclaim (); Gc.set settings)
        (fun () ->
          Runtime_memory.configure ~mebibytes:0;
          Gc.full_major ();
          let live = (Runtime_memory.usage ()).live_bytes in
          let physical = live / 2 in
          Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> live)
            ~available:(fun () -> physical / 2);
          let before = (Gc.quick_stat ()).compactions in
          Runtime_memory.reclaim ();
          check "relief lowers overhead and limits admission without compacting"
            ((Gc.quick_stat ()).compactions = before && (Gc.get ()).space_overhead = 40
             && Runtime_memory.pressured ());
          check "explicit compaction is still available" (Runtime_memory.compact ~reason:"a test")));

  run "a pressured footprint compacts once a minute and lowers the space overhead until it recedes" (fun () ->
      let settings = Gc.get () in
      Gc.set {settings with space_overhead = 120};
      Fun.protect ~finally:(fun () -> Gc.set settings; without_host ()) (fun () ->
          Runtime_memory.For_test.forget_compactions ();
          host 50;
          Runtime_memory.configure ~mebibytes:0;
          check "a compaction is asked for first" (Runtime_memory.compact ~reason:"a test");
          let compactions = (Gc.quick_stat ()).compactions in
          Runtime_memory.reclaim ();
          check "pressure compacts the heap and lowers the space overhead, however lately it was compacted on request"
            ((Gc.quick_stat ()).compactions > compactions && (Gc.get ()).space_overhead = 40);
          let compactions = (Gc.quick_stat ()).compactions in
          host 50;
          Runtime_memory.reclaim ();
          check "continuing pressure does not compact again within the minute"
            ((Gc.quick_stat ()).compactions = compactions && (Gc.get ()).space_overhead = 40);
          host 10;
          Runtime_memory.reclaim ();
          check "the configured space overhead returns once the footprint recedes"
            ((Gc.get ()).space_overhead = 120)));

  run "explicit compaction does not reenter automatic collection ownership" (fun () ->
      Fun.protect ~finally:without_host (fun () ->
          let nested = ref None in
          Runtime_memory.configure ~mebibytes:0;
          Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () ->
              nested := Some (Runtime_memory.compact ~reason:"a test"); physical / 10) ~available:(fun () -> 0);
          Runtime_memory.reclaim ();
          check "the nested collector returns busy instead of compacting or waiting" (!nested = Some false)));

  (* A domain counted as working until the returned function releases it,
     as a theory check beside the caller would be. *)
  let other_working () =
    let mutex = Mutex.create () and inside = Atomic.make false in
    Mutex.lock mutex;
    let other = Domain.spawn (fun () -> Runtime_memory.working (fun () ->
        Atomic.set inside true; Mutex.lock mutex; Mutex.unlock mutex)) in
    while not (Atomic.get inside) do Domain.cpu_relax () done;
    fun () -> Mutex.unlock mutex; Domain.join other in

  run "a responsive process stops the world for relief only while no domain works" (fun () ->
      Fun.protect ~finally:(fun () -> Runtime_memory.For_test.serve_in_batch (); without_host ();
                             Runtime_memory.For_test.forget_compactions ()) (fun () ->
          Runtime_memory.serve_responsively ();
          Runtime_memory.configure ~mebibytes:0;
          Runtime_memory.For_test.forget_compactions ();
          Gc.full_major ();
          (* A footprint that retains a passed peak, on a host far larger. *)
          let live = (Runtime_memory.usage ()).live_bytes in
          Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> 3 * live + 1024 * 1024 * 1024)
            ~available:(fun () -> 0);
          check "the fixture's footprint retains a passed peak" (Runtime_memory.retaining ());
          let compactions () = (Gc.quick_stat ()).compactions in
          let before = compactions () in
          Runtime_memory.working Runtime_memory.reclaim;
          check "relief from within work does not compact" (compactions () = before);
          check "nor does settling from within work" (not (Runtime_memory.working (fun () -> Runtime_memory.settle ~reason:"a test")));
          let release = other_working () in
          Runtime_memory.reclaim ();
          let settled = Runtime_memory.settle ~reason:"a test" in
          release ();
          check "relief and settling beside another domain's work do not compact" (compactions () = before && not settled);
          check "the process is not quiet while a domain works, and is once none does"
            (Runtime_memory.working Runtime_memory.quiet_seconds = 0. && Runtime_memory.quiet_seconds () >= 0.);
          Runtime_memory.reclaim ();
          check "relief compacts once no domain works and the pause would be short" (compactions () > before)));

  let other_parked () =
    let mutex = Mutex.create () and inside = Atomic.make false in
    Mutex.lock mutex;
    let other = Domain.spawn (fun () -> Runtime_memory.working (fun () -> Runtime_memory.parked (fun () ->
        Atomic.set inside true; Mutex.lock mutex; Mutex.unlock mutex))) in
    while not (Atomic.get inside) do Domain.cpu_relax () done;
    fun () -> Mutex.unlock mutex; Domain.join other in

  run "a parked wait computes nothing, and a drain compacts beside one but beside no domain computing" (fun () ->
      Fun.protect ~finally:(fun () -> Runtime_memory.For_test.serve_in_batch (); without_host ();
                             Runtime_memory.For_test.forget_compactions ()) (fun () ->
          Runtime_memory.serve_responsively ();
          Runtime_memory.configure ~mebibytes:0;
          Runtime_memory.For_test.forget_compactions ();
          let idle = Runtime_memory.computing_domains () in
          check "a working domain computes, and one parked does not, however they nest"
            (Runtime_memory.working (fun () ->
                 let inside = Runtime_memory.computing_domains () in
                 let parked = Runtime_memory.parked (fun () -> Runtime_memory.working Runtime_memory.computing_domains) in
                 inside = idle + 1 && parked = idle && Runtime_memory.computing_domains () = idle + 1)
             && Runtime_memory.computing_domains () = idle);
          check "a parked wait outside work changes nothing" (Runtime_memory.parked Runtime_memory.computing_domains = idle);
          check "an exception leaves the parked wait and the work"
            ((try Runtime_memory.working (fun () -> Runtime_memory.parked (fun () -> if Sys.opaque_identity true then raise Exit))
              with Exit -> ());
             Runtime_memory.computing_domains () = idle);
          Gc.full_major ();
          let live = (Runtime_memory.usage ()).live_bytes in
          Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> 3 * live + 1024 * 1024 * 1024)
            ~available:(fun () -> 0);
          let before = Runtime_memory.compactions () in
          let release = other_working () in
          check "a drained pool does not compact beside a domain computing" (not (Runtime_memory.compact_drained ()));
          Runtime_memory.request_drain ();
          Runtime_memory.reclaim ();
          check "nor does a drain asked for, which waits for it"
            (Runtime_memory.drain_requested () && Runtime_memory.compactions () = before);
          release ();
          let release = other_parked () in
          check "a domain parked does not compute" (Runtime_memory.computing_domains () = idle && idle = 0);
          Runtime_memory.reclaim ();
          check "a drain asked for compacts at the first relief that finds nothing computing"
            (Runtime_memory.compactions () = before + 1 && not (Runtime_memory.drain_requested ())
             && match (Runtime_memory.pauses ()).latest with
             | Some {compaction = true; cause = Runtime_memory.Drained; _} -> true
             | Some _ | None -> false);
          check "and begins the rest between drains" (not (Runtime_memory.drain_rested ()));
          check "a drained pool compacts beside a parked domain, whatever the rest" (Runtime_memory.compact_drained ());
          release ();
          Runtime_memory.For_test.forget_compactions ();
          check "with the rest forgotten, a drain may begin" (Runtime_memory.drain_rested ());
          Runtime_memory.request_drain ();
          Runtime_memory.abandon_drain ();
          check "a drain given up drops its request and begins the same rest"
            (not (Runtime_memory.drain_rested ()) && not (Runtime_memory.drain_requested ()))));

  run "a responsive process confirms live data by a full collection only while no other domain works" (fun () ->
      let settings = Gc.get () in
      Gc.set {settings with space_overhead = 1000000; max_overhead = 1000000};
      Fun.protect ~finally:(fun () -> Gc.set settings; Runtime_memory.For_test.serve_in_batch (); restore ()) (fun () ->
          Runtime_memory.serve_responsively ();
          Gc.full_major ();
          let mib = 1024 * 1024 in
          let live = (Gc.quick_stat ()).live_words * (Sys.word_size / 8) in
          let budget = live / mib + 4 in
          Runtime_memory.configure ~mebibytes:budget;
          ignore (Runtime_memory.usage ());
          let discard () = for index = 0 to 95 do ignore (Sys.opaque_identity (Array.make 16384 index)) done in
          let forced () = (Gc.quick_stat ()).forced_major_collections in
          let release = other_working () in
          discard ();
          let before = forced () in
          let crossed = (Runtime_memory.usage ()).estimated_live_bytes >= budget * mib in
          let refused = Runtime_memory.exhausted () in
          let compacted = Runtime_memory.compact ~reason:"a test" in
          let after = forced () in
          (* A domain's exit may itself complete a cycle, so the garbage is
             made again once it has gone. *)
          release ();
          check "the estimate crosses the budget" crossed;
          check "beside another domain's work, garbage is neither confirmed nor refused"
            (not refused && after = before);
          check "nor is an explicit compaction run" (not compacted);
          discard ();
          let before = forced () in
          check "alone, the estimate crosses the budget again"
            ((Runtime_memory.usage ()).estimated_live_bytes >= budget * mib);
          check "and is confirmed by a full collection, which finds it garbage"
            (not (Runtime_memory.exhausted ()) && forced () > before)));

  run "the host reports this process's footprint within physical memory" (fun () ->
      let physical = Graded_host.Process_memory.physical_bytes () in
      let before = Graded_host.Process_memory.footprint_bytes () in
      (* Pseudo-random bytes, which the host can neither compress nor share,
         so that no memory pressure shrinks what they occupy. *)
      let random = Random.State.make [|64|] in
      let touched = Bytes.create (64 * 1024 * 1024) in
      for word = 0 to Bytes.length touched / 8 - 1 do
        Bytes.set_int64_ne touched (8 * word) (Random.State.bits64 random)
      done;
      let after = Graded_host.Process_memory.footprint_bytes () in
      check "physical memory is reported" (physical > 0);
      check "the footprint is positive and below physical memory" (before > 0 && after < physical);
      check "writing 64 MiB grows the footprint" (after - before >= 32 * 1024 * 1024);
      check "the peak footprint is at least the footprint, and within physical memory"
        (let peak = Graded_host.Process_memory.peak_footprint_bytes () in peak >= after && peak < physical);
      check "the swap in use is a size" (Graded_host.Process_memory.swap_used_bytes () >= 0);
      check "the host's available memory is positive and within physical memory"
        (let available = Graded_host.Process_memory.available_bytes () in available > 0 && available <= physical);
      ignore (Sys.opaque_identity touched));

  run "a timer leaves out the time every domain stood still for a compaction" (fun () ->
      let now = ref 0. in
      let timer = Runtime_memory.start_timer ~clock:(fun () -> !now) () in
      let before = Runtime_memory.stopped_seconds () in
      check "the compaction runs" (Runtime_memory.compact ~reason:"a test");
      let stopped = Runtime_memory.stopped_seconds () -. before in
      check "the compaction counts as time stood still" (stopped > 0.);
      now := 2. +. stopped;
      check "the timer counts the clock's advance less the compaction"
        (Float.abs (Runtime_memory.working_seconds timer -. 2.) < 1e-6);
      now := stopped /. 2.;
      check "and never less than nothing" (Runtime_memory.working_seconds timer = 0.);
      let later = Runtime_memory.start_timer ~clock:(fun () -> !now) () in
      now := !now +. 1.;
      check "a timer started after the compaction leaves out none of it"
        (Float.abs (Runtime_memory.working_seconds later -. 1.) < 1e-6));
  finish ()
