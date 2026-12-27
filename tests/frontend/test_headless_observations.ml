(** Final facts do not require editor snapshots; source queries upgrade lazily. *)
open Graded
open Graded_editor
open Check

let base = Foundation.create (Bootstrap.create ())
let id = Ident.of_string
let theory_name = Theory_name.of_string
let source text = Source.make ~uri:"file:///Example.grd" ~version:1 text
let document source = Theory_syntax.parse source |> Result.map_error Theory_syntax.summary |> success
let initial document = Theory.import ~name:document.Theory_syntax.name base []
let pending (checked : Theory_document.checked) = List.exists (fun (result : Theory_document.result) ->
    Theory_document.pending result.proof) checked.results
let facts theory = (Theory.fact theory (id "Example.identity")).theorems
let equal_snapshots left right =
  List.length left = List.length right && List.for_all2 (fun (a : Proof_check.snapshot) (b : Proof_check.snapshot) ->
      a.range = b.range && a.proof = b.proof && a.phase = b.phase && a.focused = b.focused
      && List.length a.goals = List.length b.goals
      && List.for_all2 (fun (a : Tactics.goal) (b : Tactics.goal) -> Kernel.alpha_equal a.w b.w) a.goals b.goals) left right

let () =
  run "headless native lemmas keep final facts and defer their editor graphs" (fun () ->
      let src = source {|theory Example where
lemma helper: shows ⊤ by truth
lemma identity:
  assumes premise: P
    shows P
proof -
  have kept: P by (exact premise)
  show P by (exact kept)
qed
|} in
      let doc = document src in
      let input = initial doc in
      let rich = Theory_document.check input doc |> success in
      let lean = Theory_document.check ~options:{Theory_document.default_check_options with observe = false} input doc |> success in
      check "native source proofs are pending observations" (pending lean && not (pending rich));
      check "headless checking publishes exactly the same proved fact"
        (List.for_all2 Judgement.equal (facts rich.theory) (facts lean.theory));
      check "warning and occurrence metadata do not require snapshots"
        (List.equal (fun (a : Theory_document.result) (b : Theory_document.result) ->
             a.warnings = b.warnings && List.equal equal_occurrence a.occurrences b.occurrences)
           rich.results lean.results);
      let expected = Theory_document.snapshots (List.nth rich.results 1).proof in
      let actual = Theory_document.snapshots (List.nth lean.results 1).proof in
      check "deferred replay has identical locations, phases and goals" (equal_snapshots expected actual);
      check "querying one lemma leaves its neighbour deferred"
        (Theory_document.pending (List.hd lean.results).proof && not (Theory_document.pending (List.nth lean.results 1).proof)));
  run "headless failed proofs recover their exact source-state query" (fun () ->
      let src = source {|theory Example where
lemma helper: shows ⊤ by truth
lemma identity: shows ⊥
proof -
  have kept: ⊤ by (exact helper)
  show ⊥ by assumption
qed
|} in
      let doc = document src in
      let input = initial doc in
      let check_failed observe =
        let prefix = ref None in
        let diagnostic = match Theory_document.check ~options:{Theory_document.default_check_options with observe; on_failure = Some (fun failed -> prefix := Some failed)} input doc with
          | Error diagnostic -> diagnostic | Ok _ -> failwith "false source proof succeeded" in
        diagnostic, Option.get !prefix in
      let rich_error, rich = check_failed true and lean_error, lean = check_failed false in
      check "failure diagnostics are identical" (rich_error = lean_error);
      check "failed headless observation graph is deferred" (Theory_document.pending lean.failed_proof);
      let cursor = Queries.at_offset (Document_text.make src) rich_error.primary.start in
      let expected = Queries.snapshot (Queries.prefix rich) cursor in
      let actual = Queries.snapshot (Queries.prefix lean) cursor in
      check "a failed-proof source query returns the same actual goals"
        (Option.equal (fun a b -> equal_snapshots [a] [b]) expected actual && Option.is_some actual);
      check "source query materialises only the failed observation" (not (Theory_document.pending lean.failed_proof));
      check "failure still cannot publish the attempted theorem" (Theory.find_fact lean.theory (id "Example.identity") = None));
  run "observed callers upgrade a warm headless entry without rebuilding nominal declarations" (fun () ->
      let src = source {|theory Example where
def own : prop where own = ⊤
lemma identity: shows own = own by refl
|} in
      let read name = if Theory_name.to_string name = "Example" then Ok src else Error "missing" in
      let authority = Theory_loader.authority base in
      let checked = Theory_loader.shared_check ~jobs:1 ~proposals:[] authority ~read [theory_name "Example"] |> success
        |> List.hd |> snd |> Result.map_error fst |> success in
      check "final-facts loading leaves native lemma pending" (pending (Option.get (Theory_loader.checked checked)));
      let _, observed = Theory_loader.shared_load ~jobs:1 authority ~read (theory_name "Example") |> success in
      check "warm query preserves the exact nominal final theory" (checked.theory == observed.theory);
      let doc = Option.get (Theory_loader.checked observed) in
      let command = List.nth doc.document.commands 1 in
      let offset = match command.node with Lemma lemma -> lemma.proof.range.start | _ -> assert false in
      let cursor = Queries.at_offset (Document_text.make src) offset in
      check "editor source query recovers proof state" (Queries.snapshot (Queries.checked observed) cursor <> None);
      let lexical = Queries.context (Queries.checked observed) cursor in
      check "replayed source context refers to the original nominal declaration"
        (List.hd (Theory.fact lexical (id "Example.own.def")).theorems
         == List.hd (Theory.fact checked.theory (id "Example.own.def")).theorems));
  run "opaque extension paths remain eagerly observed" (fun () ->
      let doc = document (source "theory Example where lemma identity: shows ⊤ by truth") in
      let checked = Theory_document.check ~options:{Theory_document.default_check_options with observe = false; extensions = [id "unused", (fun _ -> Tactics.all_tac)]} (initial doc) doc |> success in
      check "an extension cannot acquire an unsound native replay recipe"
        (not (pending checked) && Theory_document.snapshots (List.hd checked.results).proof <> []));
  run "deferred replay is single-flight and waiting requests can cancel" (fun () ->
      let src = source {|theory Example where
lemma identity: shows ⊤
proof -
  have kept: ⊤ by truth
  show ⊤ by (exact kept)
qed
|} in
      let doc = document src in
      let checked = Theory_document.check ~options:{Theory_document.default_check_options with observe = false} (initial doc) doc |> success in
      let observation = (List.hd checked.results).proof in
      let entered = Atomic.make false and release = Atomic.make false in
      let active = ref None in
      let deadline = Unix.gettimeofday () +. patience in
      let wait condition =
        while not (condition ()) do
          if Unix.gettimeofday () > deadline then failwith "observation concurrency fixture timed out";
          Unix.sleepf 0.001
        done in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          match !active with
          | Some control when Search_control.used control > 0 ->
              Atomic.set entered true; wait (fun () -> Atomic.get release); false
          | _ -> false)} in
      active := Some control;
      let leader = Domain.spawn (fun () -> Theory_document.snapshots ~control observation) in
      let followers = ref [] and cancelled_result = ref false in
      (match (fun () ->
           wait (fun () -> Atomic.get entered);
           check "in-progress pending status never blocks behind the replay" (Theory_document.pending observation);
           let waiting = Atomic.make 0 and stop = Atomic.make false in
           let cancelled_control = Search_control.start {Search_control.default with cancelled = (fun () ->
               ignore (Atomic.fetch_and_add waiting 1); Atomic.get stop)} in
           let cancelled = Domain.spawn (fun () ->
               match Theory_document.snapshots ~control:cancelled_control observation with
               | _ -> false | exception Search_control.Cancelled -> true) in
           wait (fun () -> Atomic.get waiting >= 5);
           Atomic.set stop true;
           cancelled_result := Domain.join cancelled;
           List.iter (fun _ ->
               let control = Search_control.start Search_control.default in
               let domain = Domain.spawn (fun () -> Theory_document.snapshots ~control observation, Search_control.used control) in
               followers := domain :: !followers) (List.init 6 Fun.id)) () with
       | () -> Atomic.set release true
       | exception error -> Atomic.set release true; ignore (Domain.join leader); raise error);
      let actual = Domain.join leader in
      check "cancelled waiter exits without waiting for the winning proof" !cancelled_result;
      List.iter (fun domain ->
          let snapshots, steps = Domain.join domain in
          check "all completed callers share the same memoised observations" (snapshots == actual);
          check "followers execute no additional proof steps" (steps = 0)) !followers;
      check "exactly the winner executes a source proof" (Search_control.used control > 0 && actual <> []));
  run "cancelled or exhausted source observations stay retryable" (fun () ->
      List.iter (fun cancel ->
          let doc = document (source "theory Example where lemma identity: shows ⊤ proof - have kept: ⊤ by truth show ⊤ by (exact kept) qed") in
          let checked = Theory_document.check ~options:{Theory_document.default_check_options with observe = false} (initial doc) doc |> success in
          let observation = (List.hd checked.results).proof in
          let stopped = ref false in
          let control = Search_control.start {Search_control.default with max_steps = (if cancel then 1000 else 1);
              cancelled = (fun () -> !stopped)} in
          stopped := cancel;
          check "interrupted replay propagates rather than caching no observations"
            (match Theory_document.snapshots ~control observation with
             | _ -> false
             | exception Search_control.Cancelled -> cancel
             | exception Diagnostic.Rejected diagnostic -> not cancel && diagnostic.exhausted);
          check "the original immutable source recipe survives interruption" (Theory_document.pending observation);
          check "a subsequent independent request can recover real observations" (Theory_document.snapshots observation <> []))
        [true; false]);
  run "resource faults inside replay release its lock before retry" (fun () ->
      List.iter (fun fault ->
          let doc = document (source "theory Example where lemma identity: shows ⊤ proof - have kept: ⊤ by truth show ⊤ by (exact kept) qed") in
          let checked = Theory_document.check ~options:{Theory_document.default_check_options with observe = false} (initial doc) doc |> success in
          let observation = (List.hd checked.results).proof and current = ref None in
          let control = Search_control.start {Search_control.default with cancelled = (fun () ->
              match !current with
              | Some control when Search_control.used control > 0 -> raise fault
              | _ -> false)} in
          current := Some control;
          check "an actual source replay fault propagates unchanged"
            (match Theory_document.snapshots ~control observation with
             | _ -> false | exception error -> error == fault);
          check "a fault never publishes partial observations" (Theory_document.pending observation);
          check "the replay lock is reusable after the fault" (Theory_document.snapshots observation <> []))
        [Out_of_memory; Stack_overflow; Search_control.Cancelled]);
  run "memoised observation continuations release their requesting source callbacks" (fun () ->
      let doc = document (source "theory Example where lemma identity: shows ⊤ by truth") in
      let checked = Theory_document.check ~options:{Theory_document.default_check_options with observe = false} (initial doc) doc |> success in
      let observation = (List.hd checked.results).proof and weak = Weak.create 1 in
      let replay () =
        let request_source = Source.make ~uri:"memory:///Request.grd" ~version:19 (String.make 65536 'x') in
        Weak.set weak 0 (Some request_source);
        let control = Search_control.start {Search_control.default with
            cancelled = (fun () -> Source.version request_source < 0);
            trace = Some (fun _ -> if Source.version request_source < 0 then failwith "unreachable source")} in
        Theory_document.snapshots ~control observation in
      let snapshots = replay () in
      Gc.full_major (); Gc.full_major ();
      check "live snapshots retain no source owned only by request callbacks" (not (Weak.check weak 0));
      check "the cached source observations themselves remain usable" (snapshots <> [] && Theory_document.snapshots observation == snapshots));
  run "a certified lemma image does not materialise its source-only locale prelude" (fun () ->
      let src = source {|theory Example where
locale Provided = fixes p q : prop assumes premise: p where
  lemma available: shows p by (rule premise)
  lemma independent: shows q ⇒ q by (intro; assumption)
end
locale Received = Inherited: Provided p q + fixes p q : prop
context Received where
  open Inherited
  lemma identity: shows p by (rule available)
end
|} in
      let doc = document src in
      let observe_image expected =
        let outcomes = ref [] in
        let image_theorem (command : Theory_syntax.command) ordinal _signature =
          match command.node with
          | Lemma lemma when Ident.to_string lemma.name = "identity" ->
              check "the image gets the original proof ordinal" (ordinal = 0);
              Some {Theory_document.stored_theorem = expected; stored_occurrences = []; stored_methods = []; stored_seconds = 0.}
          | _ -> None in
        let image_outcome _command ordinal hit = outcomes := (ordinal, hit) :: !outcomes in
        Theory_document.{image_theorem; image_outcome}, outcomes in
      let run ?image () =
        let computations = ref None in
        let command_profile : Theory_document.command_profile =
          {now = Unix.gettimeofday;
           on_command = (fun range _ _ _ _ counts ->
             if String.starts_with ~prefix:"lemma identity:" (String.trim (Source.slice range)) then
               computations := Some (Option.value ~default:0 (List.assoc_opt "local-deferred-computations" counts)))} in
        let options = {Theory_document.default_check_options with observe = false; image; command_profile = Some command_profile} in
        let checked = Theory_document.check ~options (initial doc) doc |> success in
        let result = List.find (fun (result : Theory_document.result) ->
            List.exists (fun (entity : Documentation.entity) ->
                Ident.to_string entity.name = "Example.Received.identity") result.declared) checked.results in
        result, Option.get !computations in
      let baseline, eager_forces = run () in
      check "the source path really materialises deferred locale values" (eager_forces > 0);
      let certificate = Option.get baseline.theorem in
      let accepted, accepts = observe_image certificate in
      let cached, cached_forces = run ~image:accepted () in
      check "the accepted certificate skipped the authored proof" (!accepts = [0, true] && not cached.source_checked);
      check "image acceptance never forces a source-only locale template" (cached_forces = 0);
      check "image acceptance publishes the same judgement"
        (Judgement.equal certificate (Option.get cached.theorem));
      check "observations of the image-backed lemma are still deferred" (Theory_document.pending cached.proof);
      let original_snapshots = Theory_document.snapshots baseline.proof in
      let recovered_snapshots = Theory_document.snapshots cached.proof in
      check "source replay reconstructs the same proof observations" (equal_snapshots original_snapshots recovered_snapshots);
      check "editor replay still exposes unmentioned inherited facts"
        (List.exists (fun (snapshot : Proof_check.snapshot) ->
             Option.fold ~none:false ~some:(fun (context : Proof_check.context_snapshot) ->
                 List.mem_assoc "independent" context.facts) snapshot.context) recovered_snapshots);
      let rejected, rejects = observe_image Logic.truth in
      let replayed, fallback_forces = run ~image:rejected () in
      check "an incompatible certificate uses the original source route" (!rejects = [0, false] && replayed.source_checked);
      check "certificate fallback materialises the original locale context" (fallback_forces = eager_forces);
      check "certificate fallback preserves the theorem and source metadata"
        (Judgement.equal certificate (Option.get replayed.theorem) && replayed.warnings = baseline.warnings
         && List.equal equal_occurrence replayed.occurrences baseline.occurrences));
  finish ()
