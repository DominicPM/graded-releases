(* Tracing and profiling automation: what a recording must never change, the
   bounds it keeps, and what it must say about loops, budgets and hangs. *)

open Graded
open Check

module Fixture = Fixture.Make (struct let theories = [] end)
open Fixture

let prop s = Parser.parse_prop ~scope:Namespace.empty (Environment.syntax environment) s

(* The theory of the sources these tests trace. *)
let traced = Theory_name.of_string "Trace"

(* Three rules each admissible beside the others, which rewrite
   f a to g a to h a and back to f a without end. *)
let looping =
  Simp.addsimps Simp.empty_ss (List.map (fun s -> Conversion.assumption (prop s))
    ["∀x:α. (f:α → α) x = (g:α → α) x"; "∀x:α. (g:α → α) x = (h:α → α) x"; "∀x:α. (h:α → α) x = (f:α → α) x"])

let loop_term = prop "(f:α → α) a = (c:α)"

let control ?(cancelled = fun () -> false) steps = Search_control.start {Search_control.default with max_steps = steps; cancelled}

(* Simplify the looping term under a fresh control, returning how the run
   ended and the steps it used. *)
let run_loop ?cancelled ?(steps = 3_000) () =
  let control = control ?cancelled steps in
  let outcome = match Simp.simp_conversion (Simp.with_control looping control) loop_term with
    | _ -> "finished"
    | exception Search_control.Resource_limit {message; _} -> "exhausted: " ^ message
    | exception Search_control.Cancelled -> "cancelled" in
  outcome, Search_control.used control

let recorded ?(level = Proof_trace.Events) ?(max_nodes = 2000) action =
  match Proof_trace.record ~level ~max_nodes Proof_trace.Method "test" action with
  | Ok value, report -> value, report
  | Error (exn, _), _ -> raise exn

let lines text = List.length (String.split_on_char '\n' (String.trim text))

let () =
  run "caught trace-chain faults restore every active redex and nesting level" (fun () ->
      let module T = Proof_trace in
      let term = prop "⊤" in
      let _, report = recorded (fun () ->
          let hook phase = if phase = T.For_test.Chained then raise Out_of_memory in
          for _ = 1 to 128 do
            let caught = try
                T.For_test.with_installed hook (fun () -> T.chained ~fallback:Trace_printing.plain term (fun () -> ())); false
              with Out_of_memory -> true in
            check "chain installation faults propagate" caught;
            check "caught installation faults leave no chain or pending-redex entries"
              (T.For_test.chain_usage () = (0, 0))
          done;
          T.chained ~fallback:Trace_printing.plain term (fun () ->
              check "the outer chain has one distinct pending redex" (T.For_test.chain_usage () = (1, 1));
              let caught = try T.chained ~fallback:Trace_printing.plain term (fun () -> if Sys.opaque_identity true then raise Stack_overflow); false
                with Stack_overflow -> true in
              check "nested action faults propagate" caught;
              check "nested same-redex cleanup preserves its enclosing count"
                (T.For_test.chain_usage () = (1, 1)));
          check "normal completion empties chain state" (T.For_test.chain_usage () = (0, 0))) in
      check "failed trace hooks introduce no spurious loop report" (report.cycles = []));

  run "trace ownership is released after publication and rendering faults" (fun () ->
      let module T = Proof_trace in
      let phases = [T.For_test.Recorder; Source; Span; Deferred; Cancellation] in
      let faults = [Out_of_memory; Stack_overflow; Search_control.Cancelled;
                    Failure "trace checkpoint fault"; Sys.Break] in
      let weak = Weak.create (List.length phases * List.length faults) in
      let term = prop "⊤" in
      T.watch_source true;
      let exercise index phase error =
        let source = Source.make ~uri:"memory:///trace-ownership" ~version:index (String.make 65536 't') in
        Weak.set weak index (Some source);
        let location = Trace_location.of_range ~theory:traced (Source.whole source) in
        let hook installed = if installed = phase then raise error in
        let action () =
          if phase = T.For_test.Source then (
            T.source_scope T.Declaration "checkpoint" ~location (fun () -> ());
            None)
          else if phase = T.For_test.Deferred then (
            let _, report = T.record T.Method "deferred" ~location (fun () ->
                T.use_printer (fun _ -> ignore (Sys.opaque_identity source); "retained printer");
                T.event T.Event "deferred" (fun () -> "detail")) in
            ignore ((List.hd report.root.children).detail ());
            None)
          else
            let result, report = T.record T.Method "checkpoint" ~location (fun () ->
                if phase = T.For_test.Span then T.span T.Method "inner" (fun () -> ())
                else if phase = T.For_test.Cancellation then raise Search_control.Cancelled) in
            check "failed trace recorders have a terminal root" (report.root.outcome <> T.Running);
            match result with Error (error, _) -> Some error | Ok () -> None in
        let caught = try T.For_test.with_installed hook action with error -> Some error in
        check "each trace checkpoint preserves its exact error" (match caught with Some actual -> actual == error | None -> false);
        check "no recorder remains installed on the requesting domain" (not (T.on ()));
        check "no recorder remains in the global live view" (T.snapshot () = ["no automation is being traced"]);
        check "no source view remains in the global live view" (T.source_snapshot () = []);
        check "cancellation-rendering state is restored" (not (T.in_cancellation_snapshot ()));
        check "a failed deferred summary restores the preceding printer" (T.print ~fallback:Trace_printing.plain term <> "retained printer") in
      List.iteri (fun p phase -> List.iteri (fun f error ->
          exercise (p * List.length faults + f) phase error) faults) phases;
      T.watch_source false;
      (try raise Exit with Exit -> ()); Gc.full_major (); Gc.full_major ();
      for index = 0 to Weak.length weak - 1 do
        check "trace publication faults retain no source snapshots" (not (Weak.check weak index))
      done);

  run "live trace registries preserve nested and concurrent owners" (fun () ->
      let module T = Proof_trace in
      let ready = Atomic.make 0 and release = Atomic.make false in
      let location =
        Trace_location.of_range ~theory:traced (Source.whole (Source.make ~uri:"memory:///concurrent-trace" ~version:0 "")) in
      T.watch_source true;
      let workers = List.init 14 (fun index -> Domain.spawn (fun () ->
          T.source_scope T.Declaration (string_of_int index) ~location (fun () ->
              let result, _ = T.record T.Method (string_of_int index) (fun () ->
                  let nested, _ = T.record T.Method "nested" (fun () -> ()) in
                  check "nested traces return normally" (nested = Ok ());
                  check "nested removal restores the outer recorder" (T.on ());
                  Atomic.incr ready;
                  while not (Atomic.get release) do Domain.cpu_relax () done) in
              check "each concurrent recorder returns normally" (result = Ok ());
              check "each domain removes its last recorder" (not (T.on ()))))) in
      while Atomic.get ready < 14 do Domain.cpu_relax () done;
      let traced = T.snapshot () and sources = T.source_snapshot () in
      Atomic.set release true;
      List.iter Domain.join workers;
      T.watch_source false;
      check "all independently installed recorders were visible" (List.length traced >= 28);
      check "all independently installed source views were visible" (List.length sources = 28);
      check "removing owners leaves no global recorder entries" (T.snapshot () = ["no automation is being traced"]);
      check "removing owners leaves no global source entries" (T.source_snapshot () = []));

  run "source timing reports only returned scopes after restoring the live view" (fun () ->
      let module T = Proof_trace in
      let location =
        Trace_location.of_range ~theory:traced (Source.whole (Source.make ~uri:"memory:///source-timing" ~version:0 "")) in
      let reports = ref [] in
      let report _ ~label ~location:_ ~seconds:_ =
        reports := (label, List.length (T.source_snapshot ())) :: !reports in
      T.watch_source ~report true;
      Fun.protect ~finally:(fun () -> T.watch_source false) (fun () ->
          T.source_scope T.Declaration "outer" ~location (fun () ->
              T.source_scope T.Method "returned" ~location (fun () -> ());
              try T.source_scope T.Method "raised" ~location (fun () -> raise Exit)
              with Exit -> ()));
      check "the returned method sees its parent and the returned declaration sees an empty view"
        (!reports = ["outer", 0; "returned", 2]));

  run "discarding local reports releases source graphs without copying" (fun () ->
      Proof_trace.clear_local ();
      let weak = Weak.create 1 in
      let populate () =
        let source = Source.make ~uri:"memory:///local-reports" ~version:0 (String.make 65536 'r') in
        Weak.set weak 0 (Some source);
        let location = Trace_location.of_range ~theory:traced (Source.whole source) in
        for index = 1 to 64 do Proof_trace.local ~label:(string_of_int index) ~location (fun () -> ()) done in
      populate ();
      Gc.full_major ();
      check "pending reports really own their source locations" (Weak.check weak 0);
      let before = Gc.allocated_bytes () in
      Proof_trace.clear_local ();
      check "discard does not allocate a reversed report list" (Gc.allocated_bytes () -. before < 256.);
      Gc.full_major (); Gc.full_major ();
      check "cleared local reports retain no source graph" (not (Weak.check weak 0));
      check "clear leaves no stale reports for another request" (Proof_trace.take_local () = []);
      let location =
        Trace_location.of_range ~theory:traced (Source.whole (Source.make ~uri:"memory:///ordered-reports" ~version:0 "")) in
      List.iter (fun label -> Proof_trace.local ~label ~location (fun () -> ())) ["first"; "second"];
      check "taking reports preserves chronological order"
        (List.map (fun (report : Proof_trace.report) -> report.root.label) (Proof_trace.take_local ()) = ["first"; "second"]));

  run "profiling bounds distinct rules independently of event nodes" (fun () ->
      let _, report = recorded ~max_nodes:4 (fun () ->
          for index = 0 to 1000 do
            ignore (Proof_trace.attempt (Named (string_of_int index)) Fact (fun () -> "rule") ~fallback:Trace_printing.plain loop_term)
          done) in
      check "rule records obey the same budget" (List.length report.rules <= 4 && report.dropped > 0));

  run "source activity is visible across domains and restores on exceptions" (fun () ->
      let location = Trace_location.of_range ~theory:(Theory_name.of_string "Proofs.Trace")
          (Source.whole (Source.make ~uri:"file:///Trace.grd" ~version:0 "lemma test")) in
      let ready = Atomic.make false and release = Atomic.make false in
      Proof_trace.watch_source true;
      let worker = Domain.spawn (fun () ->
          Proof_trace.declaration ~name:"Trace.test" ~location (fun () ->
              try Proof_trace.source_scope Proof_trace.Method "simp" ~location (fun () ->
                  Atomic.set ready true;
                  while not (Atomic.get release) do Domain.cpu_relax () done;
                  failwith "test exception")
              with Failure _ ->
                check "method scope was removed after its exception"
                  (not (List.exists (fun line -> contains line "method simp") (Proof_trace.source_snapshot ()))))) in
      Fun.protect ~finally:(fun () -> Atomic.set release true; Domain.join worker; Proof_trace.watch_source false)
        (fun () ->
           while not (Atomic.get ready) do Domain.cpu_relax () done;
           let snapshot = String.concat "\n" (Proof_trace.source_snapshot ()) in
           check "the declaration and method have source locations"
             (contains snapshot "declaration Trace.test at Proofs.Trace:1" && contains snapshot "method simp at Proofs.Trace:1");
           check "source observation does not activate full proof recording" (not (Proof_trace.on ()));
           Atomic.set release true);
      check "completed scopes leave no live entries" (List.is_empty (Proof_trace.source_snapshot ())));
  run "declaration outcomes follow checked results and control exceptions" (fun () ->
      let check_source ?(extensions = []) source =
        let reports = ref [] in
        Proof_trace.configure (Some {request_level = Proof_trace.Spans; max_nodes = 1000;
            select = (fun ~name:_ ~location:_ -> true);
            deliver = (fun report -> reports := report :: !reports)});
        let result = Fun.protect ~finally:(fun () -> Proof_trace.configure None) (fun () ->
            try Ok (check_document ~extensions Fixture.theory source)
            with exn -> Error exn) in
        let report = match !reports with
          | [report] -> report
          | _ -> failwith "one declaration report expected" in
        result, report in
      let declaration proof = "theory ProfileOutcome where\nlemma outcome: shows (p:prop)\nby " ^ proof ^ "\n" in
      let check_failure ?extensions proof code expected =
        let result, report = check_source ?extensions (declaration proof) in
        check "the original diagnostic still reaches the caller"
          (match result with Ok (Error diagnostic) -> diagnostic.Diagnostic.code = code | _ -> false);
        check "the declaration records the checked failure" (expected report.Proof_trace.root.outcome);
        check "the rendered headline never describes that failure as a success"
          (not (contains (Proof_profile.headline report) ": succeeded")) in
      check_failure "(try assumption)" Diagnostic.Proof_incomplete
        (function Proof_trace.Failed _ -> true | _ -> false);
      check_failure "assumption" Diagnostic.Proof_failed
        (function Proof_trace.Failed _ -> true | _ -> false);
      let exhausted = [Ident.of_string "budget", (fun _ _ ->
          Search_control.exceeded "test proof budget exhausted")] in
      check_failure ~extensions:exhausted "budget" Diagnostic.Proof_resource
        (function Proof_trace.Exhausted _ -> true | _ -> false);
      let kernel_exhausted = [Ident.of_string "kernel_budget", (fun _ _ -> raise Work_budget.Exhausted)] in
      let result, report = check_source ~extensions:kernel_exhausted (declaration "kernel_budget") in
      check "an exhausted kernel work budget propagates and ends the declaration exhausted"
        (match result with
         | Error Work_budget.Exhausted -> (match report.root.outcome with Proof_trace.Exhausted _ -> true | _ -> false)
         | _ -> false);
      let success, report = check_source "theory ProfileOutcome where\nlemma outcome: shows ⊤\nby truth\n" in
      check "a completed declaration remains successful"
        (match success with Ok (Ok _) -> report.root.outcome = Proof_trace.Succeeded | _ -> false);
      let cancelled = [Ident.of_string "cancel", (fun _ _ -> raise Search_control.Cancelled)] in
      let result, report = check_source ~extensions:cancelled (declaration "cancel") in
      check "cancellation still propagates and remains distinct"
        (match result with Error Search_control.Cancelled -> report.root.outcome = Proof_trace.Cancelled | _ -> false));
  run "cancellation survives failed snapshot rendering" (fun () ->
      let check_failure name detail run =
        let attempted = ref false in
        let detail () = attempted := true; detail () in
        let result, (report : Proof_trace.report) = run (fun () ->
            Proof_trace.record ~level:Proof_trace.Spans ~max_nodes:20 Proof_trace.Method "test" (fun () ->
                Proof_trace.span Proof_trace.Method "detail" ~detail (fun () -> raise Search_control.Cancelled))) in
        check (name ^ " was attempted") !attempted;
        check (name ^ " retains cancellation")
          (match result with Error (Search_control.Cancelled, _) -> true | _ -> false);
        check (name ^ " closes the recorder")
          (report.root.outcome = Proof_trace.Cancelled && not (Proof_trace.on ())) in
      check_failure "throwing detail" (fun () -> Internal_error.violated "detail failure") (fun action -> action ());
      check_failure "exhausted detail" (fun () -> Work_budget.step (); "detail")
        (fun action -> Work_budget.with_limit ~steps:1 ~poll:ignore action));
  run "fatal snapshot errors still close the recorder" (fun () ->
      List.iter (fun fatal ->
          let attempted = ref false in
          let result, report = Proof_trace.record ~level:Proof_trace.Spans ~max_nodes:20 Proof_trace.Method "test" (fun () ->
              Proof_trace.span Proof_trace.Method "detail" ~detail:(fun () -> attempted := true; raise fatal)
                (fun () -> raise Search_control.Cancelled)) in
          check "the fatal detail was evaluated" !attempted;
          check "the fatal error propagates" (match result with Error (exn, _) -> exn == fatal | _ -> false);
          check "fatal snapshot errors close the recorder" (not (Proof_trace.on ()) && report.root.outcome <> Proof_trace.Running))
        [Out_of_memory; Stack_overflow; Sys.Break]);
  run "tracing changes neither results nor steps" (fun () ->
      let untraced = run_loop () in
      List.iter (fun (described, level) ->
          let traced, _ = recorded ~level (fun () -> run_loop ()) in
          check_eq ("a looping simplification exhausts at the same step when traced with " ^ described) ~show:(fun (o, s) -> Printf.sprintf "%s after %d" o s)
            untraced traced) ["spans", Proof_trace.Spans; "events", Proof_trace.Events];
      let goal = Tactics.mk_goal ~bound:World.intuitionistic (prop "((p ∧ q) ⇒ r) ⇒ (p ⇒ (q ⇒ r)) ∧ (q ∨ ¬q ∨ p)") in
      let auto () =
        let control = control 100_000 in
        let goals = match Reasoner.auto ~control ~ss:Simp.basic_ss [] goal with
          | goals, _ -> List.map (fun (g : Tactics.goal) -> Printer.string_of_term (Printer.options (Environment.syntax environment)) g.w) goals
          | exception Refusal.Refused {reason = message; _} -> ["failed: " ^ message] in
        goals, Search_control.used control in
      let plain = auto () in
      let traced, report = recorded auto in
      check_eq "auto leaves the same goals in the same steps"
        ~show:(fun (goals, steps) -> Printf.sprintf "[%s] in %d" (String.concat "; " goals) steps) plain traced;
      check_eq "the recording counts exactly the steps charged" ~show:string_of_int (snd plain) report.root.steps);

  run "a looping rule set is reported as a cycle" (fun () ->
      let _, report = recorded ~level:Proof_trace.Spans (fun () -> run_loop ()) in
      match List.find_opt (fun (cycle : Proof_trace.cycle) -> cycle.cycle_kind = Proof_trace.Loop) report.cycles with
      | None -> check "a loop was found" false
      | Some cycle ->
          check "the loop goes round all three rules" (List.length cycle.rules = 3);
          check "and is reported once, however it was entered"
            (List.length (List.filter (fun (c : Proof_trace.cycle) -> c.cycle_kind = Proof_trace.Loop) report.cycles) = 1);
          check "and was seen more than once" (cycle.occurrences > 1);
          check "the report says so"
            (contains (Proof_profile.text report) "loop ×"));

  run "a budget-exhaustion report names the hot rule" (fun () ->
      let (outcome, _), report = recorded ~level:Proof_trace.Spans (fun () -> run_loop ()) in
      check "the simplification ran out of budget" (String.starts_with ~prefix:"exhausted" outcome);
      (match Proof_profile.exhausted report with
       | None -> check "the exhausted span is known" false
       | Some span -> check "it is the simplifier's conversion" (span.kind = Proof_trace.Conversion));
      let text = Proof_profile.text report in
      check "the report says where the budget ran out" (contains text "Budget exhausted in conversion simp");
      check "and names a looping rule as hot" (contains text "hot rule:" && contains text "(f:α → α) (x:α) = (g:α → α) (x:α)"));

  run "profile rendering preserves faults and evaluates details once" (fun () ->
      let calls = ref 0 in
      let _, report = recorded ~level:Proof_trace.Spans (fun () ->
          Proof_trace.span Proof_trace.Phase "detail" ~detail:(fun () ->
              incr calls; "detail value") (fun () -> ())) in
      let child = List.hd report.root.children in
      let root = {report.root with children = [{child with detail = (fun () -> incr calls; "detail value")}]} in
      let report = {report with root} in
      ignore (Proof_profile.text ~tree:true report);
      check_eq "text evaluates its detail once" ~show:string_of_int 1 !calls;
      calls := 0;
      ignore (Proof_profile.json report);
      check_eq "JSON evaluates its detail once" ~show:string_of_int 1 !calls;
      let theorem = Conversion.assumption (prop "p") in
      let _, report = recorded (fun () ->
          ignore (Proof_trace.attempt (Proof_trace.Theorem theorem) Proof_trace.Fact
                    (fun () -> "p") ~fallback:Trace_printing.plain (prop "p"))) in
      let raises_fault f = match f () with
        | exception Internal_error.Violated "test fault" -> true
        | _ -> false in
      check "a naming invariant failure propagates"
        (raises_fault (fun () -> Proof_profile.json ~names:(fun _ -> Internal_error.violated "test fault") report));
      let _, report = recorded (fun () ->
          ignore (Proof_trace.attempt (Proof_trace.Named "bad") Proof_trace.Fact
                    (fun () -> Internal_error.violated "test fault") ~fallback:Trace_printing.plain (prop "p"))) in
      check "a statement invariant failure propagates"
        (raises_fault (fun () -> Proof_profile.json report)));
  run "rewrite sizes count applications and stop at their bound" (fun () ->
      let p = Kernel.make_variable ("p", Kernel.prop_type) in
      let small = Syntax.make_implication (p, p) in
      let big = List.fold_left (fun term _ -> Syntax.make_implication (p, term)) p (List.init 7_000 Fun.id) in
      let small_size, report = recorded ~level:Proof_trace.Spans (fun () ->
          let rule = Proof_trace.attempt (Proof_trace.Named "size") Proof_trace.Fact (fun () -> "size") ~fallback:Trace_printing.plain p in
          Proof_trace.rewritten rule ~show:(fun _ -> "term") p small;
          let small_size = Option.fold ~none:0 ~some:(fun (r : Proof_trace.rule) -> r.largest) rule in
          Proof_trace.rewritten rule ~show:(fun _ -> "term") p big;
          small_size) in
      (match report.rules with
       | [rule] -> check_eq "a large result is capped at 20,000 nodes" ~show:string_of_int 20_000 rule.largest
       | _ -> check "one rule is recorded" false);
      check_eq "implication includes its two applications" ~show:string_of_int 5 small_size);

  run "an exhausted hot path evaluates each detail once per display" (fun () ->
      let calls = ref 0 in
      let _, report = recorded ~level:Proof_trace.Spans (fun () ->
          Proof_trace.span Proof_trace.Phase "hot" (fun () -> ())) in
      let child = List.hd report.root.children in
      let child = {child with steps = 1; detail = (fun () -> incr calls; "detail")} in
      let root = {report.root with steps = 1; outcome = Proof_trace.Exhausted "limit"; children = [child]} in
      ignore (Proof_profile.text {report with root});
      check_eq "the hot path and step breakdown each evaluate it once" ~show:string_of_int 2 !calls);

  run "large step counts retain significant spans" (fun () ->
      let _, report = recorded ~level:Proof_trace.Spans (fun () ->
          Proof_trace.span Proof_trace.Phase "large-count" (fun () -> ())) in
      let child = List.hd report.root.children in
      let child = {child with steps = max_int / 2; seconds = 0.} in
      let root = {report.root with steps = max_int; seconds = 0.; children = [child]} in
      let text = Proof_profile.text {report with root} in
      check "a span taking half the work appears in the breakdown"
        (contains text "phase large-count —"));

  run "output stays within its bounds" (fun () ->
      let _, report = recorded ~level:Proof_trace.Events ~max_nodes:50 (fun () -> run_loop ()) in
      check "at most the bound is kept" (report.recorded <= 50);
      check "and what was left out is counted" (report.dropped > 0);
      let text = Proof_profile.text ~tree:true ~max_lines:40 report in
      check "the text keeps to its line bound, marking the cut" (lines text <= 41 && contains text "report truncated");
      let json = Graded_wire.Json.encode (Proof_profile.json report) in
      check "the structured report encodes within the default limits" (String.length json < 1_000_000));

  run "a cancelled run shows the span stack it was in" (fun () ->
      let polls = ref 0 and live = ref [] in
      let cancelled () =
        incr polls;
        if !polls = 500 then live := Proof_trace.snapshot ();
        !polls > 500 in
      let (outcome, _), report = recorded ~level:Proof_trace.Spans (fun () -> run_loop ~cancelled ~steps:100_000 ()) in
      check_eq "the run was cancelled" ~show:Fun.id "cancelled" outcome;
      let shows lines fragment = List.exists (fun line -> contains line fragment) lines in
      check "the live view shows the conversion and the rewrite being tried"
        (shows !live "conversion simp" && shows !live "now trying");
      check "the report keeps the stack at cancellation"
        (shows report.hang "method test" && shows report.hang "conversion simp");
      check "nothing is traced once the recording ends" (Proof_trace.snapshot () = ["no automation is being traced"]));

  run "a cancellation snapshot bounds the work of printing what it shows" (fun () ->
      (* A printer that never finishes, as printing a term too large to
         print would not: nothing observes a cancellation while the
         snapshot renders, so only the snapshot's own bound stops it. *)
      let endless _ = Work_budget.uncharged (fun () -> while true do Work_budget.step () done; "") in
      let polls = ref 0 in
      let cancelled () = incr polls; !polls > 500 in
      let (outcome, _), report = recorded ~level:Proof_trace.Spans (fun () ->
          Proof_trace.use_printer endless;
          run_loop ~cancelled ~steps:100_000 ()) in
      check_eq "the run was cancelled" ~show:Fun.id "cancelled" outcome;
      let shows fragment = List.exists (fun line -> contains line fragment) report.hang in
      check "the report keeps the stack and says the rest was omitted"
        (shows "method test" && shows "text omitted"));

  run "a warning given with no collector installed is written on the standard error" (fun () ->
      let message = "certify: the kernel is computing the search s" in
      let (), lines = captured (fun () -> Proof_trace.warn Proof_trace.Fallback message) in
      check_eq "one line names the concern and the message" ~show:(String.concat " | ")
        ["warning [proof.fallback]: " ^ message] lines;
      let location = Trace_location.of_range ~theory:traced (Source.whole (Source.make ~uri:"memory:///warned" ~version:0 "x")) in
      let (), lines = captured (fun () -> Proof_trace.warn ~at:location Proof_trace.Variable_conclusion message) in
      check "a given location is named"
        (match lines with
         | [line] -> contains line "warning [proof.variable_conclusion] at " && contains line (location.display ())
         | _ -> false);
      let delivered = ref [] in
      let (), lines = captured (fun () ->
          Proof_trace.collect_warnings (fun warning -> delivered := warning.Proof_trace.message :: !delivered)
            (fun () -> Proof_trace.warn Proof_trace.Fallback message)) in
      check "a collector takes the warning in place of the standard error" (lines = [] && !delivered = [message]));

  finish ()
