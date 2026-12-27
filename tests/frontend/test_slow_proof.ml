(** A check that took long says so, with advice chosen from where the time
    went: the limits classify a declaration, the measured calls choose the
    remedy, a slow theory names the sections to split along, and the receipt
    carries the same judgement as compact entries. The advice reads only
    measurements, so these tests give it synthetic ones and run a real check
    only to see that the measurements are taken. *)
open Graded
open Graded_research
open Check
module J = Graded_wire.Json

let foundation = Foundation.create (Bootstrap.create ())

let limits = Slow_proof.default_limits

(* A theory text whose lines the synthetic commands point at. *)
let text = String.concat "\n" (List.init 200 (fun line -> Printf.sprintf "line %d of the theory" (line + 1)))

let source = Source.make ~uri:"file:///Slow.grd" ~version:1 text

(* The range of a whole line, counted from one. *)
let line number =
  let start = Source.offset source {Source.line = number - 1; character = 0} in
  Source.range source start (start + String.length (Source.line source (number - 1)))

let no_calls = {Proof_method.slowest = []; seconds = 0.; count = 0}

let call ?(steps = 100) ?(budget = 1_000_000) ~at ~name seconds =
  {Proof_method.range = line at; name; seconds; steps; budget}

let calls slowest count =
  {Proof_method.slowest; seconds = List.fold_left (fun total (call : Proof_method.timed_call) -> total +. call.seconds) 0. slowest;
   count}

let command ?(calls = no_calls) ?(methods = []) ~at seconds =
  {Slow_proof.kind = Other; range = line at; seconds; calls; methods}

let heading ~at title =
  {Slow_proof.kind = Heading (Theory_syntax.Section, title); range = line at; seconds = 0.; calls = no_calls; methods = []}

let declaration_at report at =
  List.find (fun (declaration : Slow_proof.declaration) -> declaration.line = at) report.Slow_proof.declarations

let () =
  run "the limits default, are read from the environment, and ignore what is not a number" (fun () ->
      let read pairs name = List.assoc_opt name pairs in
      check "the defaults are five seconds, thirty, sixty and five declarations"
        (Slow_proof.limits_of ~lookup:(read []) = {warn = 5.; strong = 30.; theory = 60.; many = 5});
      check "each is overridden by its variable"
        (Slow_proof.limits_of ~lookup:(read ["GRADED_SLOW_PROOF_WARN_SECONDS", "2.5"; "GRADED_SLOW_PROOF_STRONG_SECONDS", "10";
                                             "GRADED_SLOW_THEORY_SECONDS", "90"; "GRADED_SLOW_THEORY_DECLARATIONS", "3"])
         = {warn = 2.5; strong = 10.; theory = 90.; many = 3});
      check "a value that is no positive number is ignored, so that advice never fails a check"
        (Slow_proof.limits_of ~lookup:(read ["GRADED_SLOW_PROOF_WARN_SECONDS", "soon"; "GRADED_SLOW_PROOF_STRONG_SECONDS", "-4";
                                             "GRADED_SLOW_THEORY_SECONDS", "nan"; "GRADED_SLOW_THEORY_DECLARATIONS", "0"])
         = Slow_proof.default_limits);
      check "a strong limit below the warning limit is raised to it"
        ((Slow_proof.limits_of ~lookup:(read ["GRADED_SLOW_PROOF_WARN_SECONDS", "20"])).strong = 30.
         && (Slow_proof.limits_of ~lookup:(read ["GRADED_SLOW_PROOF_WARN_SECONDS", "50"])).strong = 50.));
  run "a declaration is slow from the warning limit and very slow from the strong one" (fun () ->
      let report = Slow_proof.analyse limits [command ~at:1 4.99; command ~at:2 5.; command ~at:3 29.99; command ~at:4 30.] in
      check_eq "only declarations at the warning limit are reported, slowest first" ~show:(fun lines -> String.concat ", " (List.map string_of_int lines))
        [4; 3; 2] (List.map (fun (declaration : Slow_proof.declaration) -> declaration.line) report.declarations);
      check "the severities follow the strong limit"
        (List.map (fun (declaration : Slow_proof.declaration) -> declaration.severity) report.declarations
         = [Slow_proof.Very_slow; Slow; Slow]);
      let report = Slow_proof.analyse limits [command ~at:1 4.; command ~at:2 0.2] in
      check "a theory within the limits has nothing to report" (report.declarations = [] && Option.is_none report.theory);
      check "a heading is never itself a slow declaration"
        ((Slow_proof.analyse limits [{(heading ~at:1 "Slow") with seconds = 90.}]).declarations = []));
  run "one closing call that takes nearly all the time is named, with the remedy" (fun () ->
      let auto = call ~at:7 ~name:"auto" 19. in
      let report = Slow_proof.analyse limits [command ~at:5 ~calls:(calls [auto; call ~at:6 ~name:"simp" 0.5] 3)
                                                ~methods:["auto"; "reasoner"; "simp"; "simplifier"] 20.; command ~at:50 1.] in
      let declaration = declaration_at report 5 in
      check "the advice is the closing call" (Slow_proof.advice_code declaration.advice = "closing_call");
      let message = Slow_proof.declaration_message report declaration in
      let mentions fragment = contains message fragment in
      check "it states the seconds" (mentions "took 20.0 s");
      check "and what its proofs used, methods apart from engines"
        (mentions "Its proofs called `auto`, `simp`, which entered the engines `reasoner`, `simplifier`.");
      check "and the share of the theory" (mentions "95%" && mentions "21.0 s");
      check "it names the method, its time, share and line" (mentions "19.0 s of it (95%) was one `auto` at line 7");
      check "it advises splitting the goal and citing facts, or helper lemmas"
        (mentions "consider" && mentions "obtain" && mentions "`have`" && mentions "cite only the facts" && mentions "helper lemmas");
      check "it says how to find where the search goes" (mentions "graded_experiment with trace: true");
      check "far from the step budget it says nothing about steps" (not (mentions "search steps the theory is allowed"));
      check "a small theory is not told to split" (Option.is_none report.theory));
  run "a call near the step budget says how much of it was used" (fun () ->
      let exhausting = call ~at:7 ~name:"blast" ~steps:600_000 ~budget:1_000_000 12. in
      let report = Slow_proof.analyse limits [command ~at:5 ~calls:(calls [exhausting] 1) 12.5] in
      let message = Slow_proof.declaration_message report (declaration_at report 5) in
      check "the steps and the budget are stated"
        (contains message "used 600000 of the 1000000 search steps" && contains message "(60%)");
      check "raising the limit is not offered as the repair" (contains message "raising the limit does not repair"));
  run "time spread over many calls is advised as helper lemmas, and time outside methods as a large statement" (fun () ->
      let spread = calls [call ~at:9 ~name:"simp" 3.; call ~at:11 ~name:"auto" 2.5; call ~at:12 ~name:"blast" 2.] 9 in
      let report = Slow_proof.analyse limits [command ~at:5 ~calls:spread 10.] in
      let declaration = declaration_at report 5 in
      check "the advice is a spread" (Slow_proof.advice_code declaration.advice = "spread");
      let message = Slow_proof.declaration_message report declaration in
      check "it counts the calls and names the slowest" (contains message "spread over 9 method calls"
                                                        && contains message "`simp` at line 9");
      check "it advises helper lemmas" (contains message "helper lemmas");
      let outside = calls [call ~at:9 ~name:"simp" 0.4] 2 in
      let report = Slow_proof.analyse limits [command ~at:5 ~calls:outside 10.] in
      let declaration = declaration_at report 5 in
      check "the advice is that the time was outside the methods" (Slow_proof.advice_code declaration.advice = "outside_methods");
      check "it says how much ran in methods and what else to look at"
        (let message = Slow_proof.declaration_message report declaration in
         contains message "Only 0.4 s of it ran in proof methods" && contains message "very large statement");
      let unmeasured = Slow_proof.analyse limits [command ~at:5 10.] in
      check "a command whose calls were not measured is not blamed on a method"
        (Slow_proof.advice_code (declaration_at unmeasured 5).advice = "outside_methods"));
  run "many slow declarations advise splitting the theory along its sections, with their lines and seconds" (fun () ->
      let slow at = command ~at 6. in
      let commands = [heading ~at:1 "Background"; slow 3; slow 5; heading ~at:20 "Elaboration"; slow 22; slow 24; slow 26; slow 28;
                      heading ~at:60 "Cleanup"; command ~at:62 0.3] in
      let report = Slow_proof.analyse limits commands in
      check "six slow declarations make a theory worth splitting although its total is under a minute"
        (match report.theory with Some {slow = 6; headed = true; _} -> report.total < limits.theory | Some _ | None -> false);
      let theory = Option.get report.theory in
      check_eq "the sections are listed in order with their line ranges and seconds"
        ~show:(String.concat "; ")
        ["Background 1-19 12.0"; "Elaboration 20-59 24.0"; "Cleanup 60-200 0.3"]
        (List.map (fun (section : Slow_proof.section) ->
             Printf.sprintf "%s %d-%d %.1f" section.title section.first_line section.last_line section.seconds) theory.sections);
      let message = Slow_proof.theory_message limits report theory in
      check "the message names each section with its lines and seconds"
        (contains message "Elaboration (lines 20-59, 24.0 s)" && contains message "Background (lines 1-19, 12.0 s)");
      check "it says to move them into a subject directory with an umbrella theory"
        (contains message "subject directory" && contains message "umbrella");
      check "it gives the reason: how many declarations are slow" (contains message "6 declarations"));
  run "a theory slow as a whole without headings is told to add them before splitting" (fun () ->
      let report = Slow_proof.analyse limits [command ~at:3 40.; command ~at:30 35.] in
      let theory = Option.get report.theory in
      check "the theory is slow although it has only two slow declarations" (theory.slow = 2 && report.total = 75.);
      check "it has no headings to split along" (not theory.headed && theory.sections = []);
      let message = Slow_proof.theory_message limits report theory in
      check "the message says so and says what to do"
        (contains message "75.0 s to check" && contains message "no section headings" && contains message "`section` headings");
      check "each slow declaration also has its own advice" (List.length report.declarations = 2));
  run "the diagnostics are hints at the declaration's first line, with the theory's first" (fun () ->
      let commands = [heading ~at:1 "Whole"; command ~at:5 ~calls:(calls [call ~at:8 ~name:"auto" 40.] 1) 41.;
                      command ~at:30 ~calls:(calls [call ~at:31 ~name:"simp" 6.] 1) 6.5; command ~at:60 25.] in
      let report = Slow_proof.analyse limits commands in
      let hints = Slow_proof.diagnostics source report in
      check_eq "a hint for each slow declaration and one for the theory, in source order"
        ~show:(String.concat ", ") ["performance.slow_theory"; "performance.slow_proof"; "performance.slow_proof"; "performance.slow_proof"]
        (List.map (fun (hint : Diagnostic.t) -> Diagnostic.code_name hint.code) hints);
      check "each is shown among the hints, never as a plain warning"
        (List.for_all (fun (hint : Diagnostic.t) -> Diagnostic.presentation hint.code = Diagnostic.Performance) hints);
      let by_line number = List.find (fun (hint : Diagnostic.t) ->
          hint.code = Diagnostic.Performance_slow_proof && (Source.position source hint.primary.start).line + 1 = number) hints in
      check "the very slow declaration is a warning and the slow ones information"
        ((by_line 5).severity = Diagnostic.Warning && (by_line 30).severity = Diagnostic.Information
         && (by_line 60).severity = Diagnostic.Information);
      check "a hint covers the declaration's first line only" (Source.slice (by_line 5).primary = Source.line source 4);
      check "it relates the slowest call" (match (by_line 5).related with [related] -> related.range.start = (line 8).start | _ -> false);
      check "the declaration with no call has nothing to relate" ((by_line 60).related = []);
      check "the theory's hint is at the first line"
        (match hints with first :: _ -> first.primary.start = 0 && first.severity = Diagnostic.Warning | [] -> false));
  run "a receipt's summary has one entry for each slow declaration and one for the theory" (fun () ->
      let commands = [heading ~at:1 "Whole"; command ~at:5 ~calls:(calls [call ~at:8 ~name:"auto" ~steps:7 ~budget:100 40.] 1)
                                                ~methods:["auto"; "reasoner"] 41.;
                      command ~at:60 25.] in
      let theory = Theory_name.of_string "Slow" in
      let entries = Research_slow.entries ~theory ~uri:"file:///Slow.grd" limits (Slow_proof.analyse limits commands) in
      check_eq "the declarations come slowest first, then the theory" ~show:(String.concat ", ")
        ["declaration"; "declaration"; "theory"] (List.map (J.field "kind" J.as_string) entries);
      let first = List.nth entries 0 and second = List.nth entries 1 and last = List.nth entries 2 in
      check "an entry names its theory, file, line and declaration"
        (J.field "theory" J.as_string first = "Slow" && J.field "uri" J.as_string first = "file:///Slow.grd"
         && J.field "line" J.as_integer first = 5 && J.field "declaration" J.as_string first = "line 5 of the theory");
      check "it gives seconds, share, severity and advice"
        (J.member "seconds" first = J.Number "41.000" && J.field "severity" J.as_string first = "verySlow"
         && J.field "advice" J.as_string first = "closing_call"
         && J.field "severity" J.as_string second = "slow" && J.field "advice" J.as_string second = "outside_methods");
      check "it names the slowest call with its steps against the budget"
        (J.field "method" J.as_string first = "auto" && J.field "methodLine" J.as_integer first = 8
         && J.field "steps" J.as_integer first = 7 && J.field "stepBudget" J.as_integer first = 100);
      check "a declaration with no method call has a null method" (J.member "method" second = J.Null);
      check "each names the methods and engines its proofs used"
        (List.map J.as_string (J.field "methods" J.as_array first) = ["auto"; "reasoner"] && J.field "methods" J.as_array second = []);
      check "the theory's entry advises a split and lists its sections"
        (J.field "advice" J.as_string last = "split_theory" && J.field "slowDeclarations" J.as_integer last = 2
         && (match J.field "sections" J.as_array last with
             | [section] -> J.field "title" J.as_string section = "Whole" && J.field "firstLine" J.as_integer section = 1
                            && J.field "lastLine" J.as_integer section = 200
             | _ -> false));
      check "a batch gathers its files' entries in order"
        (List.length (Research_slow.of_receipts [J.Object ["slow", J.Array entries]; J.Object ["slow", J.Array [first]]; J.Object []]) = 4);
      check "a check within the limits has no entries"
        (Research_slow.entries ~theory ~uri:"file:///Slow.grd" limits (Slow_proof.analyse limits [command ~at:1 1.]) = []));
  run "checking measures every command and the method calls of its proofs" (fun () ->
      let checked = success (check_document foundation
          "/// Measured.\ntheory Measured where\n/// A fact.\nlemma same: shows x = x by (intro; refl)\n/// Another.\nlemma truth: shows ⊤ by truth\n") in
      let timings = List.map (fun (result : Theory_document.result) -> result.timing) checked.results in
      check "each command has a timing" (List.for_all Option.is_some timings && List.length timings = 2);
      let calls_of index = (Option.get (List.nth timings index)).Theory_document.calls in
      check "the proof by a script of two methods made two calls" ((calls_of 0).count = 2);
      check "the slowest are named, longest first" (match (calls_of 0).slowest with
          | [first; second] -> first.seconds >= second.seconds && List.mem first.name ["intro"; "refl"]
          | _ -> false);
      check "the time of the calls is within that of the command"
        (List.for_all (fun timing -> let timing = Option.get timing in timing.Theory_document.calls.seconds <= timing.seconds +. 1e-3) timings);
      let eager = {Slow_proof.warn = 1e-9; strong = 1e-9; theory = 1e-9; many = 1} in
      let report = Slow_proof.of_checked ~limits:eager checked in
      check "judged against tiny limits, both lemmas are slow, with a split advised for the theory"
        (List.length report.declarations = 2 && Option.is_some report.theory);
      check "each slow lemma carries the methods its proofs called"
        ((declaration_at report 4).methods = ["intro"; "refl"] && (declaration_at report 6).methods = ["truth"]);
      check "the lemma proved by two calls names one of them, at its line"
        (match (declaration_at report 4).advice with
         | Closing_call {call; _} | Spread {slowest = call; _} ->
             List.mem call.name ["intro"; "refl"] && (Source.position call.range.source call.range.start).line = 3
         | Outside_methods _ -> true);
      check "against the default limits nothing is slow" (let report = Slow_proof.of_checked ~limits checked in
                                                           report.declarations = [] && Option.is_none report.theory));
  finish ()
