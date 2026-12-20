(** Failed source proofs retain bounded, explicit diagnostic observations. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Basic"; "Data.List.Basic"] end)

let initial = Theory.import ~name:(Theory_name.of_string "Example") Fixture.theory []

let check body =
  let source = Source.make ~uri:"file:///Example.grd" ~version:0 ("theory Example where\n" ^ body ^ "\n") in
  Theory_document.check initial (parse_theory source |> success)

let () =
  run "large failed source obligations retain bounded diagnostics and their location" (fun () ->
      let numeral = String.concat " " (List.init 30 (fun _ -> "Suc (")) ^ "Zero" ^ String.make 30 ')' in
      let copies = String.concat "; " (List.init 40 (fun _ -> "expanded")) in
      let body = "open Arithmetic.Natural.Basic\nopen Data.List.Basic\n" ^
        "def expanded : nat where expanded = " ^ numeral ^ "\n" ^
        "lemma oversized: shows [" ^ copies ^ "] = [] by (rewrite only: expanded.def; assumption)" in
      match check body with
      | Ok _ -> failwith "an unequal closed numeral cannot be proved by assumption"
      | Error diagnostic ->
          Check.check ("the actual proof failure is retained: " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ Text.truncate ~bytes:300 diagnostic.message) ((Diagnostic.code_name diagnostic.code) = "proof.failed"
            && Text.contains diagnostic.message "no assumption proves the goal");
          Check.check ("the failing source step is retained: " ^ Text.truncate ~bytes:100 (Source.slice diagnostic.primary))
            (Source.slice diagnostic.primary = "assumption");
          let text = Diagnostic.to_string diagnostic in
          Check.check "the full source failure is bounded" (String.length text < 16384);
          Check.check "term abbreviation is identified" (Text.contains text "[display truncated]");
          Check.check "no large exact AST fallback" (not (Text.contains text "@abs(" || Text.contains text "@ty(")));
  run "failure reports bound many obligations without changing their state" (fun () ->
      let term = Parser.parse_prop (Theory.syntax initial) "p" in
      let goal = Tactics.mk_goal ~bound:World.choice term in
      let pending = List.init 100 (fun _ -> goal) in
      let source = Source.make ~uri:"file:///many-goals.grd" ~version:0 "by assumption" in
      let diagnostic = Proof_report.attach initial pending
          (Diagnostic.error ~code:Diagnostic.Proof_incomplete ~phase:Diagnostic.Proof (Source.whole source) "proof: unsolved goals") in
      Check.check "remaining goal count is explicit"
        (Text.contains (Diagnostic.to_string diagnostic) "84 additional goals omitted");
      Check.check "reporting leaves the actual obligations intact" (List.length pending = 100
        && List.for_all (fun (g : Tactics.goal) -> Kernel.alpha_equal g.w term) pending));
  run "an existing inner proof state is retained without rendering outer goals" (fun () ->
      let term = Parser.parse_prop (Theory.syntax initial) "(p ∧ q) = (q ∧ p)" in
      let pending = List.init 100 (fun _ -> Tactics.mk_goal ~bound:World.choice term) in
      let source = Source.make ~uri:"file:///inner.grd" ~version:0 "by assumption" in
      let diagnostic = Diagnostic.error ~code:Diagnostic.Proof_failed ~phase:Diagnostic.Proof (Source.whole source) "failed" in
      let diagnostic = {diagnostic with details = [Diagnostic.Proof_state []]} in
      let result, steps = work (fun () -> Proof_report.attach initial pending diagnostic) in
      let _, baseline = work (fun () -> ()) in
      Check.check "the more precise diagnostic is returned unchanged" (result == diagnostic);
      Check.check "outer diagnostic discovery and rendering do no kernel work" (steps = baseline));
  finish ()
