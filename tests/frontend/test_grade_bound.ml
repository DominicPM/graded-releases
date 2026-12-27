(** A grade bound stronger than the grade its proof was recorded at is
    reported where it is written, with the recorded grade as its fix, and an
    explicit bound of the default grade [I] is reported as redundant. *)
open Graded
open Check
module I = Theory_image

let foundation = Foundation.create (Bootstrap.create ())

(* The grade warnings that checking [body] as a theory over the foundation
   reports, in source order. *)
let graded body =
  let checked = check_document foundation ("theory Graded where\n" ^ body ^ "\n") |> success in
  List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
  |> List.filter (fun (report : Diagnostic.t) ->
      report.code = Diagnostic.Statement_excess_grade || report.code = Diagnostic.Statement_redundant_grade)

let one name = function
  | [report] -> report
  | reports -> failwith (Printf.sprintf "%s: one report expected, got %d" name (List.length reports))

(* The text of the source after the report's single suggestion is applied. *)
let fixed (report : Diagnostic.t) =
  match report.suggestions with
  | [{edits = [{range; replacement}]; _}] ->
      let text = Source.text range.source in
      String.sub text 0 range.start ^ replacement ^ String.sub text range.stop (String.length text - range.stop)
  | _ -> failwith "one suggestion of one edit expected"

let () =
  run "a classical bound is reported where the proof does not need it" (fun () ->
      let report = one "constructive" (graded {|lemma (at grade C) easy: shows ⊤ by truth
lemma (at grade C) excluded: fixes p : prop shows p ∨ ¬p by blast
lemma plain: shows ⊤ by truth|}) in
      check "the code is the excess grade" (report.code = Diagnostic.Statement_excess_grade);
      check "it is a warning" (report.severity = Diagnostic.Warning);
      check "it lies on the constructive lemma's bound"
        (Source.slice report.primary = "(at grade C)" && contains (fixed report) "lemma easy: shows ⊤ by truth");
      check "it names the recorded grade" (contains report.message "proved at grade I");
      check "it names the declared grade" (contains report.message "bound C");
      let json = Graded_editor.Lsp_json.diagnostic ~related:false report in
      check "an editor receives a warning" (Graded_wire.Json.field "severity" Graded_wire.Json.as_integer json = 2);
      check "under its stable code"
        (Graded_wire.Json.field "code" Graded_wire.Json.as_string json = "statement.excess_grade"));

  run "a classical search does not keep a classical bound a proof does not need" (fun () ->
      let report = one "searched" (graded {|lemma (at grade C) restricted:
  fixes f : α → β
    and L R : α → prop
  assumes injected: ∀u v. L u ⇒ L v ⇒ f u = f v ⇒ u = v
      and inside: ∀u. R u ⇒ L u
  shows ∀u v. R u ⇒ R v ⇒ f u = f v ⇒ u = v
  using injected inside
  by blast
lemma (at grade C) peirce: fixes p q : prop shows ((p ⇒ q) ⇒ p) ⇒ p by blast|}) in
      check "the code is the excess grade" (report.code = Diagnostic.Statement_excess_grade);
      check "it lies on the lemma whose proof needs no classical rule"
        (contains (fixed report) "lemma restricted:" && contains (fixed report) "lemma (at grade C) peirce:"));

  run "cases on an undecided proposition are classical only where the goal is not stable" (fun () ->
      let report = one "stable" (graded {|lemma (at grade C) refuted:
  fixes p q : prop
  assumes refuting: q ⇒ ¬q
  shows ¬q
proof (cases p)
  case True
  show ?thesis
    using refuting by iprover
next
  case False
  show ?thesis
    using refuting by iprover
qed
lemma (at grade C) held:
  fixes p q : prop
  assumes holds: q
  shows q
proof (cases p)
  case True
  show ?thesis
    by (rule holds)
next
  case False
  show ?thesis
    by (rule holds)
qed|}) in
      check "the code is the excess grade" (report.code = Diagnostic.Statement_excess_grade);
      check "it lies on the stable goal, while an atom keeps its excluded middle"
        (contains (fixed report) "lemma refuted:" && contains (fixed report) "lemma (at grade C) held:"));

  run "a bound above a classical proof's grade is lowered to it" (fun () ->
      let report = one "lowered" (graded "lemma (at grade C+Cc) excluded: fixes p : prop shows p ∨ ¬p by blast") in
      check "the code is the excess grade" (report.code = Diagnostic.Statement_excess_grade);
      check "it says what to state" (contains report.message "state it at grade C");
      check "the fix lowers the bound" (contains (fixed report) "lemma (at grade C) excluded:"));

  run "an explicit default grade is redundant" (fun () ->
      let report = one "redundant" (graded "lemma (at grade I) easy:\n  shows ⊤\nby truth") in
      check "the code is the redundant grade" (report.code = Diagnostic.Statement_redundant_grade);
      check "it is a warning" (report.severity = Diagnostic.Warning);
      check "it lies on the bound" (Source.slice report.primary = "(at grade I)");
      check "the fix removes the bound and its space" (contains (fixed report) "lemma easy:\n"));

  run "an obtains statement is held to its bound" (fun () ->
      let constructive = "lemma (at grade C) witness:\n  obtains p : prop where p\nby (rule that[of ⊤]; truth)" in
      check "a constructive witness is reported"
        ((one "witness" (graded constructive)).code = Diagnostic.Statement_excess_grade);
      check "a classical case split is not"
        (graded "lemma (at grade C) decided:\n  fixes p : prop\n  obtains (yes) where p | (no) where ¬p\nusing yes no by blast" = []));

  run "a statement in a locale context is held to its bound" (fun () ->
      let reports = graded {|locale Holding = fixes p : prop assumes holds: p where
  lemma (at grade C) held: shows p by (exact holds)
  lemma (at grade C) decided: fixes q : prop shows q ∨ ¬q by blast
end
context Holding where
  lemma (at grade C) again: shows p by (rule held)
end|} in
      check_eq "the constructive lemmas alone are reported" ~show:(String.concat ", ")
        ["(at grade C)"; "(at grade C)"] (List.map (fun (report : Diagnostic.t) -> Source.slice report.primary) reports);
      check "both are excess grades"
        (List.for_all (fun (report : Diagnostic.t) -> report.code = Diagnostic.Statement_excess_grade) reports));

  run "an interpretation's obligation is held to its bound" (fun () ->
      let report = one "interpretation" (graded {|locale Holding = fixes p : prop assumes holds: p
interpretation (at grade C) Truly: Holding (⊤) by truth|}) in
      check "the code is the excess grade" (report.code = Diagnostic.Statement_excess_grade);
      check "it lies on the bound" (Source.slice report.primary = "(at grade C)"));

  run "an interpretation's arguments are held to its bound with its proof" (fun () ->
      (* The obligation of [Holding] never mentions its argument, so the
         proof is constructive however classical the argument is. *)
      let body sublocale = {|lemma (at grade C) excluded: shows p ∨ ¬p by blast
specification classical : prop where classical = (∀q : prop. q ∨ ¬q) grade C
  by (unique; (witness (⊤) | intro); simp add: excluded)
locale Holding = fixes p : prop
locale Outer = fixes q : prop where
  |} ^ sublocale ^ "\nend" in
      check "a bound the argument needs is not reported"
        (graded (body "sublocale (at grade C) Decided: Holding (classical) by truth") = []);
      rejected "the argument needs the bound" ~code:"declaration.failed"
        ~message:"interpretation argument exceeds the grade allowance"
        (check_document foundation ("theory Graded where\n" ^ body "sublocale Decided: Holding (classical) by truth"));
      let report = one "excessive" (graded (body "sublocale (at grade C+Cc) Decided: Holding (classical) by truth")) in
      check "a bound beyond the argument is reported" (report.code = Diagnostic.Statement_excess_grade);
      check "it says what to state" (contains report.message "state it at grade C");
      check "the fix lowers the bound to the argument's grade"
        (contains (fixed report) "sublocale (at grade C) Decided:"));

  run "a sublocale is held to the open locale's assumptions with its proof" (fun () ->
      (* [settled q] is read through a classical instance, so the outer
         locale's assumption is of grade C; the sublocale's proof never
         uses it, but starts from it all the same. *)
      let body sublocale = {|class settled α where decided : α → prop satisfying total: decided x ∨ ¬decided x
instance (at grade C) settled prop where
  def decided : prop → prop where decided p = p
by (simp add: decided.def; blast)
locale Holding = fixes p : prop
locale Outer = fixes q : prop assumes known: decided q where
  |} ^ sublocale ^ "\nend" in
      check "a bound the locale's assumptions need is not reported"
        (graded (body "sublocale (at grade C) Inner: Holding (q) by truth") = []);
      rejected "the assumptions need the bound" ~code:"proof.structured"
        ~message:"proof: the theorem exceeds the enclosing grade allowance"
        (check_document foundation ("theory Graded where\n" ^ body "sublocale Inner: Holding (q) by truth"));
      let report = one "excessive" (graded (body "sublocale (at grade C+Cc) Inner: Holding (q) by truth")) in
      check "a bound beyond the assumptions is reported" (report.code = Diagnostic.Statement_excess_grade);
      check "the fix lowers the bound to the assumptions' grade"
        (contains (fixed report) "sublocale (at grade C) Inner:"));

  run "a specification's bound is held to its proof" (fun () ->
      let report = one "specification" (graded
          "specification chosen : prop where chosen = ⊤ grade C\n  by (unique; (witness (⊤) | intro); simp)") in
      check "the code is the excess grade" (report.code = Diagnostic.Statement_excess_grade);
      check "it lies on the bound" (Source.slice report.primary = "grade C");
      check "the fix removes the bound and the blank before it" (contains (fixed report) "chosen = ⊤\n  by"));

  run "a proof admitted from an image is reported as one checked from source" (fun () ->
      let root = temporary_directory "graded-grade-bound-" in
      let lower = Theory_name.of_string "Lower" and upper = Theory_name.of_string "Upper" in
      let path name = Filename.concat root (Theory_name.to_string name ^ ".grd") in
      let write name text = Out_channel.with_open_bin (path name) (fun channel -> output_string channel text) in
      write lower "theory Lower where\nlemma (at grade C) easy: shows ⊤ by truth\n";
      write upper "theory Upper where\nimport Lower\nlemma later: shows ⊤ by (rule Lower.easy)\n";
      let read name = match In_channel.with_open_bin (path name) In_channel.input_all with
        | text -> Ok (Source.make ~uri:("file://" ^ path name) ~version:1 text)
        | exception Sys_error reason -> Error reason in
      let directory = Filename.concat root "images" in
      let load ?whole ?results () =
        let store = I.create ~secret:(String.make 32 's') ~directory () in
        Fun.protect ~finally:(fun () -> I.close store) (fun () ->
            let loaded, _ = Theory_loader.load ~jobs:1 (Theory_loader.create ~verifier:(I.verifier ?whole ?results store) foundation)
                ~read upper |> success in
            I.drain store;
            let checked = Option.get (Theory_loader.checked (List.assoc lower (Theory_loader.entries loaded))) in
            checked.source_checked,
            List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
            |> List.filter (fun (report : Diagnostic.t) -> report.code = Diagnostic.Statement_excess_grade)
            |> List.map (fun (report : Diagnostic.t) -> report.message)) in
      let from_source, reported = load () in
      check "the first load checks from source" from_source;
      check "and reports the bound" (List.length reported = 1);
      let from_source, imaged = load ~whole:(fun _ -> false) () in
      check "the second load admits the proof from its image" (not from_source);
      check_eq "and reports the same" ~show:(String.concat "; ") reported imaged;
      let _, installed = load ~results:true () in
      check_eq "a theory installed whole keeps the report" ~show:(String.concat "; ") reported installed);
  finish ()
