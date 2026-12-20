(** A statement's premise that its proof never used is reported at the
    statement, as information, and never makes the theorem unsound. *)
open Graded
open Graded_editor
open Check

let base = Library_fixture.load (Foundation.create (Bootstrap.create ())) "Arithmetic.Natural.Addition"
let theory_name = Theory_name.of_string
let document name body =
  Source.make ~uri:("file:///" ^ name ^ ".grd") ~version:0 ("theory " ^ name ^ " where\n" ^ body ^ "\n")
  |> parse_theory |> success

(* The messages about unused premises that checking [body] reports. *)
let unused body =
  let checked = Theory_document.check (Theory.import ~name:(theory_name "Unused") base []) (document "Unused" body) |> success in
  List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
  |> List.filter (fun (report : Diagnostic.t) -> report.code = Diagnostic.Statement_unused_premise)

let () =
  run "a premise the proof cites is not reported" (fun () ->
      check "used by chaining" (unused {|
lemma used:
  fixes m n : nat
  assumes m = n
  shows n = m
  using assms by simp
|} = []));
  run "an unused premise is reported where it is stated" (fun () ->
      (match unused {|
lemma spare:
  fixes m : nat
  assumes first: m = 0
  shows m = m
by refl
|} with
       | [report] ->
           check "names the premise" (contains report.message "first");
           check "is information" (report.severity = Diagnostic.Information);
           check "lies on the premise, label included" (Source.slice report.primary = "first: m = 0");
           let json = Lsp_json.diagnostic ~related:false report in
           check "an editor receives a hint" (Graded_wire.Json.field "severity" Graded_wire.Json.as_integer json = 4);
           check "tagged unnecessary, to be faded"
             (Graded_wire.Json.field "tags" (Graded_wire.Json.elements Graded_wire.Json.as_integer) json = [1])
       | reports -> check (Printf.sprintf "one report, got %d" (List.length reports)) false);
      (match unused {|
lemma spare:
  fixes m : nat
  assumes m = 0
  shows m = m
by refl
|} with
       | [report] -> check "cites an unnamed premise by the name the statement gives it" (contains report.message "assms")
       | reports -> check (Printf.sprintf "one report, got %d" (List.length reports)) false));
  run "only the premises the proof never used are reported" (fun () ->
      match unused {|
lemma partly:
  fixes m n k : nat
  assumes kept: m = n
      and dropped: n = k
  shows n = m
  using kept by simp
|} with
      | [report] ->
          check "reports the unused one" (contains report.message "dropped");
          check "not the used one" (not (contains report.message "kept"))
      | reports -> check (Printf.sprintf "one report, got %d" (List.length reports)) false);
  run "an obtains continuation is not a premise" (fun () ->
      check "only the written premise counts" (List.length (unused {|
lemma witness:
  fixes m : nat
  assumes m = 0
  obtains x : nat where x = Zero
proof
  show ?thesis by (rule that[of Zero]; refl)
qed
|}) = 1));
  finish ()
