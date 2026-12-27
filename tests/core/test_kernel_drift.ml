(** The initial theory that Graded transcribes by hand is the initial theory of the kernel.

    The declarations of [Kernel.Signature.initial] are rendered by {!Kernel_export} as the text
    of a theory that states, for each of them, that the corresponding declaration of
    [Logic.Graded.Declarations.Initial.Theory.initial_declarations] is that constructor
    application. The Graded prover checks the theory against the sources of the library, with
    only the closure of [Logic.Graded.Declarations.Initial.*] loaded. Running the executable with
    [--dump] prints the text. *)
open Graded
open Check

let drift_name = "KernelDrift"

(* The text of the theory, after a change of the entries. *)
let text_of ?(name = drift_name) entries = Kernel_export.theory_text ~name entries

(* The label of the declaration whose lemma contains the given line of the text, for a diagnostic
   that names a position: the lemma of the entry at index [i] is named [drift_i_...]. *)
let label_at_line entries text line =
  match Drift_check.lemma_at text line with
  | None -> "the header"
  | Some lemma ->
      let index = match String.split_on_char '_' lemma with
        | "drift" :: index :: _ -> int_of_string_opt index | _ -> None in
      (match Option.bind index (List.nth_opt entries) with
       | Some entry -> entry.Kernel_export.label
       | None -> lemma)

(* The declaration a failure of [text] names, or [unknown] if it names no line of it. *)
let failed_at entries text ~unknown message =
  match Drift_check.line_of_failure message with
  | Some line -> label_at_line entries text line
  | None -> unknown

let () =
  let entries = Kernel_export.entries () in
  if Array.length Sys.argv > 1 && Sys.argv.(1) = "--dump" then (helper (); print_string (text_of entries)) else begin
    run "the declarations the text leaves implicitly constructive are" (fun () ->
        List.iter (fun (entry : Kernel_export.entry) ->
            match entry.claim with
            | Constructive ->
                check (entry.label ^ ": constructive support") (World.leq entry.grade World.intuitionistic)
            | Stated -> ()) entries);

    run "the rendering is deterministic" (fun () ->
        check "two renderings agree" (String.equal (text_of entries) (text_of (Kernel_export.entries ()))));

    run "the initial theory of Graded is the kernel's" (fun () ->
        let verdict = Drift_check.verdict drift_name (text_of entries) in
        check (match verdict with
            | None -> "the transcription agrees with the kernel"
            | Some message ->
                let where = failed_at entries (text_of entries) ~unknown:"unknown declaration" message in
                Printf.sprintf "the transcription differs from the kernel at: %s\n%s" where message)
          (Option.is_none verdict));

    (* Negative controls: the check must fail, at the changed declaration, when the text differs. *)
    let detected name label change =
      run name (fun () ->
          let changed = List.map (fun (entry : Kernel_export.entry) ->
              if String.equal entry.label label then { entry with source = change entry.source } else entry) entries in
          let root = drift_name ^ String.concat "" (String.split_on_char ' ' (String.capitalize_ascii label)) in
          let text = text_of ~name:root changed in
          check (name ^ ": the text changed") (not (String.equal text (text_of ~name:root entries)));
          match Drift_check.verdict root text with
          | None -> check (name ^ ": the prover accepted a changed declaration") false
          | Some message ->
              let where = failed_at entries text ~unknown:"unknown" message in
              check_eq (name ^ ": the failure names the declaration\n" ^ message) ~show:Fun.id label where) in
    detected "a changed world is detected" "axiom kreisel_putnam"
      (Drift_check.replace_once ~sub:"(Below KreiselPutnam NoChoice)" ~by:"(Below Intuitionistic NoChoice)");
    detected "a changed symbol is detected" "axiom prelinearity"
      (Drift_check.replace_once ~sub:"(declared 6 " ~by:"(declared 2 ")
  end;
  finish ()
