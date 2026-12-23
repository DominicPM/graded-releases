(** A displayed statement is highlighted from its tokens: one that does not
    lex is refused rather than shown unhighlighted. *)
open Graded
open Graded_presentation
open Check

let display text occurrences =
  Source_html.display ~type_entity:(fun _ -> None) ~constructor:(fun _ -> false) (text, occurrences)

let () =
  run "a display that lexes is classified" (fun () ->
      let prepared = display "\"text\" x" [] in
      check_eq "its tokens" ~show:string_of_int 2 (Array.length (Source_html.tokens prepared)));
  run "a display that does not lex is refused, naming it" (fun () ->
      match display "\"unterminated" [] with
      | _ -> check "refused" false
      | exception Publication_error.Failed reason ->
          check reason (Option.is_some (Text.find reason "a displayed statement does not lex")
                        && Option.is_some (Text.find reason "unterminated")));
  finish ()
