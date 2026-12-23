(** A precomposed letter is reported with its decomposition into a letter and
    combining marks, and nothing else is. *)
open Graded
open Check

let show = function
  | None -> "None"
  | Some (length, text) -> Printf.sprintf "Some (%d, %S)" length text

let () =
  run "a precomposed letter is its letter and its marks" (fun () ->
      check_eq "a with a macron" ~show (Some (2, "a\xCC\x84")) (Precomposed.decomposed "\xC4\x81" 0);
      check_eq "e with an acute accent, after other text" ~show (Some (2, "e\xCC\x81")) (Precomposed.decomposed "caf\xC3\xA9" 3);
      check_eq "a letter that takes two marks" ~show (Some (3, "a\xCC\x82\xCC\x81")) (Precomposed.decomposed "\xE1\xBA\xA5" 0));
  run "any other character is no precomposed letter" (fun () ->
      check_eq "an ASCII letter" ~show None (Precomposed.decomposed "a" 0);
      check_eq "a Greek letter that is a letter already" ~show None (Precomposed.decomposed "\xCE\xB1" 0);
      check_eq "a symbol" ~show None (Precomposed.decomposed "\xE2\x88\x80" 0);
      check_eq "a combining mark" ~show None (Precomposed.decomposed "\xCC\x84" 0));
  run "invalid UTF-8 is no precomposed letter" (fun () ->
      check_eq "a lone continuation byte" ~show None (Precomposed.decomposed "\x80" 0);
      check_eq "a truncated sequence" ~show None (Precomposed.decomposed "\xC3" 0);
      check_eq "a byte that is no start" ~show None (Precomposed.decomposed "\xFF" 0));
  finish ()
