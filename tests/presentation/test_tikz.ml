(** Reading TeX's log: a failed picture is reported at a line of the picture,
    not of the document TeX was given. *)
open Graded_presentation
open Check

let show (failure : Tikz.failure) =
  failure.message ^ " at " ^ Option.fold ~none:"no line" ~some:string_of_int failure.line

let error line = Tikz.tex_error (Printf.sprintf "! Bad.\nl.%d" line)

(* The document's first line of picture, found as a reader of the log would:
   the first that the report places. The test states how lines relate to it
   and leaves the length of the preamble to the implementation. *)
let first_picture_line =
  let rec search line =
    if line > 10_000 then failwith "no line of the document lies in the picture"
    else if Option.is_some (error line).line then line
    else search (line + 1) in
  search 1

let failure message line : Tikz.failure = {message; line}

let () =
  run "a stopping place is counted from the picture" (fun () ->
      check_eq "the picture's first line is line one" ~show (failure "! Bad." (Some 1)) (error first_picture_line);
      check_eq "later lines follow it" ~show (failure "! Bad." (Some 4)) (error (first_picture_line + 3)));
  run "the preamble is no line of the picture" (fun () ->
      check "the document has a preamble" (first_picture_line > 1);
      check_eq "the last line before the picture" ~show (failure "! Bad. (in the preamble)" None)
        (error (first_picture_line - 1));
      check_eq "the document's first line" ~show (failure "! Bad. (in the preamble)" None) (error 1));
  run "the message carries the text TeX stopped at" (fun () ->
      check_eq "the text follows the error" ~show
        (failure {|! Undefined control sequence. (\draw \nonsense)|} (Some 2))
        (Tikz.tex_error (Printf.sprintf "! Undefined control sequence.\nl.%d   \\draw \\nonsense\n"
                           (first_picture_line + 1)));
      check_eq "a place that is no number is quoted" ~show (failure "! Bad. (l.x y)" None)
        (Tikz.tex_error "! Bad.\nl.x y"));
  run "the first error is the one reported" (fun () ->
      check_eq "a later error is ignored" ~show (failure "! First." (Some 1))
        (Tikz.tex_error (Printf.sprintf "! First.\nl.%d\n! Second.\nl.%d" first_picture_line (first_picture_line + 5)));
      check_eq "a place before the error is not its place" ~show (failure "! Bad." (Some 2))
        (Tikz.tex_error (Printf.sprintf "l.%d earlier\n! Bad.\nl.%d" first_picture_line (first_picture_line + 1))));
  run "a log without a place or an error still explains the failure" (fun () ->
      check_eq "an error TeX placed nowhere" ~show (failure "! Emergency stop." None)
        (Tikz.tex_error "preamble chatter\n! Emergency stop.\nend of log\n");
      check_eq "a log with no error" ~show (failure "TeX failed without reporting an error" None)
        (Tikz.tex_error "This is pdfTeX\nOutput written\n");
      check_eq "an empty log" ~show (failure "TeX failed without reporting an error" None) (Tikz.tex_error ""));
  run "unused drawings and dead working directories are forgotten" (fun () ->
      let cache = temporary_directory "graded-tikz-retention-" in
      Unix.chmod cache 0o700;
      let at name = Filename.concat cache name in
      let write name = Out_channel.with_open_bin (at name) (fun channel -> output_string channel "<svg/>") in
      let long_ago = Unix.gettimeofday () -. (60. *. 24. *. 60. *. 60.) in
      write "unused.svg"; Unix.utimes (at "unused.svg") long_ago long_ago;
      write "recent.svg";
      write "notes.txt"; Unix.utimes (at "notes.txt") long_ago long_ago;
      Unix.mkdir (at "graded-tikz-dead") 0o700;
      write "graded-tikz-dead/picture.tex";
      Unix.utimes (at "graded-tikz-dead") long_ago long_ago;
      Tikz.forget_unused ~cache;
      check "an old drawing goes" (not (Sys.file_exists (at "unused.svg")));
      check "a recent drawing stays" (Sys.file_exists (at "recent.svg"));
      check "another file is not touched" (Sys.file_exists (at "notes.txt"));
      check "a dead working directory goes" (not (Sys.file_exists (at "graded-tikz-dead"))));
  run "a theory needs TeX only where its documentation fences a picture" (fun () ->
      let pictured text = Tikz.pictured (Graded.Source.make ~uri:"file:///Pictures.grd" ~version:0 text) in
      let fence = "/// ```tikz A point\n/// \\begin{tikzpicture}\\fill (0,0) circle (1pt);\\end{tikzpicture}\n/// ```\n" in
      check "a fenced picture in documentation" (pictured ("theory Pictures where\n/// A point.\n///\n" ^ fence ^ "def p : prop where\n  p = ⊤\n"));
      check "a picture in the theory's own documentation" (pictured (fence ^ "theory Pictures where\n"));
      check "the word in prose is no picture" (not (pictured "/// Drawn with tikz, once.\ntheory Pictures where\n"));
      check "a fence in an ordinary comment is no picture"
        (not (pictured ("theory Pictures where\n" ^ String.concat "" (List.map (fun line -> "// " ^ line ^ "\n")
                                                                         ["```tikz A point"; "\\begin{tikzpicture}\\end{tikzpicture}"; "```"]))));
      check "a fence in a string is no picture"
        (not (pictured "theory Pictures where\ndef s : string where\n  s = \"```tikz\"\n"));
      check "another diagram language is no picture"
        (not (pictured "/// ```mermaid A graph, not tikz\n/// graph LR\n/// ```\ntheory Pictures where\n")));
  run "TeX draws its picture but cannot read a file outside its installation" (fun () ->
      match Tikz.ready () with
      | Error reason -> check ("the TeX toolchain and its sandbox are ready: " ^ reason) false
      | Ok _ ->
          let cache = temporary_directory "graded-tikz-confined-" in
          Unix.chmod cache 0o700;
          let outside = temporary_directory "graded-tikz-outside-" in
          let secret = Filename.concat outside "secret.tex" in
          Out_channel.with_open_bin secret (fun channel -> output_string channel "private words\n");
          (match Tikz.draw ~timeout:patience ~cache "\\begin{tikzpicture}\\draw (0,0) -- (1,1);\\end{tikzpicture}" with
           | Ok svg -> check "an ordinary picture is drawn" (contains svg "<svg")
           | Error {message; _} -> check ("an ordinary picture is drawn: " ^ message) false);
          (* Unconfined, [\input] of an absolute path reads the file into the drawing. *)
          match Tikz.draw ~timeout:patience ~cache
                  ("\\begin{tikzpicture}\\node {\\input{" ^ secret ^ "}};\\end{tikzpicture}") with
          | Ok svg -> check ("a file outside is not read, but it was drawn:\n" ^ svg) false
          | Error {message; _} ->
              (* TeX wraps the error at its line width, so its "not found"
                 may lie beyond the first line; the file is named. *)
              check ("reading a file outside is refused as missing: " ^ message)
                (contains message "! LaTeX Error: File `" && contains message "secret.tex"));
  run "a missing tool is named before anything is drawn" (fun () ->
      let tools = temporary_directory "graded-tikz-tools-" in
      let previous = Sys.getenv_opt "PATH" in
      Fun.protect ~finally:(fun () -> Unix.putenv "PATH" (Option.value ~default:"" previous)) (fun () ->
          Unix.putenv "PATH" tools;
          let show = function Ok cache -> "Ok " ^ cache | Error reason -> reason in
          let install program = Out_channel.with_open_bin (Filename.concat tools program) (fun channel -> output_string channel "#!/bin/sh\n") in
          check_eq "no tool" ~show (Error "none of pdflatex, kpsewhich and pdftocairo is on the PATH") (Tikz.ready ());
          install "pdftocairo";
          check_eq "no TeX" ~show (Error "pdflatex and kpsewhich are not on the PATH") (Tikz.ready ());
          install "kpsewhich";
          check_eq "no compiler" ~show (Error "pdflatex is not on the PATH") (Tikz.ready ());
          (* A site or book without a toolchain fails each picture with the
             reason, and never runs a program. *)
          let drawn = Tikz.drawer ~jobs:2 () "\\begin{tikzpicture}\\end{tikzpicture}" in
          check "an unready drawer fails each picture with the reason"
            (drawn = Error {message = "pdflatex is not on the PATH"; line = None})));
  run "a drawer needs a positive number of jobs" (fun () ->
      invalid_with "zero jobs are refused" "Tikz.drawer: jobs must be positive"
        (fun () -> Tikz.drawer ~jobs:0 () "picture"));
  finish ()
