(** A TeX installation that cannot be asked for its versions is asked once a
    process, not once a drawing. Apart from the other TikZ tests because the
    answer is kept for the whole process. *)
open Graded_presentation
open Check

let () =
  run "a toolchain that fails is asked about once, and each drawing fails with the reason" (fun () ->
      let tools = Filename.temp_dir "graded-tikz-toolchain-" "" in
      let cache = Filename.temp_dir "graded-tikz-toolchain-cache-" "" in
      Unix.chmod cache 0o700;
      let asked = Filename.concat tools "asked" in
      let previous = Sys.getenv_opt "PATH" in
      Fun.protect ~finally:(fun () ->
          Unix.putenv "PATH" (Option.value ~default:"" previous);
          Graded_host.File_tree.remove tools; Graded_host.File_tree.remove cache)
        (fun () ->
           let install program text =
             let path = Filename.concat tools program in
             Out_channel.with_open_bin path (fun channel -> output_string channel text);
             Unix.chmod path 0o755 in
           install "kpsewhich" (Printf.sprintf "#!/bin/sh\necho asked >> %s\nexit 1\n" (Filename.quote asked));
           List.iter (fun program -> install program "#!/bin/sh\nexit 0\n") ["pdflatex"; "pdftocairo"];
           Unix.putenv "PATH" (tools ^ ":/usr/bin:/bin");
           let picture = "\\begin{tikzpicture}\\end{tikzpicture}" in
           let reason attempt = match Tikz.draw ~cache picture with
             | Ok _ -> check (attempt ^ " fails") false; ""
             | Error {message; _} -> message in
           let first = reason "the first drawing" in
           let second = reason "the second drawing" in
           check ("the reason names the tool: " ^ first) (Option.is_some (Graded.Text.find first "kpsewhich"));
           check_eq "the same reason each time" ~show:Fun.id first second;
           let asks = In_channel.with_open_bin asked In_channel.input_all in
           check_eq "kpsewhich ran once" ~show:string_of_int 1 (List.length (String.split_on_char '\n' (String.trim asks)))));
  finish ()
