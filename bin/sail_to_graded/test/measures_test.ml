(* The pinned model's termination measures: the digest of
   arm-v9.4-a/src/termination_measures.sail at sail-arm 7d058164. *)
let pinned = "75cf68bc007b13b6efb68a0d5a1638d6"

let () =
  let channel = open_in_bin Sys.argv.(1) in
  let lines = Fun.protect ~finally:(fun () -> close_in channel) (fun () -> In_channel.input_lines channel) in
  (* The copy's own note of where it comes from goes first. *)
  let rec upstream = function line :: rest when String.starts_with ~prefix:"// " line -> upstream rest | lines -> lines in
  let directives = ref 0 in
  let restore line =
    if line = "$iftarget coq graded" then (incr directives; "$iftarget coq") else line in
  let text = String.concat "\n" (List.map restore (upstream lines)) ^ "\n" in
  let digest = Digest.to_hex (Digest.string text) in
  if !directives <> 1 || digest <> pinned then begin
    Printf.printf "arm/termination_measures.sail: %d directives naming the Graded target, digest %s, not the pinned %s\n"
      !directives digest pinned;
    exit 1
  end
