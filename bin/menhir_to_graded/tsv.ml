(* Tab-separated tables with comments. *)

let fail path line message = failwith (Printf.sprintf "%s:%d: %s" path line message)

let rows path =
  let channel = open_in_bin path in
  let rec read line rows =
    match input_line channel with
    | exception End_of_file -> List.rev rows
    | text when String.trim text = "" || text.[0] = '#' -> read (line + 1) rows
    | text -> read (line + 1) ((line, String.split_on_char '\t' text) :: rows)
  in
  Fun.protect ~finally:(fun () -> close_in channel) (fun () -> read 1 [])
