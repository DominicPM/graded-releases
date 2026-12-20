(** The golden outputs of the Sail translator; see the interface. *)

let directory = "../bin/sail_to_graded/test"
let prefix = "Test.Sail"

let names () =
  Sys.readdir directory |> Array.to_list
  |> List.filter (fun file -> Filename.check_suffix file ".expected")
  |> List.map Filename.remove_extension |> List.sort compare

let marker = "=== "

(* The files of an output, each header after its marker with the lines up
   to the next header. *)
let sections text =
  let lines = String.split_on_char '\n' text in
  let lines = if String.ends_with ~suffix:"\n" text then List.rev (List.tl (List.rev lines)) else lines in
  let close acc = function
    | None -> acc
    | Some (header, body) -> (header, String.concat "" (List.rev_map (fun line -> line ^ "\n") body)) :: acc in
  let rec go current acc = function
    | [] -> List.rev (close acc current)
    | line :: rest when String.starts_with ~prefix:marker line ->
        let header = String.sub line (String.length marker) (String.length line - String.length marker) in
        go (Some (header, [])) (close acc current) rest
    | line :: rest ->
        go (Option.map (fun (header, body) -> (header, line :: body)) current) acc rest in
  go None [] lines

let sources name =
  let text = In_channel.with_open_bin (Filename.concat directory (name ^ ".expected")) In_channel.input_all in
  let files = sections text in
  (* A summary's headers describe each file after its path: its number of
     lines, or that only its wiring is shown. *)
  if List.exists (fun (header, _) -> String.ends_with ~suffix:" lines" header || String.ends_with ~suffix:": wiring" header) files
  then None
  else Some (List.filter (fun (path, _) -> Filename.check_suffix path ".grd") files)
