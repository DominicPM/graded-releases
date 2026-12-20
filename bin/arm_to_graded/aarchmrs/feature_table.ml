type row = { arm : string; graded : string; group : string; source : string; description : string option }

let lower_snake name =
  name <> ""
  && String.for_all (fun c -> (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c = '_') name
  && name.[0] >= 'a' && name.[0] <= 'z'
  && not (String.ends_with ~suffix:"_" name)

let load path =
  let channel = open_in path in
  let fail line message = failwith (Printf.sprintf "%s:%d: %s" path line message) in
  let arms = Hashtbl.create 512 and gradeds = Hashtbl.create 512 in
  let rec read line rows =
    match input_line channel with
    | exception End_of_file -> List.rev rows
    | "" -> read (line + 1) rows
    | text ->
        let row =
          match String.split_on_char '\t' text with
          | [ arm; graded; group; source ] -> { arm; graded; group; source; description = None }
          | [ arm; graded; group; source; description ] ->
              { arm; graded; group; source; description = (if description = "" then None else Some description) }
          | _ -> fail line "expected four or five tab-separated columns"
        in
        if not (lower_snake row.graded) then fail line (Printf.sprintf "%s is not a lower snake case name" row.graded);
        if not (lower_snake row.group) then fail line (Printf.sprintf "%s is not a lower snake case group" row.group);
        if Hashtbl.mem arms row.arm then fail line (Printf.sprintf "the feature %s is listed twice" row.arm);
        if Hashtbl.mem gradeds row.graded then fail line (Printf.sprintf "the name %s is used twice" row.graded);
        Hashtbl.replace arms row.arm ();
        Hashtbl.replace gradeds row.graded ();
        read (line + 1) (row :: rows)
  in
  Fun.protect ~finally:(fun () -> close_in channel) (fun () -> read 1 [])

let groups rows =
  List.fold_left (fun found row -> if List.mem row.group found then found else found @ [ row.group ]) [] rows
