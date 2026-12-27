open Graded
module J = Graded_wire.Json

let synopsis = "graded_cli users [--root DIRECTORY] [--artefact-cache DIRECTORY] [--format text|json] [NAME...]"

(* Whether the root holds a theory's source: its qualified name is its path
   below the root. *)
let beneath root theory =
  Sys.file_exists (Filename.concat root (String.concat Filename.dir_sep (String.split_on_char '.' theory) ^ ".grd"))

let seconds value = J.Number (Printf.sprintf "%.3f" value)

let run () =
  let json = ref false in
  let extra = [
    "--format", Arg.String (function
      | "text" -> json := false | "json" -> json := true
      | _ -> raise (Runtime_options.Usage "--format takes text or json")),
    "FORMAT text (default), or json for one JSON document"] in
  let options, arguments = Runtime_options.parse ~common:["--root"; "--artefact-cache"] ~extra ~usage:synopsis () in
  let methods = match arguments with
    | "users" :: methods -> methods
    | _ -> raise (Runtime_options.Usage "users takes method and engine names") in
  let directory = Filename.concat options.artefact_cache "images" in
  let usages = Theory_image.proof_usages ~directory () in
  let usages = if List.mem "--root" options.given
    then List.filter (fun (usage : Theory_image.proof_usage) -> beneath options.root usage.theory) usages
    else usages in
  (match methods with
   | [] ->
       (* Each method recorded, with its theories and their proofs' seconds. *)
       let table = Hashtbl.create 64 in
       List.iter (fun (usage : Theory_image.proof_usage) ->
           List.iter (fun name ->
               let theories, total = Option.value ~default:(0, 0.) (Hashtbl.find_opt table name) in
               Hashtbl.replace table name (theories + 1, total +. usage.proof_seconds)) usage.methods) usages;
       let rows = Hashtbl.fold (fun name (theories, total) rows -> (name, theories, total) :: rows) table []
                  |> List.sort (fun (left, left_count, _) (right, right_count, _) ->
                      match compare right_count left_count with 0 -> String.compare left right | order -> order) in
       if !json then
         Check_output.print_json (J.Object [
             "store", J.String directory; "theories", J.integer (List.length usages);
             "methods", J.Array (List.map (fun (name, theories, total) ->
                 J.Object ["method", J.String name; "theories", J.integer theories; "proofSeconds", seconds total]) rows)])
       else (
         Printf.printf "%d theories in %s\n" (List.length usages) directory;
         List.iter (fun (name, theories, total) -> Printf.printf "%8d %12.3f  %s\n" theories total name) rows)
   | wanted ->
       let users = List.filter_map (fun (usage : Theory_image.proof_usage) ->
           match List.filter (fun name -> List.mem name wanted) usage.methods with
           | [] -> None
           | used -> Some (usage, used)) usages in
       if !json then
         Check_output.print_json (J.Object [
             "store", J.String directory; "methods", J.Array (List.map (fun name -> J.String name) wanted);
             "theories", J.Array (List.map (fun ((usage : Theory_image.proof_usage), used) ->
                 J.Object (["theory", J.String usage.theory; "proofSeconds", seconds usage.proof_seconds]
                           @ Option.fold ~none:[] ~some:(fun value -> ["checkSeconds", seconds value]) usage.check_seconds
                           @ ["methods", J.Array (List.map (fun name -> J.String name) used)])) users)])
       else (
         Printf.printf "%d of %d theories in %s call %s\n" (List.length users) (List.length usages) directory
           (String.concat ", " wanted);
         List.iter (fun ((usage : Theory_image.proof_usage), used) ->
             Printf.printf "%10.3f %10s  %s  %s\n" usage.proof_seconds
               (Option.fold ~none:"-" ~some:(Printf.sprintf "%.3f") usage.check_seconds) usage.theory (String.concat " " used))
           users));
  0
