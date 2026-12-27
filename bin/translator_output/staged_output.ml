type change = Replace of { temporary : string; path : string } | Remove of string

(* The changes not yet committed, the latest first. *)
type t = { mutable pending : change list }

let create () = { pending = [] }

let write output path text =
  let temporary, channel =
    Filename.open_temp_file ~mode:[ Open_binary ] ~perms:0o644 ~temp_dir:(Filename.dirname path)
      (Filename.basename path ^ ".") ".tmp"
  in
  (* Closing flushes, so a full disk fails here rather than in a cleanup. *)
  (match
     output_string channel text;
     close_out channel
   with
  | () -> ()
  | exception error ->
      close_out_noerr channel;
      (try Sys.remove temporary with Sys_error _ -> ());
      raise error);
  output.pending <- Replace { temporary; path } :: output.pending

let remove output path = output.pending <- Remove path :: output.pending

let commit output =
  let rec apply = function
    | [] -> ()
    | change :: rest ->
        (match change with
        | Replace { temporary; path } -> Sys.rename temporary path
        | Remove path -> ( try Sys.remove path with Sys_error _ when not (Sys.file_exists path) -> ()));
        output.pending <- List.rev rest;
        apply rest
  in
  apply (List.rev output.pending)

let abandon output =
  List.iter
    (function Replace { temporary; _ } -> ( try Sys.remove temporary with Sys_error _ -> ()) | Remove _ -> ())
    output.pending;
  output.pending <- []
