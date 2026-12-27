[@@@warning "+4"]

(** Source observations as digests and stamps; see the interface. *)
open Graded

type stamp = {
  device : int;
  inode : int;
  kind : Unix.file_kind;
  size : int;
  modified : float;
  changed : float;
  settled : bool;
}

let settle_seconds = 2.

let stamp ~observed (status : Unix.stats) =
  {device = status.st_dev; inode = status.st_ino; kind = status.st_kind; size = status.st_size;
   modified = status.st_mtime; changed = status.st_ctime; settled = status.st_ctime < observed -. settle_seconds}

let matches stamp (status : Unix.stats) =
  stamp.device = status.st_dev && stamp.inode = status.st_ino && stamp.kind = status.st_kind
  && stamp.size = status.st_size && Float.equal stamp.modified status.st_mtime && Float.equal stamp.changed status.st_ctime

let unchanged stamp status = stamp.settled && matches stamp status

let same_status (left : Unix.stats) right = matches (stamp ~observed:0. left) right

type t = { theory : Theory_name.t; digest : string option; stamp : stamp option }

let theory observation = observation.theory
let digest observation = observation.digest

(* The status of the file Workspace.read reads for a theory, if it has one. *)
let status workspace name = match Workspace.path workspace name with
  | Error _ -> None
  | Ok path -> match Unix.stat path with status -> Some status | exception Unix.Unix_error _ -> None

(* The stamp is taken before the text is read: a change made after it gives
   the file another stamp, so that the text is read again when verified. *)
let observe workspace name =
  let observed = Unix.gettimeofday () in
  Option.map (stamp ~observed) (status workspace name)

let read workspace name =
  let stamp = observe workspace name in
  let source = Workspace.read workspace name in
  source, {theory = name; digest = Result.to_option source |> Option.map (fun source -> Workspace.digest (Source.text source));
           stamp}

let changed observation =
  Tool_failure.fail Commit_dependency_changed ("dependency changed since preparation: " ^ Theory_name.to_string observation.theory)

let verify ?read ?(poll = fun () -> ()) workspace observations =
  let read = match read with
    | Some read -> read
    | None -> fun name -> Result.map Source.text (Workspace.read workspace name) in
  List.map (fun observation ->
      poll ();
      let observed = Unix.gettimeofday () in
      let current = status workspace observation.theory in
      match observation.stamp, current with
      | Some stamp, Some status when unchanged stamp status -> observation
      | None, None when Option.is_none observation.digest -> observation
      | _ ->
          let digest = Result.to_option (read observation.theory) |> Option.map Workspace.digest in
          if digest <> observation.digest then changed observation;
          {observation with stamp = Option.map (stamp ~observed) current}) observations
