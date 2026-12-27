[@@@warning "+4"]

(** External figures are read before the previous output is replaced. Their
    bytes, rather than paths reopened later, travel to the publication pass. *)
open Graded

exception Rejected of Diagnostic.t

type collector = {
  files : (string, string) Hashtbl.t;
  origins : (string, string * string) Hashtbl.t;
  (** The asset root each figure script was read beneath, as named, with
      its asset directory resolved: a site publishes the figures of every
      library at their paths in one directory. *)
  mutable total : int;
  lock : Mutex.t;
}

let collector () = {files = Hashtbl.create 16; origins = Hashtbl.create 16; total = 0; lock = Mutex.create ()}

(* What in an SVG a browser would run when the SVG is part of a page: a
   script, foreign HTML, an event handler attribute or a javascript: link,
   found case-blind. A preview is shown inline, outside the figure
   scripts' allowlist, so it may have none of them. *)
let active_content svg =
  let text = String.lowercase_ascii svg and length = String.length svg in
  let letter index = index < length && text.[index] >= 'a' && text.[index] <= 'z' in
  let rec handler index =
    if index + 3 >= length then None
    else match text.[index] with
      | ' ' | '\t' | '\n' | '\r' when text.[index + 1] = 'o' && text.[index + 2] = 'n' && letter (index + 3) ->
          let stop = ref (index + 3) in
          while letter !stop do incr stop done;
          while !stop < length && (text.[!stop] = ' ' || text.[!stop] = '\t' || text.[!stop] = '\n' || text.[!stop] = '\r') do incr stop done;
          if !stop < length && text.[!stop] = '=' then
            Some ("the event handler " ^ String.trim (String.sub text (index + 1) (!stop - index - 1)))
          else handler (index + 1)
      | _ -> handler (index + 1) in
  match List.find_opt (fun (marker, _) -> Text.find text marker <> None)
          ["<script", "a script"; "<foreignobject", "foreign content"; "javascript:", "a javascript: link"] with
  | Some (_, found) -> Some found
  | None -> handler 0

let add ?asset_root collector blocks =
  let files = collector.files in
  let references = List.concat_map Documentation.external_figures blocks in
  let reject (reference : Documentation.external_figure) message =
    raise (Rejected (Diagnostic.error ~code:Diagnostic.Documentation_asset ~phase:Declaration reference.range message)) in
  List.iter (fun (reference : Documentation.external_figure) ->
      let root = match asset_root with Some root -> root
        | None -> reject reference "No asset root holds this documentation's interactive figures." in
      let directory = Filename.concat root "assets/diagrams" in
      (* Also refuse a symlink replacing the whole asset directory. *)
      let resolved_directory =
        try
          let resolved_root = Unix.realpath root and resolved = Unix.realpath directory in
          if not (String.starts_with ~prefix:(resolved_root ^ "/") resolved) then
            reject reference "The figure asset directory escapes the asset root.";
          resolved
        with Unix.Unix_error (error, _, _) -> reject reference (directory ^ ": " ^ Unix.error_message error) in
      let origin = Hashtbl.find_opt collector.origins reference.path in
      match origin with
      | Some (_, resolved) when resolved = resolved_directory -> ()
      | None | Some _ -> begin
        let read path =
          try
            let directory = Unix.realpath directory in
            let resolved = Unix.realpath (Filename.concat root path) in
            if not (String.starts_with ~prefix:(directory ^ "/") resolved) then
              reject reference (path ^ " escapes the figure asset directory.");
            if (Unix.stat resolved).Unix.st_kind <> Unix.S_REG then
              reject reference (path ^ " is not a regular file.");
            let approved = Unix.lstat resolved in
            if approved.st_kind <> Unix.S_REG || Unix.realpath resolved <> resolved then
              reject reference (path ^ " changed while opening.");
            let descriptor = Unix.openfile resolved [Unix.O_RDONLY; Unix.O_NONBLOCK; Unix.O_CLOEXEC] 0 in
            let channel = Unix.in_channel_of_descr descriptor in
            Fun.protect ~finally:(fun () -> close_in_noerr channel) (fun () ->
                let stat = Unix.fstat descriptor in
                if stat.st_kind <> Unix.S_REG || stat.st_dev <> approved.st_dev || stat.st_ino <> approved.st_ino then
                  reject reference (path ^ " changed while opening.");
                if stat.st_size > 16 * 1024 * 1024 || stat.st_size > 64 * 1024 * 1024 - collector.total then
                  reject reference "Figure assets exceed their 16 MiB per-file or 64 MiB total allowance.";
                let text = really_input_string channel stat.st_size in
                (try ignore (input_char channel); reject reference (path ^ " changed while reading.") with End_of_file -> ());
                let current = Unix.lstat resolved in
                if current.st_kind <> Unix.S_REG || current.st_size <> stat.st_size
                   || current.st_mtime <> stat.st_mtime || current.st_ctime <> stat.st_ctime
                   || current.st_dev <> stat.st_dev || current.st_ino <> stat.st_ino
                   || Unix.realpath resolved <> resolved then reject reference (path ^ " changed while reading.");
                collector.total <- collector.total + String.length text;
                text)
          with
          | End_of_file -> reject reference (path ^ " changed while reading.")
          | Sys_error message -> reject reference (path ^ ": " ^ message)
          | Unix.Unix_error (error, _, _) -> reject reference (path ^ ": " ^ Unix.error_message error) in
        let before = collector.total in
        let script = read reference.path in
        let preview = Diagram.preview_path reference.path in
        let svg = read preview in
        if Text.find svg "<svg" = None then reject reference (preview ^ " is not an SVG preview.");
        Option.iter (fun found -> reject reference (preview ^ " has " ^ found
            ^ ", which the page would run where the preview is shown inline; a preview is a still picture."))
          (active_content svg);
        match origin with
        | Some (first, _) ->
            (* Another asset root's figure at the same path: the site has
               one file there, which both may share only if they agree. *)
            List.iter (fun (path, text) ->
                if Hashtbl.find files path <> text then
                  reject reference (Printf.sprintf
                      "%s beneath %s differs from the file at the same path beneath %s; a site publishes the \
                       figures of every library it spans at their paths in one assets/diagrams, so give one \
                       of them a path of its own." path root first)) [reference.path, script; preview, svg];
            collector.total <- before
        | None ->
            Hashtbl.add collector.origins reference.path (root, resolved_directory);
            Hashtbl.add files reference.path script;
            Hashtbl.add files preview svg
      end) references

let gather ?asset_root collector blocks = Mutex.protect collector.lock (fun () -> add ?asset_root collector blocks)

let collected collector =
  Mutex.protect collector.lock (fun () -> Hashtbl.to_seq collector.files |> List.of_seq)
  |> List.sort (fun (a, _) (b, _) -> String.compare a b)

let collect_blocks ?asset_root blocks =
  let collector = collector () in
  gather ?asset_root collector blocks;
  collected collector
