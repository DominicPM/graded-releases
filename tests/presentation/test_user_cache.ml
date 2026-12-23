(** A cache directory is private to its user, and what is made to hold it is
    private too. *)
open Graded
open Graded_presentation
open Check

let mode path = (Unix.stat path).Unix.st_perm land 0o777

let () =
  let root = Filename.temp_dir "graded-user-cache-" "" in
  Fun.protect ~finally:(fun () -> Graded_host.File_tree.remove root) (fun () ->
      let masked = Unix.umask 0o000 in
      Fun.protect ~finally:(fun () -> ignore (Unix.umask masked)) (fun () ->
          run "a missing directory and its ancestors are made private" (fun () ->
              let outer = Filename.concat root "outer" in
              let directory = Filename.concat (Filename.concat outer "graded") "tikz" in
              check "the directory is accepted" (User_cache.private_directory ~what:"the cache" directory = Ok ());
              check_eq "the directory" ~show:(Printf.sprintf "%o") 0o700 (mode directory);
              check_eq "its parent" ~show:(Printf.sprintf "%o") 0o700 (mode (Filename.dirname directory));
              check_eq "and the ancestor made with it" ~show:(Printf.sprintf "%o") 0o700 (mode outer));
          let refused name permission fragment =
            run name (fun () ->
                let directory = Filename.concat root name in
                Unix.mkdir directory permission;
                match User_cache.private_directory ~what:"the cache" directory with
                | Ok () -> check "refused" false
                | Error reason -> check (name ^ ": " ^ reason) (Option.is_some (Text.find reason fragment))) in
          refused "writable by the group" 0o770 "writable by other users";
          refused "writable by everyone" 0o777 "writable by other users";
          refused "readable by the group" 0o750 "readable by other users";
          refused "readable by everyone" 0o705 "readable by other users";
          run "a private directory that exists is accepted" (fun () ->
              let directory = Filename.concat root "existing" in
              Unix.mkdir directory 0o700;
              check "accepted" (User_cache.private_directory ~what:"the cache" directory = Ok ()));
          run "a symbolic link is not a directory of its own" (fun () ->
              let target = Filename.concat root "target" and link = Filename.concat root "link" in
              Unix.mkdir target 0o700;
              Unix.symlink target link;
              match User_cache.private_directory ~what:"the cache" link with
              | Ok () -> check "refused" false
              | Error reason -> check reason (Option.is_some (Text.find reason "is not a directory")))));
  finish ()
