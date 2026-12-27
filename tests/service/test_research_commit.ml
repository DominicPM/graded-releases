(** Applications to a workspace: the commit lock excludes other processes,
    an idempotency key is bound only once an application has replaced a
    file, and old records are collected by a stated retention. Another
    process is a fork made before any domain is spawned, and every clock the
    collection reads is given to it. Prepared source guards retain unavailable
    imports, so a new prelude or reserved-base source refuses application. *)
open Graded_editor
open Graded_research
open Check
module J = Graded_wire.Json

(* [f] refuses one of its arguments, with the given text. *)
let refuses_argument name expected f =
  match f () with
  | _ -> check (name ^ " (accepted)") false
  | exception Tool_failure.Failed failure ->
      check (name ^ ": " ^ Tool_failure.Code.to_string failure.code ^ ": " ^ failure.error) (failure.code = Argument_invalid && failure.error = expected)

let workspace () =
  let root = temporary_directory "graded-commit-" in
  root, Workspace.create root

(* Whether another process finds the workspace's commit lock held. *)
let held_elsewhere root =
  let path = Filename.concat root ".graded/locks/commit.lock" in
  match Unix.fork () with
  | 0 ->
      let code = try
          let fd = Unix.openfile path [Unix.O_RDWR] 0 in
          (match Unix.lockf fd Unix.F_TEST 0 with () -> 1 | exception Unix.Unix_error _ -> 0)
        with Unix.Unix_error _ -> 2 in
      Unix._exit code
  | child ->
      match Unix.waitpid [] child with
      | _, Unix.WEXITED 0 -> true
      | _, Unix.WEXITED 1 -> false
      | _ -> failwith "the probing process could not open the commit lock"

let () =
  run "disk readers share immutable exact-byte source snapshots" (fun () ->
      let root, workspace = workspace () in
      let path = Filename.concat root "Shared.grd" in
      let write text = Out_channel.with_open_bin path (fun output -> output_string output text) in
      let read () = match Workspace.read workspace (Graded.Theory_name.of_string "Shared") with
        | Ok source -> source | Error error -> failwith error in
      write "theory Shared where\n";
      let first = read () in
      let second = read () in
      check "unchanged exact bytes share the snapshot and line index" (first == second);
      let stamp = Unix.stat path in
      write "theory Shared where ";
      Unix.utimes path stamp.st_atime stamp.st_mtime;
      let changed = read () in
      check "restoring metadata cannot reuse changed bytes" (changed != first));

  run "replacement growth is refused before constructing an oversized source" (fun () ->
      let oversized = String.make (8 * 1024 * 1024 + 1) 'x' in
      check "the source bound has its own refusal"
        (match Research_commit.apply_replacements "a" ["a", oversized] with
         | _ -> false | exception Research_commit.Refused Replacement_too_large -> true));

  run "the replacements between two texts make the second from the first" (fun () ->
      let random = Random.State.make [|7|] in
      let words = [|"a"; "b"; "lemma"; ""; "  by simp"; "a"|] in
      let text count = String.concat "\n" (List.init count (fun _ -> words.(Random.State.int random (Array.length words)))) in
      let mutate text =
        String.split_on_char '\n' text
        |> List.concat_map (fun line -> match Random.State.int random 6 with
            | 0 -> []
            | 1 -> [line; words.(Random.State.int random (Array.length words))]
            | 2 -> [line ^ " "]
            | _ -> [line])
        |> String.concat "\n" in
      for _ = 1 to 300 do
        let before = text (1 + Random.State.int random 30) in
        let after = mutate before in
        let replacements = Research_commit.replacements before after in
        check_eq "applied in order, they make the second text" ~show:Fun.id after
          (Research_commit.apply_replacements before replacements)
      done;
      check_eq "equal texts need none" ~show:string_of_int 0 (List.length (Research_commit.replacements "a\nb" "a\nb"));
      check_eq "a repeated line is replaced where it changed, with context" ~show:(fun r ->
          String.concat "|" (List.map (fun (old, next) -> old ^ "->" ^ next) r))
        [("x\nb", "x\nB")] (Research_commit.replacements "b\nx\nb" "b\nx\nB"));
  run "the changed lines of a text are those a shortest line comparison inserts" (fun () ->
      let random = Random.State.make [|11|] in
      let words = [|"a"; "b"; "lemma"; ""; "  by simp"|] in
      let lines count = Array.init count (fun _ -> words.(Random.State.int random (Array.length words))) in
      let common before after =
        let n = Array.length before and m = Array.length after in
        let table = Array.make_matrix (n + 1) (m + 1) 0 in
        for x = n - 1 downto 0 do
          for y = m - 1 downto 0 do
            table.(x).(y) <- if before.(x) = after.(y) then table.(x + 1).(y + 1) + 1
              else max table.(x + 1).(y) table.(x).(y + 1)
          done
        done;
        table.(0).(0) in
      let rec subsequence kept before = match kept, before with
        | [], _ -> true
        | _, [] -> false
        | line :: kept', other :: before' -> subsequence (if line = other then kept' else kept) before' in
      for _ = 1 to 300 do
        let before = lines (1 + Random.State.int random 20) and after = lines (1 + Random.State.int random 20) in
        let changed = Research_commit.changed_lines (String.concat "\n" (Array.to_list before))
            (String.concat "\n" (Array.to_list after)) in
        let kept = List.filteri (fun index _ -> not changed.(index)) (Array.to_list after) in
        check "the unchanged lines appear in the first text in order" (subsequence kept (Array.to_list before));
        check_eq "and are as many as can be" ~show:string_of_int (common before after) (List.length kept)
      done;
      check "a rewritten line is changed and its neighbours are not"
        (Research_commit.changed_lines "a\nb\nc\n" "a\nB\nc\n" = [|false; true; false; false|]);
      check "a line next to a removed one is unchanged"
        (Research_commit.changed_lines "a\nb\nc" "a\nc" = [|false; false|]);
      let distinct prefix = List.init 1500 (fun index -> prefix ^ string_of_int index) in
      let before = String.concat "\n" ("first" :: distinct "old " @ ["last"])
      and after = String.concat "\n" ("first" :: distinct "new " @ ["last"]) in
      let changed = Research_commit.changed_lines before after in
      check "past the bound on differences, every line between the common first and last is changed"
        (not changed.(0) && not changed.(1501) && Array.for_all Fun.id (Array.sub changed 1 1500));
      check_eq "and the replacements still make the second text" ~show:Fun.id after
        (Research_commit.apply_replacements before (Research_commit.replacements before after)));
  run "a theory reached through a link is indexed under the name the loader reads it by" (fun () ->
      let root, workspace = workspace () in
      let write relative text =
        let path = Filename.concat root relative in
        ignore (Workspace.create_parents workspace path);
        Out_channel.with_open_bin path (fun output -> output_string output text) in
      write "Real/Base.grd" "theory Base where\n";
      write "Users/OfReal.grd" "theory OfReal where import Real.Base\n";
      write "Users/OfFile.grd" "theory OfFile where import Linked.Base\n";
      write "Users/OfDirectory.grd" "theory OfDirectory where import Mirror.Base\n";
      Unix.mkdir (Filename.concat root "Linked") 0o755;
      Unix.symlink "../Real/Base.grd" (Filename.concat root "Linked/Base.grd");
      Unix.symlink "Real" (Filename.concat root "Mirror");
      (* A link back to the root must not make the walk endless. *)
      Unix.symlink ".." (Filename.concat root "Real/Loop");
      let names = List.map Graded.Theory_name.of_string in
      check "the loader reads both link-named theories"
        (List.for_all (fun name -> Result.is_ok (Workspace.read workspace name)) (names ["Linked.Base"; "Mirror.Base"]));
      let index = Research_dependants.index (Research_dependants.create ()) ~roots:[root, fun _ -> true] in
      let show = String.concat "," in
      let strings = List.map Graded.Theory_name.to_string in
      check_eq "an edit to the file rechecks its other names and every importer of any of them" ~show
        ["Linked.Base"; "Mirror.Base"; "Users.OfDirectory"; "Users.OfFile"; "Users.OfReal"]
        (strings (Research_dependants.closure index (names ["Real.Base"])));
      check_eq "and so does an edit naming it through a link" ~show
        ["Mirror.Base"; "Real.Base"; "Users.OfDirectory"; "Users.OfFile"; "Users.OfReal"]
        (strings (Research_dependants.closure index (names ["Linked.Base"])));
      check_eq "its direct importers include those of its other names" ~show
        ["Users.OfDirectory"; "Users.OfFile"; "Users.OfReal"]
        (strings (Research_dependants.importers index (names ["Real.Base"]))));
  run "a settled directory's cached listing still finds entries added to it" (fun () ->
      let root, workspace = workspace () in
      let write relative text =
        let path = Filename.concat root relative in
        ignore (Workspace.create_parents workspace path);
        Out_channel.with_open_bin path (fun output -> output_string output text) in
      write "Deep/Down/First.grd" "theory First where import Base\n";
      let cache = Research_dependants.create () in
      let importers () = List.map Graded.Theory_name.to_string
          (Research_dependants.importers (Research_dependants.index cache ~roots:[root, fun _ -> true]) [Graded.Theory_name.of_string "Base"]) in
      ignore (importers ());
      (* Past the settling time, the listings are kept and reused. *)
      Unix.sleepf 2.2;
      check_eq "a settled scan finds the first importer" ~show:(String.concat ",") ["Deep.Down.First"] (importers ());
      write "Deep/Down/Second.grd" "theory Second where import Base\n";
      check_eq "an entry added to a cached directory is found" ~show:(String.concat ",")
        ["Deep.Down.First"; "Deep.Down.Second"] (importers ());
      Sys.remove (Filename.concat root "Deep/Down/First.grd");
      check_eq "and a removed one is left out" ~show:(String.concat ",") ["Deep.Down.Second"] (importers ()));
  run "cached importer metadata follows changed and removed files" (fun () ->
      let root, _ = workspace () in
      let path = Filename.concat root "Importer.grd" in
      let write text = Out_channel.with_open_bin path (fun output -> output_string output text) in
      write "theory Importer where import Base\n";
      let cache = Research_dependants.create () in
      let named names = List.map Graded.Theory_name.to_string names in
      let imports () =
        Research_dependants.importers (Research_dependants.index cache ~roots:[root, fun _ -> true]) [Graded.Theory_name.of_string "Base"] |> named in
      check_eq "initial reverse import is indexed" ~show:(String.concat ",") ["Importer"] (imports ());
      let stamp = Unix.stat path in
      write "theory Importer where import Else\n";
      Unix.utimes path stamp.st_atime stamp.st_mtime;
      check_eq "a same-size edit with restored modification time is observed" ~show:(String.concat ",") [] (imports ());
      write "theory Importer where import Base\n";
      check_eq "a file still settling is read again" ~show:(String.concat ",") ["Importer"] (imports ());
      Sys.remove path;
      check_eq "removed files leave the reverse index" ~show:(String.concat ",") [] (imports ()));

  run "an application holds the commit lock against other processes" (fun () ->
      let root, workspace = workspace () in
      let inside = Research_commit.with_application workspace ~key:"k" ~token:"t" (fun () -> held_elsewhere root) in
      check "another process finds the lock held during an application" inside;
      check "and free once it ends" (not (held_elsewhere root)));
  run "a key is bound only by an application that replaced a file" (fun () ->
      let _, workspace = workspace () in
      fails_with "a refused attempt" "refused" (fun () ->
          Research_commit.with_application workspace ~key:"k" ~token:"first" (fun () -> failwith "refused"));
      Research_commit.with_application workspace ~key:"k" ~token:"second" (fun () ->
          Research_commit.record workspace ~key:"k" ~token:"second" ~status:"applied" []);
      check "the bound key, with another token, is a key conflict"
        (match Research_commit.with_application workspace ~key:"k" ~token:"first" ignore with
         | () -> false
         | exception Research_commit.Refused Key_conflict -> true);
      Research_commit.with_application workspace ~key:"k" ~token:"second" ignore;
      check "the bound token is recorded" (match Research_commit.recorded workspace ~key:"k" with
          | Some ("second", "applied", []) -> true | _ -> false));
  run "a copied embedded OCaml command is still new code" (fun () ->
      let ml = "ML Kept : { val run : unit -> unit } = { let run () = () }\n" in
      let before = "theory Example where\n" ^ ml in
      let after = before ^ "namespace Other where\n" ^ ml ^ "end\n" in
      let source text = Graded.Source.make ~uri:"file:///Example.grd" ~version:0 text in
      check "an unchanged source is verified" (Research_commit.no_new_ml (source before) (source before) = Research_commit.Verified);
      let refused = match Research_commit.no_new_ml (source before) (source after) with
        | _ -> false
        | exception Research_commit.Refused New_embedded_ml -> true in
      check "a second identical embedded command is refused" refused;
      let moved = "theory Example where\nnamespace Other where\n" ^ ml ^ "end\n" in
      let refused = match Research_commit.no_new_ml (source before) (source moved) with
        | _ -> false
        | exception Research_commit.Refused New_embedded_ml -> true in
      check "moving an embedded command into a different scope is refused" refused;
      let expanded = "theory Example where\nnamespace Other where\nlemma kept: shows ⊤ by truth\n" ^ ml ^ "end\n" in
      check "added ordinary commands are verified" (Research_commit.no_new_ml (source moved) (source expanded) = Research_commit.Verified));
  run "changed source hidden after a syntax failure is unverified" (fun () ->
      let before = "theory Example where\nlemma first: shows ⊤ by truth\n(* unfinished" in
      let source text = Graded.Source.make ~uri:"file:///Example.grd" ~version:0 text in
      check "an unchanged unparsed tail is verified" (Research_commit.no_new_ml (source before) (source before) = Research_commit.Verified);
      let after = before ^ "\nML Hidden : { val x : int } = { let x = 1 }\n" in
      check "an unparsed changed tail cannot conceal embedded code"
        (Research_commit.no_new_ml (source before) (source after) = Research_commit.Unverified);
      check "its refusal is the embedded OCaml one"
        ((Research_edits.commit_failure Unverified_embedded_ml).code = Commit_embedded_ml));
  run "a failed destination directory sync can be retried" (fun () ->
      let root, workspace = workspace () in
      let directory = Filename.concat root "Destination" in
      Unix.mkdir directory 0o700;
      let path = Filename.concat directory "New.grd" in
      let staged = Research_commit.stage workspace ~uri:(Workspace.uri_of_path path) ~existed:false "theory Destination.New where\n" in
      let installed = ref false in
      let failed =
        match Research_commit.install staged ~before:None ~after_install:(fun () ->
            installed := true; Unix.chmod directory 0o300) with
        | () -> false
        | exception Unix.Unix_error _ -> true in
      Unix.chmod directory 0o700;
      check "sync failure is reported after the rename" (failed && !installed && Sys.file_exists path);
      Research_commit.sync_install staged;
      check "retry retains the installed text"
        (In_channel.with_open_bin path In_channel.input_all = "theory Destination.New where\n"));
  run "installing onto a symbolic link replaces its target and keeps the link" (fun () ->
      let root, workspace = workspace () in
      let target = Filename.concat root "Target.grd" and link = Filename.concat root "Link.grd" in
      Out_channel.with_open_bin target (fun channel -> output_string channel "theory Target where\n");
      Unix.symlink "Target.grd" link;
      let staged = Research_commit.stage workspace ~uri:(Workspace.uri_of_path link) ~existed:true "theory Target where\n/// new\n" in
      Research_commit.install staged ~before:(Some "theory Target where\n") ~after_install:ignore;
      check "the target holds the new text and the link is still a link"
        ((Unix.lstat link).st_kind = Unix.S_LNK
         && In_channel.with_open_bin target In_channel.input_all = "theory Target where\n/// new\n"));
  run "a new file is never installed over an entry that appeared at its destination" (fun () ->
      let root, workspace = workspace () in
      let path = Filename.concat root "Fresh.grd" in
      let uri = Workspace.uri_of_path path in
      let staged = Research_commit.stage workspace ~uri ~existed:false "theory Fresh where\n" in
      (* A dangling link holds no theory, so the check before installing
         passes, but it occupies the name as a racing save would. *)
      Unix.symlink "Elsewhere.grd" path;
      let refused = match Research_commit.install staged ~before:None ~after_install:ignore with
        | () -> false
        | exception Research_commit.Refused Destination_changed -> true in
      Research_commit.discard staged;
      check "the entry that appeared is kept and the installation refused"
        (refused && (Unix.lstat path).st_kind = Unix.S_LNK && Unix.readlink path = "Elsewhere.grd"));
  run "an indeterminate intent does not read its destinations" (fun () ->
      let root, workspace = workspace () in
      let path = Filename.concat root "Pending.grd" in
      let uri = Workspace.uri_of_path path in
      Research_commit.record workspace ~key:"pending" ~token:"t" ~status:"in_progress" [uri, Some "intended"];
      Unix.mkfifo path 0o600;
      check "replay does not open a destination that became a FIFO, whose outcome is unknown"
        (match Research_commit.recorded workspace ~key:"pending" with
         | Some ("t", "in_progress", [file]) -> J.member "status" file = J.String "unknown" | _ -> false));
  run "import indexing polls while reading a theory" (fun () ->
      let root, _ = workspace () in
      let path = Filename.concat root "Large.grd" in
      Out_channel.with_open_bin path (fun channel -> output_string channel (String.make 100_000 ' '));
      let calls = ref 0 in
      let poll () = incr calls; if !calls = 4 then raise Graded.Search_control.Cancelled in
      let cancelled = match Research_dependants.index ~poll (Research_dependants.create ()) ~roots:[root, fun _ -> true] with
        | _ -> false
        | exception Graded.Search_control.Cancelled -> true in
      check "cancellation propagates from a bounded read" (cancelled && !calls = 4));
  run "records are collected once older than the retention" (fun () ->
      let root, workspace = workspace () in
      Research_commit.with_application workspace ~key:"kept" ~token:"t" (fun () ->
          Research_commit.record workspace ~key:"kept" ~token:"t" ~status:"applied" []);
      let directory = Filename.concat root ".graded/commits" in
      let file name = let path = Filename.concat directory name in Out_channel.with_open_bin path ignore; path in
      let old = file "old.json" and interrupted = file ".graded-interrupted.tmp" and young = file "young.json" in
      let now = Unix.gettimeofday () in
      let aged path seconds = Unix.utimes path (now -. seconds) (now -. seconds) in
      aged old (Research_commit.retention +. 1.);
      aged interrupted (Research_commit.retention +. 3600.);
      aged young (Research_commit.retention -. 3600.);
      check_eq "two files are past the retention" ~show:string_of_int 2 (Research_commit.collect ~now workspace);
      check "the old record and the interrupted write are removed"
        (not (Sys.file_exists old) && not (Sys.file_exists interrupted));
      check "a younger record is kept" (Sys.file_exists young);
      check "the recent application is kept" (Option.is_some (Research_commit.recorded workspace ~key:"kept"));
      check_eq "the whole retention later, everything is removed" ~show:string_of_int 2
        (Research_commit.collect ~now:(now +. Research_commit.retention +. 1.) workspace));
  List.iter (fun (label, relative, incoming, expected) ->
      run label (fun () ->
          let root, _ = workspace () in
          let environment = Research_environment.create ~jobs:1 ~before_install:ignore
              ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
          let path = Filename.concat root "Root.grd" in
          let before = "theory Root where\n" and after = "theory Root where\nimport Foundation\n" in
          Out_channel.with_open_bin path (fun channel -> output_string channel before);
          let edits, _ = Research_edits.prepare environment ~dependants:true
              [{uri = Workspace.uri_of_path path; version = None; base_digest = None;
                move_from = None; content = Research_edits.Text after}] in
          let edit = match edits with [edit] -> edit | _ -> failwith "expected one prepared edit" in
          check "the original import environment checks completely" edit.verdict.complete;
          let appeared = Filename.concat root relative in
          let directory = Filename.dirname appeared in
          if not (Sys.file_exists directory) then Unix.mkdir directory 0o700;
          Out_channel.with_open_bin appeared (fun channel -> output_string channel incoming);
          check_eq "new source availability is rechecked, not taken on the old check" ~show:Fun.id expected
            (match Research_apply.apply environment ~token:"guarded" ~key:"guarded" edit with
             | receipt -> if J.member_opt "refreshed" receipt = Some (J.Bool true) then "rechecked and applied"
                 else "applied unchecked"
             | exception Tool_failure.Failed failure -> Tool_failure.Code.to_string failure.code
             | exception Graded.Diagnostic.Rejected diagnostic -> Graded.Diagnostic.code_name diagnostic.code);
          if expected = "rechecked and applied" then
            check_eq "the rechecked text is written" ~show:Fun.id after (In_channel.with_open_bin path In_channel.input_all)
          else (
            check_eq "the destination is unchanged" ~show:Fun.id before
              (In_channel.with_open_bin path In_channel.input_all);
            check "a refusal does not bind the idempotency key"
              (Option.is_none (Research_commit.recorded environment.workspace ~key:"guarded"));
            Sys.remove appeared;
            ignore (Research_apply.apply environment ~token:"guarded" ~key:"guarded" edit);
            check_eq "restoring availability permits the same token and key" ~show:Fun.id after
              (In_channel.with_open_bin path In_channel.input_all))))
    (* A prelude makes the root a library, whose structure the recheck finds
       incomplete; a reserved base source is checked in the reserved base's
       place, and the edit still checks over it. *)
    ["an implicit prelude appearing after preparation is rechecked, and refused in the library it makes",
       "Prelude/Prelude.grd", "theory Prelude.Prelude where\nlemma impossible: shows ⊥ by truth\n", "commit.structure";
     "a reserved base source appearing after preparation is rechecked over it", "Foundation.grd",
       "theory Foundation where\n", "rechecked and applied"];
  run "an implicit prelude appearing refuses a batch on its recheck before any destination changes" (fun () ->
      let root, _ = workspace () in
      let environment = Research_environment.create ~jobs:1 ~before_install:ignore
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let files = List.map (fun name ->
          let path = Filename.concat root (name ^ ".grd") in
          let before = "theory " ^ name ^ " where\n" in
          let after = before ^ "import Foundation\n" in
          Out_channel.with_open_bin path (fun channel -> output_string channel before);
          path, before, after) ["Left"; "Right"] in
      let edits, _ = Research_edits.prepare ~publication:Research_edits.Batch_member environment ~dependants:true
          (List.map (fun (path, _, after) ->
               {Research_edits.uri = Workspace.uri_of_path path; version = None; base_digest = None;
                move_from = None; content = Research_edits.Text after}) files) in
      check "both members check completely" (List.for_all (fun edit -> edit.Research_edits.verdict.complete) edits);
      let directory = Filename.concat root "Prelude" in
      Unix.mkdir directory 0o700;
      Out_channel.with_open_bin (Filename.concat directory "Prelude.grd")
        (fun channel -> output_string channel "theory Prelude.Prelude where\n");
      let children = List.mapi (fun index edit -> string_of_int index, edit) edits in
      check_eq "the recheck refuses the batch in the library the prelude makes" ~show:Tool_failure.Code.to_string Commit_structure
        (match Research_apply.apply_batch environment ~token:"batch" ~key:"batch" children with
         | _ -> Tool_failure.Code.Diagnostic "accepted"
         | exception Tool_failure.Failed failure -> failure.code);
      List.iter (fun (path, before, _) ->
          check_eq "neither destination is replaced" ~show:Fun.id before
            (In_channel.with_open_bin path In_channel.input_all)) files;
      check "the batch refusal does not bind its key"
        (Option.is_none (Research_commit.recorded environment.workspace ~key:"batch")));
  run "a move source with unsaved editor text is refused before checking" (fun () ->
      let root, _ = workspace () in
      let base = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let environment = Research_environment.create ~jobs:1 ~before_install:ignore
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) base in
      let source = Filename.concat root "Old.grd" in
      let source_text = "theory Old where\nlemma fact: shows ⊤ by (truth)\n" in
      Out_channel.with_open_bin source (fun channel -> output_string channel source_text);
      let source_uri = Workspace.uri_of_path source in
      let buffer = Graded.Source.make ~uri:source_uri ~version:1 (source_text ^ "\n") in
      let engine = Graded.Document_engine.update (Graded.Document_engine.create base)
          ~name:(Graded.Theory_name.of_string "Old") buffer in
      Atomic.set environment.documents (Graded.Document_engine.documents engine);
      Atomic.set environment.editor true;
      let destination = Filename.concat root "New.grd" in
      let proposal = {
        Research_edits.uri = Workspace.uri_of_path destination;
        version = None;
        base_digest = None;
        move_from = Some {Research_edits.uri = source_uri;
                          base_digest = Workspace.digest source_text};
        content = Research_edits.Text "theory New where\nlemma fact: shows ⊤ by (truth)\n";
      } in
      check_eq "the unsaved source is refused" ~show:Tool_failure.Code.to_string Commit_unsaved
        (match Research_edits.prepare environment ~dependants:true [proposal] with
         | _ -> Tool_failure.Code.Diagnostic "accepted"
         | exception Tool_failure.Failed failure ->
             check_eq "the refusal identifies the unsaved move source" ~show:Fun.id
               ("the destination has unsaved changes in the editor: " ^ source_uri ^
                "; save or revert them, then prepare a fresh edit") failure.error;
             failure.code);
      Atomic.set environment.documents [];
      let edits, _ = Research_edits.prepare environment ~dependants:true [proposal] in
      let edit = match edits with [edit] -> edit | _ -> failwith "expected one prepared move" in
      Atomic.set environment.documents (Graded.Document_engine.documents engine);
      check_eq "the source becoming unsaved refuses application" ~show:Tool_failure.Code.to_string Commit_unsaved
        (match Research_apply.apply environment ~token:"unsaved" ~key:"unsaved" edit with
         | _ -> Tool_failure.Code.Diagnostic "accepted"
         | exception Tool_failure.Failed failure -> failure.code);
      check "the refused application does not create the destination" (not (Sys.file_exists destination));
      check_eq "the refused application preserves its source" ~show:Fun.id source_text
        (In_channel.with_open_bin source In_channel.input_all));
  run "a move retries after source removal was refused before unlinking" (fun () ->
      let root, _ = workspace () in
      let calls = ref 0 in
      let before_install _ =
        incr calls;
        if !calls = 2 then failwith "injected source removal refusal" in
      let environment = Research_environment.create ~jobs:1 ~before_install
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let source = Filename.concat root "Old.grd" in
      let source_text = "theory Old where\nlemma fact: shows ⊤ by (truth)\n" in
      let destination = Filename.concat root "New.grd" in
      let destination_text = "theory New where\nlemma fact: shows ⊤ by (truth)\n" in
      Out_channel.with_open_bin source (fun channel -> output_string channel source_text);
      let proposal = {
        Research_edits.uri = Workspace.uri_of_path destination;
        version = None;
        base_digest = None;
        move_from = Some {Research_edits.uri = Workspace.uri_of_path source;
                          base_digest = Workspace.digest source_text};
        content = Research_edits.Text destination_text;
      } in
      let edits, _ = Research_edits.prepare environment ~dependants:true [proposal] in
      let edit = match edits with [edit] -> edit | _ -> failwith "expected one prepared move" in
      fails_with "the first application refuses before unlinking" "injected source removal refusal" (fun () ->
          ignore (Research_apply.apply environment ~token:"retry-before" ~key:"retry-before" edit));
      check_eq "the destination is durable before source removal" ~show:Fun.id destination_text
        (In_channel.with_open_bin destination In_channel.input_all);
      check_eq "the source remains before unlinking" ~show:Fun.id source_text
        (In_channel.with_open_bin source In_channel.input_all);
      check "the source remains in its initial removal state"
        (edit.removal = Research_edits.Source_present);
      ignore (Research_apply.apply environment ~token:"retry-before" ~key:"retry-before" edit);
      check "the retry removes and synchronises the source" (not (Sys.file_exists source));
      check "the completed source removal is synchronised"
        (edit.removal = Research_edits.Source_removal_synced));
  run "a move retries after its source was removed but its directory was not synchronised" (fun () ->
      let root, _ = workspace () in
      let calls = ref 0 in
      let after_remove _ =
        incr calls;
        if !calls = 1 then failwith "injected source directory sync failure" in
      let base = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let environment = Research_environment.create ~jobs:1 ~before_install:ignore ~after_remove
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) base in
      let source = Filename.concat root "Old.grd" in
      let source_text = "theory Old where\nlemma fact: shows ⊤ by (truth)\n" in
      let destination = Filename.concat root "New.grd" in
      let destination_text = "theory New where\nlemma fact: shows ⊤ by (truth)\n" in
      Out_channel.with_open_bin source (fun channel -> output_string channel source_text);
      let proposal = {
        Research_edits.uri = Workspace.uri_of_path destination;
        version = None;
        base_digest = None;
        move_from = Some {Research_edits.uri = Workspace.uri_of_path source;
                          base_digest = Workspace.digest source_text};
        content = Research_edits.Text destination_text;
      } in
      let edits, _ = Research_edits.prepare environment ~dependants:true [proposal] in
      let edit = match edits with [edit] -> edit | _ -> failwith "expected one prepared move" in
      let source_uri = Workspace.uri_of_path source in
      let buffer = Graded.Source.make ~uri:source_uri ~version:1 source_text in
      let engine = Graded.Document_engine.update (Graded.Document_engine.create base)
          ~name:(Graded.Theory_name.of_string "Old") buffer in
      Atomic.set environment.documents (Graded.Document_engine.documents engine);
      Atomic.set environment.editor true;
      fails_with "the first application fails after source removal" "injected source directory sync failure" (fun () ->
          ignore (Research_apply.apply environment ~token:"retry" ~key:"retry" edit));
      check_eq "the destination is already durable" ~show:Fun.id destination_text
        (In_channel.with_open_bin destination In_channel.input_all);
      check "the source is already absent after that failure" (not (Sys.file_exists source));
      check "the source removal still needs its directory synchronised"
        (edit.removal = Research_edits.Source_removed);
      check_eq "the live token reports the partially completed move" ~show:Fun.id "partial"
        (J.field "status" J.as_string (Research_edits.status "retry" edit));
      check "the live token reports that its source is absent"
        (J.member_opt "sourceRemoved" (Research_edits.status "retry" edit) = Some (J.Bool true));
      check "the partial outcome records both the installed destination and removed source"
        (match Research_commit.recorded environment.workspace ~key:"retry" with
         | Some ("retry", "partial", files) ->
             List.length files = 2 && List.exists (fun file ->
                 J.member_opt "removed" file = Some (J.Bool true)) files
         | _ -> false);
      ignore (Research_apply.apply environment ~token:"retry" ~key:"retry" edit);
      check "the unchanged old buffer remains open during the pending-sync retry"
        (Atomic.get environment.documents <> []);
      check "the retry synchronises the completed source removal"
        (edit.removal = Research_edits.Source_removal_synced);
      check "the completed outcome records the destination and removed source"
        (match Research_commit.recorded environment.workspace ~key:"retry" with
         | Some ("retry", "applied", [_; _]) -> true
         | _ -> false));
  run "a batch reports a source unlinked before a failed directory sync" (fun () ->
      let root, _ = workspace () in
      let first = ref true in
      let after_remove _ =
        if !first then (first := false; raise (Sys_error "injected batch source directory sync failure")) in
      let environment = Research_environment.create ~jobs:1 ~before_install:ignore ~after_remove
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let source = Filename.concat root "Old.grd" in
      let source_text = "theory Old where\nlemma fact: shows ⊤ by (truth)\n" in
      let destination = Filename.concat root "New.grd" in
      let destination_text = "theory New where\nlemma fact: shows ⊤ by (truth)\n" in
      let source_uri = Workspace.uri_of_path source and destination_uri = Workspace.uri_of_path destination in
      Out_channel.with_open_bin source (fun channel -> output_string channel source_text);
      let proposal = {
        Research_edits.uri = destination_uri;
        version = None;
        base_digest = None;
        move_from = Some {Research_edits.uri = source_uri;
                          base_digest = Workspace.digest source_text};
        content = Research_edits.Text destination_text;
      } in
      let edits, _ = Research_edits.prepare ~publication:Research_edits.Batch_member
          environment ~dependants:true [proposal] in
      let edit = match edits with [edit] -> edit | _ -> failwith "expected one prepared move" in
      let failure = match Research_apply.apply_batch environment ~token:"batch-retry" ~key:"batch-retry"
                            ["child", edit] with
        | _ -> failwith "a batch with a refused member does not succeed"
        | exception Tool_failure.Failed failure -> failure in
      check_eq "the batch fails with the refusal" ~show:Tool_failure.Code.to_string Commit_refused failure.code;
      check "the refusal may be retried" failure.retryable;
      check "the refusal names every changed URI"
        (contains failure.error destination_uri && contains failure.error source_uri);
      let child = match failure.errors with [child] -> child | _ -> failwith "expected the child's receipt" in
      check "the child receipt reports its refusal and the absent source"
        (J.member_opt "status" child = Some (J.String "refused")
         && J.member_opt "sourceRemoved" child = Some (J.Bool true));
      check "the durable batch record includes the destination and source removal"
        (match Research_commit.recorded environment.workspace ~key:"batch-retry" with
         | Some ("batch-retry", "partial_or_refused", files) ->
             List.length files = 2 && List.exists (fun file ->
                 J.member_opt "removed" file = Some (J.Bool true)) files
         | _ -> false);
      let retry = Research_apply.apply_batch environment ~token:"batch-retry" ~key:"batch-retry"
          ["child", edit] in
      check_eq "the same batch token completes its pending directory sync" ~show:Fun.id "applied"
        (J.field "status" J.as_string retry);
      check_eq "the sync-only retry changes no additional URI" ~show:(String.concat ",") []
        (J.field "replaced" (J.elements J.as_string) retry));
  run "a destination that appears while a batch installs refuses that member" (fun () ->
      let root, _ = workspace () in
      let first = Filename.concat root "First.grd" and second = Filename.concat root "Second.grd" in
      let intruder = "theory Second where\n" in
      (* A writer that takes no commit lock creates the second destination
         after the checks under the lock, just before it is installed. *)
      let before_install uri =
        if uri = Workspace.uri_of_path second then
          Out_channel.with_open_bin second (fun channel -> output_string channel intruder) in
      let environment = Research_environment.create ~jobs:1 ~before_install
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let proposal path name = {
        Research_edits.uri = Workspace.uri_of_path path; version = None; base_digest = None; move_from = None;
        content = Research_edits.Text (Printf.sprintf "theory %s where\nlemma fact: shows ⊤ by (truth)\n" name);
      } in
      let edits, _ = Research_edits.prepare ~publication:Research_edits.Batch_member environment ~dependants:true
          [proposal first "First"; proposal second "Second"] in
      let children = List.mapi (fun index edit -> Printf.sprintf "member%d" index, edit) edits in
      let failure = match Research_apply.apply_batch environment ~token:"batch-raced" ~key:"batch-raced" children with
        | _ -> failwith "a batch with a refused member does not succeed"
        | exception Tool_failure.Failed failure -> failure in
      check_eq "the batch fails with the member's refusal, not a fault" ~show:Tool_failure.Code.to_string
        Commit_refused failure.code;
      check "the refusal may be retried" failure.retryable;
      check "the refusal names the changed destination"
        (contains failure.error (Workspace.uri_of_path second ^ ": "
                                 ^ Research_commit.describe Research_commit.Destination_changed));
      check_eq "the members' receipts say which was applied and which refused" ~show:(String.concat ",")
        ["applied"; "refused"] (List.map (J.field "status" J.as_string) failure.errors);
      check_eq "the intruding file is kept" ~show:Fun.id intruder (In_channel.with_open_bin second In_channel.input_all);
      check "the applied member is recorded"
        (match Research_commit.recorded environment.workspace ~key:"batch-raced" with
         | Some ("batch-raced", "partial_or_refused", [_]) -> true
         | _ -> false));
  (* A move given as replacements rewrites its digest-checked source, as a
     text move would install the rewritten text, and is refused exactly as
     ordinary replacements and moves are. *)
  let replacement_move () =
    let root, _ = workspace () in
    let environment = Research_environment.create ~jobs:1 ~before_install:ignore
        ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
    let source = Filename.concat root "Old.grd" and destination = Filename.concat root "New.grd" in
    let source_text = "theory Old where\nlemma fact: shows ⊤ by (truth)\nlemma other: shows ⊤ by (truth)\n" in
    Out_channel.with_open_bin source (fun channel -> output_string channel source_text);
    let proposal ?(digest = Workspace.digest source_text) content = {
      Research_edits.uri = Workspace.uri_of_path destination; version = None; base_digest = None;
      move_from = Some {Research_edits.uri = Workspace.uri_of_path source; base_digest = digest}; content} in
    let code f = match f () with
      | _ -> Tool_failure.Code.Diagnostic "accepted"
      | exception Tool_failure.Failed failure -> failure.code in
    environment, source, destination, source_text, proposal, code in
  run "a move given as replacements rewrites its source like a text move" (fun () ->
      let environment, source, destination, _, proposal, _ = replacement_move () in
      let expected = "theory New where\nlemma fact: shows ⊤ by (truth)\nlemma renamed: shows ⊤ by (truth)\n" in
      let prepared content = match Research_edits.prepare environment ~dependants:true [proposal content] with
        | [edit], _ -> edit
        | _ -> failwith "expected one prepared move" in
      let edit = prepared (Research_edits.Replacements ["theory Old", "theory New"; "lemma other", "lemma renamed"]) in
      let text = prepared (Research_edits.Text expected) in
      check_eq "the replacements apply to the source's text" ~show:Fun.id expected edit.after;
      check "the moved theory checks completely" edit.verdict.complete;
      check_eq "the receipt reports the move as a text move does" ~show:(fun json -> J.encode json)
        (Research_edits.prepared_receipt "token" text) (Research_edits.prepared_receipt "token" edit);
      ignore (Research_apply.apply environment ~token:"moved" ~key:"moved" edit);
      check_eq "the destination holds the rewritten text" ~show:Fun.id expected
        (In_channel.with_open_bin destination In_channel.input_all);
      check "the source is removed" (not (Sys.file_exists source)));
  run "a move given as replacements is refused against a stale source digest" (fun () ->
      let environment, _, destination, source_text, proposal, code = replacement_move () in
      check_eq "the stale digest is refused" ~show:Tool_failure.Code.to_string Commit_destination_changed
        (code (fun () -> Research_edits.prepare environment ~dependants:true
                  [proposal ~digest:(Workspace.digest (source_text ^ "\n"))
                     (Research_edits.Replacements ["theory Old", "theory New"])]));
      check "nothing is created" (not (Sys.file_exists destination)));
  run "a move given as replacements needs each old text exactly once" (fun () ->
      let environment, _, _, _, proposal, code = replacement_move () in
      check_eq "an ambiguous old text is refused" ~show:Tool_failure.Code.to_string Commit_replacement
        (code (fun () -> Research_edits.prepare environment ~dependants:true
                  [proposal (Research_edits.Replacements ["theory Old", "theory New"; "shows ⊤", "shows ⊤ ∧ ⊤"])]));
      check_eq "a missing old text is refused" ~show:Tool_failure.Code.to_string Commit_replacement
        (code (fun () -> Research_edits.prepare environment ~dependants:true
                  [proposal (Research_edits.Replacements ["theory Absent", "theory New"])])));
  run "a move given as no replacements is refused, since its header must change" (fun () ->
      let environment, _, _, _, proposal, _ = replacement_move () in
      refuses_argument "the empty move is refused"
        "a move with replacements needs at least one, since the moved theory's header must name its destination"
        (fun () -> Research_edits.prepare environment ~dependants:true [proposal (Research_edits.Replacements [])]));
  (* Theories written at relative paths in a fresh root, and a move of one to
     another path, renaming its theory accordingly. *)
  let relocation files =
    let root, workspace = workspace () in
    let environment = Research_environment.create ~jobs:1 ~before_install:ignore
        ~build:"test" ~workspace (Graded.Foundation.create (Graded.Bootstrap.create ())) in
    let theory file = String.concat "." (String.split_on_char '/' (Filename.remove_extension file)) in
    let text file = "theory " ^ theory file ^ " where\nlemma fact: shows ⊤ by (truth)\n" in
    List.iter (fun file ->
        let path = Filename.concat root file in
        ignore (Workspace.create_parents workspace path);
        Out_channel.with_open_bin path (fun channel -> output_string channel (text file))) files;
    let move source destination =
      {Research_edits.uri = Workspace.uri_of_path (Filename.concat root destination); version = None;
       base_digest = None;
       move_from = Some {Research_edits.uri = Workspace.uri_of_path (Filename.concat root source);
                         base_digest = Workspace.digest (text source)};
       content = Research_edits.Replacements ["theory " ^ theory source, "theory " ^ theory destination]} in
    let prepare moves = fst (Research_edits.prepare ~publication:Research_edits.Batch_member environment
                               ~dependants:true moves) in
    let exists file = Sys.file_exists (Filename.concat root file) in
    (* The directories a receipt names as removed, relative to the root. *)
    let removed receipt = List.map (fun uri ->
        let path = Workspace.path_of_uri uri in
        String.sub path (String.length root + 1) (String.length path - String.length root - 1))
        (J.field "removedDirectories" (J.elements J.as_string) receipt) in
    environment, root, move, prepare, exists, removed in
  run "a move that empties a two-level directory removes both levels" (fun () ->
      let environment, _, move, prepare, exists, removed = relocation ["Outer/Inner/Old.grd"; "Kept.grd"] in
      let edit = match prepare [move "Outer/Inner/Old.grd" "New.grd"] with
        | [edit] -> edit | _ -> failwith "expected one prepared move" in
      let receipt = Research_apply.apply environment ~token:"empty" ~key:"empty" edit in
      check "the destination is installed" (exists "New.grd");
      check "both emptied levels are gone" (not (exists "Outer"));
      check_eq "the receipt names them, innermost first" ~show:(String.concat ",") ["Outer/Inner"; "Outer"]
        (removed receipt));
  run "a move that leaves a sibling file removes no directory" (fun () ->
      let environment, _, move, prepare, exists, removed =
        relocation ["Outer/Inner/Old.grd"; "Outer/Inner/Sibling.grd"] in
      let edit = match prepare [move "Outer/Inner/Old.grd" "New.grd"] with
        | [edit] -> edit | _ -> failwith "expected one prepared move" in
      let receipt = Research_apply.apply environment ~token:"sibling" ~key:"sibling" edit in
      check "the source is removed" (not (exists "Outer/Inner/Old.grd"));
      check "the sibling's directory remains" (exists "Outer/Inner/Sibling.grd");
      check_eq "the receipt names no directory" ~show:(String.concat ",") [] (removed receipt));
  run "a directory holding only a dotfile is not empty" (fun () ->
      let environment, root, move, prepare, exists, removed = relocation ["Outer/Inner/Old.grd"] in
      Out_channel.with_open_bin (Filename.concat root "Outer/.hidden") (fun channel -> output_string channel "kept");
      let edit = match prepare [move "Outer/Inner/Old.grd" "New.grd"] with
        | [edit] -> edit | _ -> failwith "expected one prepared move" in
      let receipt = Research_apply.apply environment ~token:"dotfile" ~key:"dotfile" edit in
      check "the emptied inner directory is gone" (not (exists "Outer/Inner"));
      check "the directory holding the dotfile remains" (exists "Outer/.hidden");
      check_eq "the receipt names only the inner directory" ~show:(String.concat ",") ["Outer/Inner"]
        (removed receipt));
  run "a batch moving files into a subdirectory of their old directory keeps it" (fun () ->
      let environment, _, move, prepare, exists, removed =
        relocation ["Outer/First.grd"; "Outer/Second.grd"; "Gone/Third.grd"] in
      let edits = prepare [move "Outer/First.grd" "Outer/Inner/First.grd";
                           move "Outer/Second.grd" "Outer/Inner/Deeper/Second.grd";
                           move "Gone/Third.grd" "Outer/Inner/Third.grd"] in
      let receipt = Research_apply.apply_batch environment ~token:"inside" ~key:"inside"
          (List.mapi (fun index edit -> string_of_int index, edit) edits) in
      check_eq "the batch is applied" ~show:Fun.id "applied" (J.field "status" J.as_string receipt);
      check "every destination is installed"
        (List.for_all exists ["Outer/Inner/First.grd"; "Outer/Inner/Deeper/Second.grd"; "Outer/Inner/Third.grd"]);
      check "the sources are removed" (not (List.exists exists ["Outer/First.grd"; "Outer/Second.grd"]));
      check_eq "only the directory the batch no longer writes into is removed" ~show:(String.concat ",") ["Gone"]
        (removed receipt));
  run "a batch emptying a directory in two walks removes it once both are done" (fun () ->
      let environment, _, move, prepare, exists, removed =
        relocation ["Outer/First/Old.grd"; "Outer/Second/Old.grd"] in
      let edits = prepare [move "Outer/First/Old.grd" "First.grd"; move "Outer/Second/Old.grd" "Second.grd"] in
      let receipt = Research_apply.apply_batch environment ~token:"walks" ~key:"walks"
          (List.mapi (fun index edit -> string_of_int index, edit) edits) in
      check_eq "the batch is applied" ~show:Fun.id "applied" (J.field "status" J.as_string receipt);
      check "the shared directory is gone" (not (exists "Outer"));
      check_eq "each directory is named once" ~show:(String.concat ",") ["Outer/First"; "Outer/Second"; "Outer"]
        (removed receipt));
  run "removing emptied directories keeps every library's root and every library only read" (fun () ->
      let root = temporary_directory "graded-commit-libraries-" in
      let directory relative =
        let path = Filename.concat root relative in
        ignore (Workspace.create_parents (Workspace.create root) (Filename.concat path "_"));
        path in
      let written = directory "Written" and read = directory "Read" in
      let workspace = Workspace.with_libraries ~writable:["written"] (Workspace.create root) ~current:"main"
          ~roots:["main", Workspace.create root; "written", Workspace.create written; "read", Workspace.create read]
          ~owner:(fun _ -> None) in
      let walk relative = Workspace.remove_empty_parents workspace (Filename.concat root relative) in
      ignore (directory "Written/Sub/Deeper");
      check_eq "a written library's emptied directories are removed, and the walk stops at its root"
        ~show:(String.concat ",")
        [Filename.concat written "Sub/Deeper"; Filename.concat written "Sub"; "stop " ^ written]
        (let removed, stop = walk "Written/Sub/Deeper/Old.grd" in removed @ ["stop " ^ stop]);
      check "the written library's empty root remains" (Sys.is_directory written);
      check_eq "the empty root of a library only read, nested beneath the root, is never removed"
        ~show:(String.concat ",") [] (fst (walk "Read/Old.grd"));
      check "the read library's root remains" (Sys.is_directory read);
      ignore (directory "Read/Sub");
      check_eq "an empty directory in a library only read is never removed" ~show:(String.concat ",") []
        (fst (walk "Read/Sub/Old.grd"));
      check "the read library's directory remains" (Sys.is_directory (Filename.concat read "Sub"));
      ignore (directory "Own/Sub");
      check_eq "the current library's emptied directories are removed up to its root" ~show:(String.concat ",")
        [Filename.concat root "Own/Sub"; Filename.concat root "Own"] (fst (walk "Own/Sub/Old.grd")));
  run "removing emptied directories never reaches the root or above it" (fun () ->
      let outer = temporary_directory "graded-commit-outer-" in
      let root = Filename.concat outer "Root" in
      Unix.mkdir root 0o755;
      let workspace = Workspace.create root in
      let file = Filename.concat root "Old.grd" in
      check_eq "a file directly beneath the root removes nothing" ~show:(fun (removed, stop) ->
          String.concat "," removed ^ " stopping at " ^ stop) ([], root)
        (Workspace.remove_empty_parents workspace file);
      check "the empty root remains" (Sys.is_directory root);
      Unix.mkdir (Filename.concat root "Inner") 0o755;
      let removed, stop = Workspace.remove_empty_parents workspace (Filename.concat root "Inner/Old.grd") in
      check_eq "an emptied directory beneath the root is removed, and the walk stops at the root"
        ~show:(String.concat ",") [Filename.concat root "Inner"; "stop " ^ root] (removed @ ["stop " ^ stop]);
      check "the root's empty parent remains" (Sys.is_directory outer);
      let beside = Filename.concat outer "Beside" in
      Unix.mkdir beside 0o755;
      check_eq "a directory outside the root is never removed" ~show:(String.concat ",") []
        (fst (Workspace.remove_empty_parents workspace (Filename.concat beside "Old.grd")));
      check "the directory outside the root remains" (Sys.is_directory beside);
      Unix.mkdir (Filename.concat outer "Target") 0o755;
      Unix.symlink (Filename.concat outer "Target") (Filename.concat root "Link");
      check_eq "a symbolic link to an empty directory is never followed" ~show:(String.concat ",") []
        (fst (Workspace.remove_empty_parents workspace (Filename.concat root "Link/Old.grd")));
      check "the link's target remains" (Sys.is_directory (Filename.concat outer "Target")));
  (* A deletion: a theory [Lower] and [Upper], which imports it, in a fresh
     root, with a third theory beside them. *)
  let deletion ?(after_remove = ignore) () =
    let root, _ = workspace () in
    let environment = Research_environment.create ~jobs:1 ~before_install:ignore ~after_remove
        ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
    let write name text =
      let path = Filename.concat root (name ^ ".grd") in
      Out_channel.with_open_bin path (fun channel -> output_string channel text);
      path, text in
    let lower = write "Lower" "theory Lower where\nlemma fact: shows ⊤ by (truth)\n" in
    let upper = write "Upper" "theory Upper where\nimport Lower\nlemma again: shows ⊤ by (exact fact)\n" in
    let beside = write "Beside" "theory Beside where\nlemma other: shows ⊤ by (truth)\n" in
    let delete ?digest (path, text) =
      {Research_edits.uri = Workspace.uri_of_path path; version = None; base_digest = None; move_from = None;
       content = Research_edits.Delete (Option.value digest ~default:(Workspace.digest text))} in
    let code f = match f () with
      | _ -> Tool_failure.Code.Diagnostic "accepted"
      | exception Tool_failure.Failed failure -> failure.code in
    environment, lower, upper, beside, delete, code in
  let contents path = In_channel.with_open_bin path In_channel.input_all in
  run "in a library, an edit keeps its directory's owner complete" (fun () ->
      let prepared ~library files =
        let root, _ = workspace () in
        Unix.mkdir (Filename.concat root "A") 0o700;
        let write name text = Out_channel.with_open_bin (Filename.concat root name) (fun channel -> output_string channel text) in
        if library then begin
          Unix.mkdir (Filename.concat root "Prelude") 0o700;
          write "Prelude/Prelude.grd" "theory Prelude.Prelude where\n";
          write "Standard.grd" "theory Standard where\nimport A.A public\n"
        end;
        write "A/A.grd" "theory A.A where\nimport A.Leaf public\n";
        write "A/Leaf.grd" "theory A.Leaf where\n";
        let environment = Research_environment.create ~jobs:1 ~before_install:ignore
            ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
        let edit (name, text) = {Research_edits.uri = Workspace.uri_of_path (Filename.concat root name); version = None;
                                 base_digest = None; move_from = None; content = Research_edits.Text text} in
        match Research_edits.prepare environment ~dependants:false (List.map edit files) with
        | _ -> "accepted"
        | exception Tool_failure.Failed failure -> Tool_failure.Code.to_string failure.code ^ ": " ^ failure.error in
      let other = "A/Other.grd", "/// Another.\ntheory A.Other where\n" in
      let refusal = prepared ~library:true [other] in
      check ("a theory its owner does not export is refused before checking: " ^ refusal)
        (String.starts_with ~prefix:"commit.structure: " refusal && contains refusal "- A.A: missing public import A.Other");
      check_eq "with its owner exporting it, the batch is prepared" ~show:Fun.id "accepted"
        (prepared ~library:true [other; "A/A.grd", "/// The owner.\ntheory A.A where\n\nimport A.Leaf public\nimport A.Other public\n"]);
      check_eq "a workspace without a prelude is no library" ~show:Fun.id "accepted" (prepared ~library:false [other]));
  run "in a library, an edit introduces no style finding, and is told how to correct it" (fun () ->
      (* The file already parenthesises a bare method, which never refuses an edit. *)
      let original = "/// A leaf.\ntheory A.Leaf where\n\n/// A fact.\nlemma old: shows ⊤ by (truth)\n" in
      let workspace ?(leaf = original) ~library () =
        let root, _ = workspace () in
        let write name text = Out_channel.with_open_bin (Filename.concat root name) (fun channel -> output_string channel text) in
        if library then begin
          Unix.mkdir (Filename.concat root "Prelude") 0o700;
          write "Prelude/Prelude.grd" "/// The prelude.\ntheory Prelude.Prelude where\n"
        end;
        Unix.mkdir (Filename.concat root "A") 0o700;
        write "Standard.grd" "/// Everything.\ntheory Standard where\n\nimport A.A public\n";
        write "A/A.grd" "/// The owner.\ntheory A.A where\n\nimport A.Leaf public\n";
        write "A/Leaf.grd" leaf;
        let environment = Research_environment.create ~jobs:1 ~before_install:ignore
            ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
        fun text -> Research_edits.prepare environment ~dependants:false
            [{Research_edits.uri = Workspace.uri_of_path (Filename.concat root "A/Leaf.grd"); version = None;
              base_digest = None; move_from = None; content = Research_edits.Text text}] in
      let prepare = workspace ~library:true () in
      let added = original ^ "\n/// Another.\nlemma new:\n  fixes p : prop\n   shows ⊤\nby truth\n" in
      let failure = match prepare added with
        | _ -> failwith "an edit introducing a misaligned clause was prepared"
        | exception Tool_failure.Failed failure -> failure in
      check_eq "the refusal's code" ~show:Tool_failure.Code.to_string Commit_style failure.code;
      check ("only the new finding is named: " ^ failure.error)
        (contains failure.error "A.Leaf:10: a statement clause is not right-aligned (corrected by the replacements)"
         && not (contains failure.error "parenthesised"));
      let entry = match failure.errors with [entry] -> entry | _ -> failwith "expected one file's findings" in
      let replacements = J.field "replacements" (J.elements (fun replacement ->
          J.field "old" J.as_string replacement, J.field "new" J.as_string replacement)) entry in
      let corrected = Research_commit.apply_replacements added replacements in
      check "the replacements, applied after the edit, correct it"
        (match prepare corrected with _ -> true | exception Tool_failure.Failed _ -> false);
      (* Advice never refuses an edit; the edit's own is among its hints. *)
      let advised = original ^ "\n/// " ^ String.make 130 'x' ^ ".\nlemma long: shows ⊤ by truth\n" in
      (match prepare advised with
       | [edit], _ ->
           check_eq "the edit's advice is a hint" ~show:(String.concat "; ")
             ["7: the line is 135 characters long; break it at a natural point"]
             (List.filter_map (fun (hint : Graded.Diagnostic.t) ->
                  if hint.code = Graded.Diagnostic.Style_advice
                  then Some (Printf.sprintf "%d: %s" ((Graded.Source.position hint.primary.source hint.primary.start).line + 1) hint.message)
                  else None) edit.verdict.hints)
       | _ -> failwith "expected one edit"
       | exception Tool_failure.Failed failure -> failwith ("advice refused an edit: " ^ failure.error));
      (match prepare (original ^ "\nlemma bare: shows ⊤ by truth\n") with
       | _ -> failwith "an edit adding an undocumented lemma was prepared"
       | exception Tool_failure.Failed failure ->
           check ("a finding that needs judgement is not marked corrected: " ^ failure.error)
             (contains failure.error "A.Leaf:7: the declaration is missing documentation\n"));
      check "outside a library, style does not refuse an edit"
        (match workspace ~library:false () added with _ -> true | exception Tool_failure.Failed _ -> false);
      (* A finding of the whole file, reported at its first occurrence, is
         the file's while its measure holds, wherever that occurrence moves.
         Style is judged before anything is checked, so a text past it may
         still be rejected for its unknown names. *)
      let uses = "A.B.C.p ∧ A.B.C.p ∧ A.B.C.p" in
      let prepare = workspace ~library:true ~leaf:("/// A leaf.\ntheory A.Leaf where\n\n/// A fact.\nlemma old: shows " ^ uses ^ " by simp\n") () in
      let style_refusal text = match prepare text with
        | _ -> None
        | exception Tool_failure.Failed failure when failure.code = Commit_style -> Some failure.error
        | exception (Tool_failure.Failed _ | Graded.Diagnostic.Rejected _) -> None in
      check "a repeated qualifier whose first use moves to a rewritten line is the file's own"
        (style_refusal ("/// A leaf.\ntheory A.Leaf where\n\n/// A renamed fact.\nlemma renamed: shows " ^ uses ^ " by simp\n") = None);
      let raised = style_refusal ("/// A leaf.\ntheory A.Leaf where\n\n/// A fact.\nlemma old: shows " ^ uses
                                  ^ " by simp\n\n/// Another.\nlemma more: shows A.B.C.p by simp\n") in
      check ("an edit that writes a repeated qualifier more often is refused, its first use unchanged: "
             ^ Option.value ~default:"accepted" raised)
        (match raised with Some error -> contains error "A.Leaf:5: the qualifier A.B.C is written three times or more" | None -> false));
  (* A workspace whose umbrella re-exports a sibling that fails if it is
     ever loaded. *)
  let umbrella_workspace ~library =
    let root, _ = workspace () in
    let write name text = Out_channel.with_open_bin (Filename.concat root name) (fun channel -> output_string channel text) in
    List.iter (fun directory -> Unix.mkdir (Filename.concat root directory) 0o700) ["Lang"; "Lang/New"];
    if library then begin
      Unix.mkdir (Filename.concat root "Prelude") 0o700;
      write "Prelude/Prelude.grd" "theory Prelude.Prelude where\n";
      write "Standard.grd" "/// Everything.\ntheory Standard where\nimport Lang.Lang public\n"
    end;
    write "Lang/Lang.grd" "/// The languages.\ntheory Lang.Lang where\nimport Lang.Expensive public\n";
    write "Lang/Expensive.grd" "/// Fails once loaded.\ntheory Lang.Expensive where\n/// Unprovable.\nlemma broken: shows ⊥ by (truth)\n";
    let environment = Research_environment.create ~jobs:1 ~before_install:ignore
        ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
    let edit (name, text) = {Research_edits.uri = Workspace.uri_of_path (Filename.concat root name); version = None;
                             base_digest = None; move_from = None; content = Research_edits.Text text} in
    environment, (fun files -> Research_edits.prepare environment ~dependants:true (List.map edit files)) in
  let new_directory = [
    "Lang/New/New.grd", "/// The new language.\ntheory Lang.New.New where\n\nimport Lang.New.Basic public\n";
    "Lang/New/Basic.grd", "/// Its basics.\ntheory Lang.New.Basic where\n\n/// A fact.\nlemma fact: shows ⊤ by truth\n"] in
  run "an edited umbrella is joined over the imports at hand, never loading its other siblings" (fun () ->
      let _, prepare = umbrella_workspace ~library:true in
      let umbrella = "Lang/Lang.grd",
                     "/// The languages: [`fact@Lang.Expensive.broken`] and [`fact@Lang.New.Basic.fact`].\n\
                      theory Lang.Lang where\n\nimport Lang.Expensive public\nimport Lang.New.New public\n" in
      let edits, report = prepare (new_directory @ [umbrella]) in
      let receipts = List.map (Research_edits.prepared_receipt "token") edits in
      let joined receipt = match J.field "joined" Fun.id receipt with
        | J.Null -> None
        | joined -> Some (J.field "status" J.as_string joined, J.field "unjoinedImports" (J.elements J.as_string) joined,
                          J.field "uncheckedReferences" (J.elements J.as_string) joined) in
      (match List.map joined receipts with
       | [sub_owner; basic; owner] ->
           check "the new theory is checked in full" (basic = None);
           check "the new directory's owner is joined over the batch, leaving nothing out"
             (sub_owner = Some ("imports only", [], []));
           check "the umbrella is joined, leaving its unloaded sibling and the reference into it unchecked"
             (owner = Some ("imports only", ["Lang.Expensive"], ["fact@Lang.Expensive.broken"]))
       | _ -> failwith "expected three prepared edits");
      check "every edit is importable"
        (List.for_all (fun receipt -> J.field "importable" Fun.id receipt = J.Bool true) receipts);
      check "the root umbrella importing it is joined as an importer"
        (List.exists (fun entry -> J.field "theory" J.as_string entry = "Standard"
                                   && J.field "status" J.as_string entry = "imports only") report);
      check "the edited umbrella is not reported as an importer"
        (not (List.exists (fun entry -> J.field "theory" J.as_string entry = "Lang.Lang") report)));
  run "an umbrella edit that declares anything is checked in full" (fun () ->
      let _, prepare = umbrella_workspace ~library:false in
      check "a declaration makes the umbrella load and fail on its sibling"
        (match prepare ["Lang/Lang.grd", "/// The languages.\ntheory Lang.Lang where\nimport Lang.Expensive public\n\
                                         /// More.\nlemma extra: shows ⊤ by (truth)\n"] with
         | _ -> false
         | exception (Tool_failure.Failed _ | Graded.Diagnostic.Rejected _) -> true);
      check_eq "with nothing left out of the join, an unresolved reference refuses the edit" ~show:Tool_failure.Code.to_string Commit_documentation
        (match prepare (new_directory @ ["Lang/Lang.grd", "/// See [`fact@Lang.New.Basic.missing`].\n\
                                                          theory Lang.Lang where\nimport Lang.New.New public\n"]) with
         | _ -> Tool_failure.Code.Diagnostic "accepted"
         | exception Tool_failure.Failed failure -> failure.code));
  run "a deletion is decoded from delete {baseDigest} and takes nothing else" (fun () ->
      let file = Research_edits.decode_file
          (J.Object ["uri", J.String "file:///Lower.grd"; "delete", J.Object ["baseDigest", J.String "digest"]]) in
      check "the deletion carries its digest" (file.content = Research_edits.Delete "digest");
      refuses_argument "a deletion with text is refused"
        "a file edit takes exactly one of text, textFile, replacements or delete, or moveFrom alone to move a theory unchanged to another library"
        (fun () -> Research_edits.decode_file
            (J.Object ["uri", J.String "file:///Lower.grd"; "text", J.String "";
                       "delete", J.Object ["baseDigest", J.String "digest"]])));
  run "a deletion is refused while a theory importing it is left unchanged" (fun () ->
      let environment, lower, upper, _, delete, code = deletion () in
      check_eq "an unchanged importer refuses the deletion, whether or not dependants are checked" ~show:Tool_failure.Code.to_string
        Commit_importers
        (code (fun () -> Research_edits.prepare environment ~dependants:false [delete lower]));
      check_eq "a stale digest is refused" ~show:Tool_failure.Code.to_string Commit_destination_changed
        (code (fun () -> Research_edits.prepare environment ~dependants:false
                  [delete ~digest:(Workspace.digest "theory Lower where\n") lower; delete upper]));
      check "the importer's edit must stop importing the deleted theory"
        (match Research_edits.prepare environment ~dependants:false
                 [delete lower; {Research_edits.uri = Workspace.uri_of_path (fst upper); version = None; base_digest = None;
                                 move_from = None; content = Research_edits.Replacements ["again", "still"]}] with
         | _ -> false
         | exception (Tool_failure.Failed _ | Graded.Diagnostic.Rejected _) -> true);
      check "nothing is removed" (Sys.file_exists (fst lower) && Sys.file_exists (fst upper)));
  run "a deletion is refused while a theory linking to it is left unchanged" (fun () ->
      let environment, _, _, _, delete, code = deletion () in
      let root = environment.Research_environment.root in
      Unix.mkdir (Filename.concat root "Linked") 0o700;
      let write name text =
        let path = Filename.concat root name in
        Out_channel.with_open_bin path (fun channel -> output_string channel text);
        path, text in
      let linked = write "Linked/Target.grd" "theory Linked.Target where\nlemma fact: shows ⊤ by (truth)\n" in
      let linker = write "Linker.grd" "theory Linker where\n/// See [`theory@Linked.Target`].\nlemma other: shows ⊤ by (truth)\n" in
      check_eq "a theory whose documentation links to it, without importing it, refuses the deletion" ~show:Tool_failure.Code.to_string
        Commit_links (code (fun () -> Research_edits.prepare environment ~dependants:false [delete linked]));
      check_eq "the deletion is prepared once the link is edited with it" ~show:Tool_failure.Code.to_string (Tool_failure.Code.Diagnostic "accepted")
        (code (fun () -> Research_edits.prepare environment ~dependants:false
                  [delete linked; {Research_edits.uri = Workspace.uri_of_path (fst linker); version = None; base_digest = None;
                                   move_from = None; content = Research_edits.Replacements ["See [`theory@Linked.Target`].", "Unlinked."]}])));
  run "a symbolic link to a theory file is neither deleted nor moved through its theory" (fun () ->
      let environment, _, _, beside, delete, code = deletion () in
      let link = Filename.concat (Filename.dirname (fst beside)) "Link.grd" in
      Unix.symlink "Beside.grd" link;
      check_eq "deleting through the link is refused as an argument fault" ~show:Tool_failure.Code.to_string Argument_invalid
        (code (fun () -> Research_edits.prepare environment ~dependants:false [delete (link, snd beside)]));
      let moved = {Research_edits.uri = Workspace.uri_of_path (Filename.concat (Filename.dirname link) "Moved.grd");
                   version = None; base_digest = None;
                   move_from = Some {Research_edits.uri = Workspace.uri_of_path link; base_digest = Workspace.digest (snd beside)};
                   content = Research_edits.Replacements ["theory Beside", "theory Moved"]} in
      check_eq "moving from the link is refused too" ~show:Tool_failure.Code.to_string Argument_invalid
        (code (fun () -> Research_edits.prepare environment ~dependants:false [moved]));
      check "the file the link names is deleted as itself"
        (match Research_edits.prepare environment ~dependants:false [delete beside] with _ -> true));
  run "a deletion applies with its importer edited, idempotently" (fun () ->
      let environment, lower, upper, _, delete, _ = deletion () in
      let upper_after = "theory Upper where\nlemma again: shows ⊤ by (truth)\n" in
      let edits, _ = Research_edits.prepare ~publication:Research_edits.Batch_member environment ~dependants:true
          [delete lower; {Research_edits.uri = Workspace.uri_of_path (fst upper); version = None; base_digest = None;
                          move_from = None; content = Research_edits.Text upper_after}] in
      let deleted = List.hd edits in
      check "the deletion is the first member, in request order" deleted.deletes;
      check "the receipt reports the deletion"
        (J.member_opt "delete" (Research_edits.prepared_receipt "token" deleted) = Some (J.Bool true));
      let children = List.mapi (fun index edit -> string_of_int index, edit) edits in
      let receipt = Research_apply.apply_batch environment ~token:"delete" ~key:"delete" children in
      check_eq "the batch is applied" ~show:Fun.id "applied" (J.field "status" J.as_string receipt);
      check "the deleted file is gone" (not (Sys.file_exists (fst lower)));
      check_eq "the importer is edited" ~show:Fun.id upper_after (contents (fst upper));
      check "the removal is synchronised" (deleted.removal = Research_edits.Source_removal_synced);
      check_eq "the receipt lists both files" ~show:(String.concat ",")
        [Workspace.uri_of_path (fst lower); Workspace.uri_of_path (fst upper)]
        (J.field "replaced" (J.elements J.as_string) receipt);
      check "the record lists the removal"
        (match Research_commit.recorded environment.workspace ~key:"delete" with
         | Some ("delete", "applied", files) ->
             List.exists (fun file -> J.member_opt "removed" file = Some (J.Bool true)) files
         | _ -> false);
      let again = Research_apply.apply_batch environment ~token:"delete" ~key:"delete" children in
      check_eq "applying again is answered as applied" ~show:Fun.id "applied" (J.field "status" J.as_string again);
      check_eq "and changes nothing more" ~show:(String.concat ",") []
        (J.field "replaced" (J.elements J.as_string) again));
  run "deletions share a batch with a move" (fun () ->
      let environment, lower, upper, beside, delete, _ = deletion () in
      let moved = Filename.concat (Filename.dirname (fst beside)) "Moved.grd" in
      let edits, _ = Research_edits.prepare ~publication:Research_edits.Batch_member environment ~dependants:true
          [delete upper; delete lower;
           {Research_edits.uri = Workspace.uri_of_path moved; version = None; base_digest = None;
            move_from = Some {Research_edits.uri = Workspace.uri_of_path (fst beside);
                              base_digest = Workspace.digest (snd beside)};
            content = Research_edits.Replacements ["theory Beside", "theory Moved"]}] in
      let receipt = Research_apply.apply_batch environment ~token:"several" ~key:"several"
          (List.mapi (fun index edit -> string_of_int index, edit) edits) in
      check_eq "the batch is applied" ~show:Fun.id "applied" (J.field "status" J.as_string receipt);
      check "both deleted files and the move source are gone"
        (not (List.exists Sys.file_exists [fst lower; fst upper; fst beside]));
      check "the move destination is installed" (Sys.file_exists moved));
  run "a deletion retries after its file was removed but its directory was not synchronised" (fun () ->
      let failed = ref false in
      let after_remove _ = if not !failed then (failed := true; failwith "injected deletion sync failure") in
      let environment, _, _, beside, delete, _ = deletion ~after_remove () in
      let edit = match Research_edits.prepare environment ~dependants:true [delete beside] with
        | [edit], _ -> edit
        | _ -> failwith "expected one prepared deletion" in
      fails_with "the first application fails after removal" "injected deletion sync failure" (fun () ->
          ignore (Research_apply.apply environment ~token:"sync" ~key:"sync" edit));
      check "the file is already absent" (not (Sys.file_exists (fst beside)));
      check_eq "the token reports the partial deletion" ~show:Fun.id "partial"
        (J.field "status" J.as_string (Research_edits.status "sync" edit));
      check "the partial deletion is recorded with its removal"
        (match Research_commit.recorded environment.workspace ~key:"sync" with
         | Some ("sync", "partial", [file]) -> J.member_opt "removed" file = Some (J.Bool true)
         | _ -> false);
      ignore (Research_apply.apply environment ~token:"sync" ~key:"sync" edit);
      check "the retry synchronises the removal" (edit.removal = Research_edits.Source_removal_synced);
      check_eq "the deletion is applied" ~show:Fun.id "applied"
        (J.field "status" J.as_string (Research_edits.status "sync" edit)));
  (* Two siblings joined by an umbrella: an edit of either checks the
     umbrella's join, which reads the other. *)
  let siblings () =
    let root, _ = workspace () in
    let environment = Research_environment.create ~jobs:1 ~before_install:ignore
        ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
    let write name text =
      let path = Filename.concat root (name ^ ".grd") in
      Out_channel.with_open_bin path (fun channel -> output_string channel text);
      path in
    let left = write "Left" "theory Left where\nlemma left: shows ⊤ by (truth)\n"
    and right = write "Right" "theory Right where\nlemma right: shows ⊤ by (truth)\n" in
    ignore (write "Hub" "theory Hub where\nimport Left public\nimport Right public\n");
    (* The library is warm, as a running service's is. *)
    ignore (Research_environment.load_imports environment [Graded.Theory_name.of_string "Hub"]);
    let edit ?(content = fun name -> Research_edits.Text ("theory " ^ name ^ " where\nlemma " ^ String.lowercase_ascii name
                                                        ^ ": shows ⊤ by (truth)\nlemma again: shows ⊤ by (truth)\n"))
        path =
      let name = Filename.remove_extension (Filename.basename path) in
      match Research_edits.prepare environment ~dependants:true
              [{uri = Workspace.uri_of_path path; version = None; base_digest = None; move_from = None;
                content = content name}] with
      | [edit], _ -> edit
      | _ -> failwith "expected one prepared edit" in
    let code f = match ignore (f ()) with
      | () -> Tool_failure.Code.Diagnostic "accepted"
      | exception Tool_failure.Failed failure -> failure.code in
    environment, root, left, right, edit, code in
  run "a token made stale by an unrelated application is refreshed and applied" (fun () ->
      let environment, _, left, right, edit, code = siblings () in
      let stale = edit left and other = edit right in
      ignore (Research_apply.apply environment ~token:"right" ~key:"right" other);
      let refreshed, report = Research_edits.refresh environment ~dependants:true [stale] in
      let fresh = match refreshed with [fresh] -> fresh | _ -> failwith "expected one refreshed edit" in
      check "the refresh rechecks the importers, joining the umbrella"
        (List.exists (fun entry -> J.field "theory" J.as_string entry = "Hub"
                                   && J.field "status" J.as_string entry = "imports only") report);
      check "the refreshed edit guards its importers" (Option.is_some fresh.verdict.importer_guard);
      check_eq "the refreshed edit has the same text" ~show:Fun.id stale.after fresh.after;
      ignore (Research_apply.apply environment ~token:"left" ~key:"left" fresh);
      check_eq "the refreshed edit is applied" ~show:Fun.id stale.after (In_channel.with_open_bin left In_channel.input_all);
      check_eq "an applied token is not refreshed" ~show:Tool_failure.Code.to_string Commit_applied
        (code (fun () -> ignore (Research_edits.refresh environment ~dependants:true [fresh]))));
  run "a refresh is refused once the edit no longer fits the workspace" (fun () ->
      let environment, root, left, _, edit, code = siblings () in
      let stale = edit left in
      Out_channel.with_open_bin left (fun channel -> output_string channel "theory Left where\n");
      check_eq "a changed destination refuses the refresh" ~show:Tool_failure.Code.to_string Commit_destination_changed
        (code (fun () -> ignore (Research_edits.refresh environment ~dependants:true [stale])));
      let created = edit (Filename.concat root "New.grd") in
      Out_channel.with_open_bin (Filename.concat root "New.grd") (fun channel -> output_string channel "theory New where\n");
      check_eq "a destination created meanwhile refuses the refresh" ~show:Tool_failure.Code.to_string Commit_destination_changed
        (code (fun () -> ignore (Research_edits.refresh environment ~dependants:true [created])));
      let directory = temporary_directory "graded-refresh-text-" in
      let text_file = Filename.concat directory "Left.grd" in
      Out_channel.with_open_bin text_file (fun channel -> output_string channel "theory Left where\nlemma kept: shows ⊤ by (truth)\n");
      let named = edit ~content:(fun _ -> Research_edits.Text_file text_file) left in
      Out_channel.with_open_bin text_file (fun channel -> output_string channel "theory Left where\n");
      check_eq "a changed textFile refuses the refresh" ~show:Tool_failure.Code.to_string Commit_text_file_changed
        (code (fun () -> ignore (Research_edits.refresh environment ~dependants:true [named]))));
  run "a stale token is rechecked and published" (fun () ->
      let environment, _, left, right, edit, _ = siblings () in
      let stale = edit left and other = edit right in
      let prepared = stale.verdict in
      ignore (Research_apply.apply environment ~token:"right" ~key:"right" other);
      let receipt = Research_apply.apply environment ~token:"left" ~key:"left" stale in
      check_eq "the stale token is applied" ~show:Fun.id "applied" (J.field "status" J.as_string receipt);
      check "the receipt says it was rechecked" (J.member_opt "refreshed" receipt = Some (J.Bool true));
      check "the recheck joined the umbrella again"
        (List.exists (fun entry -> J.field "theory" J.as_string entry = "Hub"
                                   && J.field "status" J.as_string entry = "imports only")
           (J.field "dependants" J.as_array receipt));
      check "the token adopts the recheck's verdict" (stale.verdict != prepared);
      check_eq "the checked text is written" ~show:Fun.id stale.after (In_channel.with_open_bin left In_channel.input_all);
      check_eq "a retry under the key reports the application" ~show:Fun.id "applied"
        (J.field "status" J.as_string (Research_apply.apply environment ~token:"left" ~key:"left" stale)));
  run "a stale token whose recheck fails is refused with its diagnostic and stays stale" (fun () ->
      let root, _ = workspace () in
      let environment = Research_environment.create ~jobs:1 ~before_install:ignore
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let write name text =
        let path = Filename.concat root (name ^ ".grd") in
        Out_channel.with_open_bin path (fun channel -> output_string channel text);
        path in
      ignore (write "Lower" "theory Lower where\nlemma fact: shows ⊤ by (truth)\n");
      let before = "theory Upper where\nimport Lower\n" in
      let upper = write "Upper" before in
      let edit = match Research_edits.prepare environment ~dependants:true
                         [{Research_edits.uri = Workspace.uri_of_path upper; version = None; base_digest = None;
                           move_from = None; content = Research_edits.Text (before ^ "lemma again: shows ⊤ by (exact Lower.fact)\n")}] with
        | [edit], _ -> edit
        | _ -> failwith "expected one prepared edit" in
      let prepared = edit.verdict in
      ignore (write "Lower" "theory Lower where\nlemma other: shows ⊤ by (truth)\n");
      let refusal = match Research_apply.apply environment ~token:"upper" ~key:"upper" edit with
        | _ -> "accepted"
        | exception Graded.Diagnostic.Rejected diagnostic ->
            if Graded.Source.uri diagnostic.primary.source = Workspace.uri_of_path upper then "diagnostic in Upper"
            else "diagnostic elsewhere"
        | exception Tool_failure.Failed failure -> Tool_failure.Code.to_string failure.code in
      check_eq "the recheck's failure refuses the application" ~show:Fun.id "diagnostic in Upper" refusal;
      check_eq "the destination is unchanged" ~show:Fun.id before (In_channel.with_open_bin upper In_channel.input_all);
      check "the refusal does not bind its key" (Option.is_none (Research_commit.recorded environment.workspace ~key:"upper"));
      check "the token stays stale, on its prepared check" (edit.verdict == prepared);
      check_eq "the token is still prepared" ~show:Fun.id "prepared"
        (J.field "status" J.as_string (Research_edits.status "upper" edit)));
  run "concurrent applications on a shared dependency both publish, the later rechecked" (fun () ->
      let environment, _, left, right, edit, _ = siblings () in
      let edits = [left, edit left; right, edit right] in
      let ready = Atomic.make 0 in
      let domains = List.map (fun (path, edit) -> Domain.spawn (fun () ->
          Atomic.incr ready;
          while Atomic.get ready < 2 do Domain.cpu_relax () done;
          let token = Filename.basename path in
          Research_apply.apply environment ~token ~key:token edit)) edits in
      let receipts = List.map Domain.join domains in
      List.iter (fun receipt ->
          check_eq "each application is published" ~show:Fun.id "applied" (J.field "status" J.as_string receipt)) receipts;
      check_eq "the first to take the lock publishes as prepared, the second on a recheck" ~show:Fun.id "false true"
        (String.concat " " (List.sort String.compare (List.map (fun receipt ->
             string_of_bool (J.member_opt "refreshed" receipt = Some (J.Bool true))) receipts)));
      List.iter (fun (path, (edit : Research_edits.edit)) ->
          check_eq "each checked text is written" ~show:Fun.id edit.after (In_channel.with_open_bin path In_channel.input_all))
        edits);
  run "applications waiting for the commit lock take it in arrival order" (fun () ->
      let _, workspace = workspace () in
      let holding = Atomic.make false and release = Atomic.make false in
      let holder = Domain.spawn (fun () ->
          Research_commit.with_application workspace ~key:"held" ~token:"t" (fun () ->
              Atomic.set holding true;
              while not (Atomic.get release) do Unix.sleepf 0.005 done)) in
      while not (Atomic.get holding) do Unix.sleepf 0.005 done;
      let order = Mutex.create () and served = ref [] in
      (* A waiter polls only once its ticket is queued, so each is spawned
         once the one before has polled. *)
      let waiter name =
        let queued = Atomic.make false in
        let domain = Domain.spawn (fun () ->
            Research_commit.with_application ~poll:(fun () -> Atomic.set queued true) workspace ~key:name ~token:name
              (fun () -> Mutex.protect order (fun () -> served := name :: !served))) in
        while not (Atomic.get queued) do Unix.sleepf 0.001 done;
        domain in
      let waiters = List.map waiter ["first"; "second"; "third"] in
      Atomic.set release true;
      Domain.join holder;
      List.iter Domain.join waiters;
      check_eq "the waiters are served in the order they arrived" ~show:(String.concat ",") ["first"; "second"; "third"]
        (List.rev !served));
  run "a batch whose recheck fails is refused before any destination changes" (fun () ->
      let root, _ = workspace () in
      let environment = Research_environment.create ~jobs:1 ~before_install:ignore
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let write name text =
        let path = Filename.concat root (name ^ ".grd") in
        Out_channel.with_open_bin path (fun channel -> output_string channel text);
        path in
      ignore (write "Lower" "theory Lower where\nlemma fact: shows ⊤ by (truth)\n");
      let members = List.map (fun name ->
          let before = "theory " ^ name ^ " where\nimport Lower\n" in
          write name before, before) ["Left"; "Right"] in
      let edits, _ = Research_edits.prepare ~publication:Research_edits.Batch_member environment ~dependants:true
          (List.map (fun (path, before) ->
               {Research_edits.uri = Workspace.uri_of_path path; version = None; base_digest = None; move_from = None;
                content = Research_edits.Text (before ^ "lemma again: shows ⊤ by (exact Lower.fact)\n")}) members) in
      check "the members share one dependency list"
        (match edits with [left; right] -> left.Research_edits.verdict.dependencies == right.Research_edits.verdict.dependencies | _ -> false);
      ignore (write "Lower" "theory Lower where\nlemma other: shows ⊤ by (truth)\n");
      check_eq "the recheck against the changed dependency refuses the batch" ~show:Fun.id "rejected"
        (match Research_apply.apply_batch environment ~token:"batch" ~key:"batch"
                 (List.mapi (fun index edit -> string_of_int index, edit) edits) with
         | _ -> "accepted"
         | exception Graded.Diagnostic.Rejected _ -> "rejected"
         | exception Tool_failure.Failed failure -> Tool_failure.Code.to_string failure.code);
      List.iter (fun (path, before) ->
          check_eq "neither destination is replaced" ~show:Fun.id before (In_channel.with_open_bin path In_channel.input_all))
        members;
      check "the refusal does not bind its key" (Option.is_none (Research_commit.recorded environment.workspace ~key:"batch")));
  run "a staged copy an interrupted application left is swept under the commit lock" (fun () ->
      let root, workspace = workspace () in
      let directory = Filename.concat root "Sub" in
      Unix.mkdir directory 0o755;
      let write path = Out_channel.with_open_bin path (fun channel -> output_string channel "text") in
      let leftover = Filename.concat directory ".graded-0a1b2c.tmp" and theory = Filename.concat directory "Kept.grd"
      and other = Filename.concat directory "notes.tmp" in
      List.iter write [leftover; theory; other];
      let swept = Research_commit.with_application workspace ~key:"sweep" ~token:"t" (fun () ->
          not (Sys.file_exists leftover)) in
      check "the application sweeps the staged copy before it runs" swept;
      check "the theory and an unrelated temporary file remain" (Sys.file_exists theory && Sys.file_exists other);
      write leftover;
      check_eq "a sweep removes the staged copy alone" ~show:string_of_int 1
        (Research_commit.with_application workspace ~key:"sweep" ~token:"t" (fun () -> Research_commit.sweep workspace)));
  run "waiting for the commit lock polls, so a stopped wait changes nothing" (fun () ->
      let _, workspace = workspace () in
      let holding = Atomic.make false and release = Atomic.make false in
      let holder = Domain.spawn (fun () ->
          Research_commit.with_application workspace ~key:"held" ~token:"t" (fun () ->
              Atomic.set holding true;
              while not (Atomic.get release) do Unix.sleepf 0.005 done)) in
      while not (Atomic.get holding) do Unix.sleepf 0.005 done;
      let polls = ref 0 and ran = ref false in
      let poll () = incr polls; if !polls = 5 then raise Graded.Search_control.Cancelled in
      let stopped = match Research_commit.with_application ~poll workspace ~key:"waiting" ~token:"u" (fun () -> ran := true) with
        | () -> false
        | exception Graded.Search_control.Cancelled -> true in
      Atomic.set release true;
      Domain.join holder;
      check "the wait is stopped by its poll without running the application" (stopped && not !ran);
      Research_commit.with_application workspace ~key:"waiting" ~token:"u" (fun () -> ran := true);
      check "the lock is taken once its holder finishes" !ran);
  run "verifying observed dependencies reads only the files whose stamps changed" (fun () ->
      let root, workspace = workspace () in
      let path name = Filename.concat root (name ^ ".grd") in
      let write name text = Out_channel.with_open_bin (path name) (fun channel -> output_string channel text) in
      let names = ["Alpha"; "Beta"; "Gamma"] in
      List.iter (fun name -> write name ("theory " ^ name ^ " where\n")) names;
      (* A stamp is trusted only once its file's change time has settled. *)
      Unix.sleepf (Research_observation.settle_seconds +. 0.2);
      let observations = List.map (fun name -> snd (Research_observation.read workspace (Graded.Theory_name.of_string name)))
          ("Absent" :: names) in
      let reads = ref [] in
      let read name =
        reads := Graded.Theory_name.to_string name :: !reads;
        Result.map Graded.Source.text (Workspace.read workspace name) in
      let verify observations =
        reads := [];
        let verified = Research_observation.verify ~read workspace observations in
        verified, List.rev !reads in
      let show = String.concat "," in
      let verified, read = verify observations in
      check_eq "settled, unchanged files and a still absent theory are not read" ~show [] read;
      let stamp = Unix.stat (path "Beta") in
      write "Beta" "theory Beta where\n";
      Unix.utimes (path "Beta") stamp.st_atime stamp.st_mtime;
      let verified, read = verify verified in
      check_eq "a rewritten file is read, though its text and modification time are restored" ~show ["Beta"] read;
      let verified, read = verify verified in
      check_eq "a verified file still settling is read again, and no other" ~show ["Beta"] read;
      let stamp = Unix.stat (path "Gamma") in
      write "Gamma" "theory Gamma wherE\n";
      Unix.utimes (path "Gamma") stamp.st_atime stamp.st_mtime;
      let refusal = match Research_observation.verify workspace verified with
        | _ -> "accepted"
        | exception Tool_failure.Failed failure -> Tool_failure.Code.to_string failure.code ^ ": " ^ failure.error in
      check_eq "a same-size change with its modification time restored is refused" ~show:Fun.id
        "commit.dependency_changed: dependency changed since preparation: Gamma" refusal;
      write "Gamma" "theory Gamma where\n";
      write "Absent" "theory Absent where\n";
      check_eq "a theory appearing since is refused" ~show:Tool_failure.Code.to_string Commit_dependency_changed
        (match Research_observation.verify workspace verified with
         | _ -> Tool_failure.Code.Diagnostic "accepted"
         | exception Tool_failure.Failed failure -> failure.code));
  run "an importer index survives a theory renamed while it is read" (fun () ->
      let root, _ = workspace () in
      let moving = Filename.concat root "Moving.grd" and moved = Filename.concat root "Moved.grd" in
      Out_channel.with_open_bin moving (fun channel ->
          output_string channel ("theory Moving where\nimport Base\n" ^ String.make 100_000 ' '));
      (* The walk polls for the root and each entry; the tenth poll comes
         while the theory's hundred thousand bytes are read. *)
      let polls = ref 0 in
      let poll () = incr polls; if !polls = 10 then Sys.rename moving moved in
      let cache = Research_dependants.create () in
      let importers = Research_dependants.importers (Research_dependants.index ~poll cache ~roots:[root, fun _ -> true])
          [Graded.Theory_name.of_string "Base"] in
      check_eq "the scan starts again and finds the renamed theory" ~show:(String.concat ",") ["Moved"]
        (List.map Graded.Theory_name.to_string importers));
  run "an importer index refuses as retryable a theory renamed over on every pass" (fun () ->
      let root, _ = workspace () in
      let path = Filename.concat root "Replaced.grd" and staged = Filename.concat root ".staged" in
      let text = "theory Replaced where\nimport Base\n" ^ String.make 100_000 ' ' in
      let write () = Out_channel.with_open_bin staged (fun channel -> output_string channel text); Sys.rename staged path in
      write ();
      let failure = match Research_dependants.index ~poll:write (Research_dependants.create ()) ~roots:[root, fun _ -> true] with
        | _ -> None
        | exception Tool_failure.Failed failure -> Some failure in
      check "the persistently replaced theory refuses the scan with commit.import_index, retryably"
        (match failure with Some {code = Commit_import_index; retryable = true; _} -> true | _ -> false);
      let cache = Research_dependants.create () in
      let index = Research_dependants.index cache ~roots:[root, fun _ -> true] in
      Sys.remove path;
      let failure = match Research_dependants.find cache index [Graded.Theory_name.of_string "Base"] with
        | _ -> None
        | exception Tool_failure.Failed failure -> Some failure in
      check "a theory removed before its commands are read refuses retryably"
        (match failure with Some {code = Commit_import_index; retryable = true; _} -> true | _ -> false);
      check_eq "and a fresh scan leaves it out" ~show:(String.concat ",") []
        (List.map Graded.Theory_name.to_string
           (Research_dependants.closure (Research_dependants.index cache ~roots:[root, fun _ -> true]) [Graded.Theory_name.of_string "Base"])));
  (* A move from [Old] to [New], and a batch editing [Left] and [Right],
     each importing [Lower], whose installation of the second file fails. *)
  let interrupted () =
    let root, _ = workspace () in
    let calls = ref 0 in
    let before_install _ = incr calls; if !calls = 2 then raise (Sys_error "injected second installation failure") in
    let environment = Research_environment.create ~jobs:1 ~before_install
        ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
    let write name text =
      let path = Filename.concat root (name ^ ".grd") in
      Out_channel.with_open_bin path (fun channel -> output_string channel text);
      path in
    ignore (write "Lower" "theory Lower where\nlemma fact: shows ⊤ by (truth)\n");
    let importing name = "theory " ^ name ^ " where\nimport Lower\nlemma again: shows ⊤ by (truth)\n" in
    let change_lower () =
      ignore (write "Lower" "theory Lower where\nlemma fact: shows ⊤ by (truth)\nlemma other: shows ⊤ by (truth)\n") in
    let code f = match ignore (f ()) with
      | () -> Tool_failure.Code.Diagnostic "accepted"
      | exception Tool_failure.Failed failure -> failure.code in
    environment, root, write, importing, change_lower, code in
  run "a partly applied move resumes once a dependency it no longer needs to guard changes" (fun () ->
      let environment, root, write, importing, change_lower, code = interrupted () in
      let source = write "Old" (importing "Old") and destination = Filename.concat root "New.grd" in
      let edit = match Research_edits.prepare environment ~dependants:true
                         [{Research_edits.uri = Workspace.uri_of_path destination; version = None; base_digest = None;
                           move_from = Some {Research_edits.uri = Workspace.uri_of_path source;
                                             base_digest = Workspace.digest (importing "Old")};
                           content = Research_edits.Text (importing "New")}] with
        | [edit], _ -> edit
        | _ -> failwith "expected one prepared move" in
      check "the move's check rests on the theory both texts import"
        (List.exists (fun observation -> Graded.Theory_name.to_string (Research_observation.theory observation) = "Lower")
           edit.verdict.dependencies);
      check "the source removal fails after installing the destination"
        (match Research_apply.apply environment ~token:"move" ~key:"move" edit with
         | _ -> false
         | exception Sys_error message -> message = "injected second installation failure");
      change_lower ();
      check_eq "a partly applied token is not refreshed" ~show:Tool_failure.Code.to_string Commit_applied
        (code (fun () -> Research_edits.refresh environment ~dependants:true [edit]));
      check_eq "applying it again resumes it" ~show:Fun.id "applied"
        (J.field "status" J.as_string (Research_apply.apply environment ~token:"move" ~key:"move" edit));
      check "the source is removed" (not (Sys.file_exists source));
      check_eq "the destination is installed" ~show:Fun.id (importing "New")
        (In_channel.with_open_bin destination In_channel.input_all));
  run "a partly applied batch resumes its remaining members once a shared dependency changes" (fun () ->
      let environment, _, write, importing, change_lower, _ = interrupted () in
      let members = List.map (fun name -> name, write name ("theory " ^ name ^ " where\nimport Lower\n")) ["Left"; "Right"] in
      let edits, _ = Research_edits.prepare ~publication:Research_edits.Batch_member environment ~dependants:true
          (List.map (fun (name, path) ->
               {Research_edits.uri = Workspace.uri_of_path path; version = None; base_digest = None; move_from = None;
                content = Research_edits.Text (importing name)}) members) in
      let children = List.mapi (fun index edit -> string_of_int index, edit) edits in
      let statuses = match Research_apply.apply_batch environment ~token:"batch" ~key:"batch" children with
        | _ -> []
        | exception Tool_failure.Failed {code = Commit_refused; errors; _} ->
            List.map (J.field "status" J.as_string) errors in
      check_eq "the second member is refused" ~show:(String.concat ",") ["applied"; "refused"] statuses;
      change_lower ();
      let receipt = Research_apply.apply_batch environment ~token:"batch" ~key:"batch" children in
      check_eq "applying the batch again completes it" ~show:Fun.id "applied" (J.field "status" J.as_string receipt);
      List.iter (fun (name, path) ->
          check_eq "each member is installed" ~show:Fun.id (importing name) (In_channel.with_open_bin path In_channel.input_all))
        members);
  run "a theory read only for a diagnostic's suggestion is not a dependency" (fun () ->
      let root, _ = workspace () in
      let environment = Research_environment.create ~jobs:1 ~before_install:ignore
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let write name text =
        let path = Filename.concat root (name ^ ".grd") in
        Out_channel.with_open_bin path (fun channel -> output_string channel text);
        path in
      ignore (write "Lib" "theory Lib where\ndef beacon_light : prop → prop where beacon_light p = p\n");
      ignore (Research_environment.load_imports environment [Graded.Theory_name.of_string "Lib"]);
      let path = write "Root" "theory Root where\n" in
      (* [beacon_light] is a variable here; the warning names Lib, which the
         check reads to see that it is available. *)
      let edit = match Research_edits.prepare environment ~dependants:true
                         [{Research_edits.uri = Workspace.uri_of_path path; version = None; base_digest = None; move_from = None;
                           content = Research_edits.Text "theory Root where\nlemma general: shows beacon_light p = beacon_light p by (intro; refl)\n"}] with
        | [edit], _ -> edit
        | _ -> failwith "expected one prepared edit" in
      check "the edit checks completely" edit.verdict.complete;
      check "the suggested theory is not among the dependencies"
        (not (List.exists (fun observation -> Graded.Theory_name.to_string (Research_observation.theory observation) = "Lib")
                edit.verdict.dependencies));
      ignore (write "Lib" "theory Lib where\ndef beacon_light : prop → prop where beacon_light p = p\nlemma more: shows ⊤ by (truth)\n");
      check_eq "changing it leaves the edit appliable" ~show:Fun.id "applied"
        (J.field "status" J.as_string (Research_apply.apply environment ~token:"root" ~key:"root" edit)));
  (* Checking an edited theory past its failures takes as long as checking
     what its first failure hid, after the load has ended; progress must
     say so, rather than show every theory checked and nothing under way. *)
  run "checking past every error is reported as surveying each failed theory" (fun () ->
      let root, _ = workspace () in
      let write name text =
        let path = Filename.concat root (name ^ ".grd") in
        Out_channel.with_open_bin path (fun channel -> output_string channel text);
        path in
      let passing = write "Passing" "/// Proves.\ntheory Passing where\n/// True.\nlemma fine: shows ⊤ by (truth)\n" in
      let failing name = write name (Printf.sprintf "/// Fails.\ntheory %s where\n" name) in
      let failing_text name = Printf.sprintf
          "/// Fails twice.\ntheory %s where\nimport Passing\n/// Unprovable.\nlemma first: shows ⊥ by (truth)\n\
           /// True.\nlemma between: shows ⊤ by (truth)\n/// Unprovable too.\nlemma second: shows ⊥ by (truth)\n" name in
      let left = failing "Left" and right = failing "Right" in
      let environment = Research_environment.create ~jobs:2 ~before_install:ignore
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let edit path text = {Research_edits.uri = Workspace.uri_of_path path; version = None; base_digest = None;
                            move_from = None; content = Research_edits.Text text} in
      let progress = Research_progress.create () and lock = Mutex.create () in
      let surveying = ref [] and during = ref [] in
      let activity (event : Graded.Theory_loader.activity) =
        Research_progress.record progress event;
        match[@warning "-4"] event with
        | Surveying (theory, _, Some _) ->
            let snapshot = Research_progress.json progress in
            Mutex.protect lock (fun () ->
                surveying := Graded.Theory_name.to_string theory :: !surveying;
                during := snapshot :: !during)
        | _ -> () in
      let refusal = Research_environment.with_callbacks ~cancelled:(fun () -> false) ~activity (fun () ->
          match Research_edits.prepare ~every_error:true environment ~dependants:false
                  [edit passing "/// Proves.\ntheory Passing where\n/// True.\nlemma fine: shows ⊤ by (truth)\n\
                                 /// True again.\nlemma again: shows ⊤ by (truth)\n";
                   edit left (failing_text "Left"); edit right (failing_text "Right")] with
          | _ -> failwith "the failing edits were prepared"
          | exception Tool_failure.Failed failure -> failure) in
      check_eq "the edits are refused with every error" ~show:Tool_failure.Code.to_string Commit_errors refusal.code;
      (* Each theory's two failures say the same, so each is told once with
         its count and the place of the other. *)
      check "each theory's second failure, hidden by its first, is found"
        (contains refusal.error "Left" && contains refusal.error "Right"
         && List.length (List.filter (fun line -> String.starts_with ~prefix:"- " line)
                           (String.split_on_char '\n' refusal.error)) = 2
         && contains refusal.error "(and 1 more with the same message: ");
      check_eq "each is counted twice, with the other place" ~show:(String.concat "; ") ["2, 1"; "2, 1"]
        (List.map (fun entry ->
             Printf.sprintf "%d, %d" (J.as_integer (J.member "count" entry))
               (List.length (J.elements Fun.id (J.member "alsoAt" entry)))) refusal.errors);
      check_eq "both failed theories are surveyed" ~show:(String.concat ", ") ["Left"; "Right"]
        (List.sort_uniq String.compare !surveying);
      let field name json = J.member_opt name json in
      check "while a survey runs, progress says so and names the theory, its line and the failures"
        (List.for_all (fun json ->
             field "activity" json = Some (J.String "surveying")
             && field "closureTheories" json = Some (J.integer 3)
             && field "checkedTheories" json = Some (J.integer 1)
             && (match field "failedTheories" json with
                 | Some failed -> List.sort String.compare (J.elements J.as_string failed) = ["Left"; "Right"]
                 | None -> false)
             && List.exists (fun theory ->
                 J.member "state" theory = J.String "surveying" && Option.is_some (field "line" theory))
               (J.elements Fun.id (J.member "theories" json))) !during
         && !during <> []);
      check "once every survey has ended, nothing is under way"
        (J.member "theories" (Research_progress.json progress) = J.Array []));
  (* An edit that breaks many importers in one way says it once. *)
  run "importers broken with one message are named together" (fun () ->
      let root, _ = workspace () in
      let write name text =
        let path = Filename.concat root (name ^ ".grd") in
        Out_channel.with_open_bin path (fun channel -> output_string channel text);
        path in
      let environment = Research_environment.create ~jobs:2 ~before_install:ignore
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let library = write "Lib" "theory Lib where\ndef beacon : prop \u{2192} prop where beacon p = p\n" in
      let user name = Printf.sprintf "theory %s where\nimport Lib\nlemma used: shows Lib.beacon \u{22A4} = Lib.beacon \u{22A4} by auto\n" name in
      let users = List.map (fun name -> name, write name (user name)) ["First"; "Second"; "Third"] in
      ignore (Research_environment.load_imports environment
                (List.map (fun (name, _) -> Graded.Theory_name.of_string name) users));
      let failure = match Research_edits.prepare environment ~dependants:true
                            [{Research_edits.uri = Workspace.uri_of_path library; version = None; base_digest = None;
                              move_from = None; content = Research_edits.Text "theory Lib where\n"}] with
        | _ -> failwith "the breaking edit was prepared"
        | exception Tool_failure.Failed failure -> failure in
      check_eq "the edit is refused for breaking its importers" ~show:Tool_failure.Code.to_string Commit_breaks failure.code;
      check ("the three importers are one line: " ^ failure.error)
        (contains failure.error "and 2 other theories with the same message ("
         && List.length (List.filter (fun line -> String.starts_with ~prefix:"- " line)
                           (String.split_on_char '\n' failure.error)) <= 1));
  (* The theories beneath one failed import are each refused with the
     import's failure, which is the same text for each. *)
  run "files blocked beneath one failed import share its failure" (fun () ->
      let root, _ = workspace () in
      let write name text =
        let path = Filename.concat root (name ^ ".grd") in
        Out_channel.with_open_bin path (fun channel -> output_string channel text);
        path in
      let environment = Research_environment.create ~jobs:2 ~before_install:ignore
          ~build:"test" ~workspace:(Graded_editor.Workspace.create root) (Graded.Foundation.create (Graded.Bootstrap.create ())) in
      let edit path text = {Research_edits.uri = Workspace.uri_of_path path; version = None; base_digest = None;
                            move_from = None; content = Research_edits.Text text} in
      let broken = write "Broken" "/// Fails.\ntheory Broken where\n" in
      let above name = write name (Printf.sprintf "/// Imports.\ntheory %s where\nimport Broken\n" name) in
      let first = above "First" and second = above "Second" in
      let refusal = match Research_edits.prepare ~every_error:true environment ~dependants:false
                            [edit broken "/// Fails.\ntheory Broken where\n/// Unprovable.\nlemma bad: shows ⊥ by (truth)\n";
                             edit first "/// Imports.\ntheory First where\nimport Broken\n";
                             edit second "/// Imports.\ntheory Second where\nimport Broken\n"] with
        | _ -> failwith "the failing edits were prepared"
        | exception Tool_failure.Failed failure -> failure in
      check_eq "the edits are refused with every error" ~show:Tool_failure.Code.to_string Commit_errors refusal.code;
      check "the failure tells each diagnostic once, in errors, not again beside them" (refusal.diagnostic = None);
      let blocked = List.filter (fun entry -> J.member "status" entry = J.String "blocked") refusal.errors in
      check_eq "the two blocked files are one entry" ~show:string_of_int 1 (List.length blocked);
      (match blocked with
       | [entry] ->
           check_eq "counted twice" ~show:string_of_int 2 (J.as_integer (J.member "count" entry));
           check_eq "the files are named together"
             ~show:(String.concat ", ") ["First"; "Second"]
             (List.sort String.compare
                (J.as_string (J.member "theory" entry) :: List.map J.as_string (J.elements Fun.id (J.member "alsoTheories" entry))))
       | _ -> ());
      check "the text names both beside one failure"
        (contains refusal.error "- First, Second, blocked beneath a failed import:"
         || contains refusal.error "- Second, First, blocked beneath a failed import:"));
  run "a library's session reads the theories of its requirements and changes only its own" (fun () ->
      let shelf = temporary_directory "graded-libraries-" in
      let library directory manifest theories =
        let root = Filename.concat shelf directory in
        Unix.mkdir root 0o700;
        Out_channel.with_open_bin (Filename.concat root Library.manifest_file) (fun channel -> output_string channel manifest);
        List.iter (fun (theory, text) ->
            let path = Filename.concat root (Workspace.file (Graded.Theory_name.of_string theory)) in
            ignore (Workspace.create_parents (Workspace.create root) path);
            Out_channel.with_open_bin path (fun channel -> output_string channel text)) theories;
        root in
      let core = library "core" {|{"name": "core", "namespaces": ["Sets"]}|} ["Sets.Basic", "theory Sets.Basic where\n"] in
      let sail = library "sail" {|{"name": "sail", "requires": ["core"], "namespaces": ["Language.Sail"]}|}
          ["Language.Sail.Basic", "theory Language.Sail.Basic where\nimport Sets.Basic\n"] in
      let model = library "model" {|{"name": "model", "requires": ["sail"], "namespaces": ["Model"]}|}
          ["Model.Model", "theory Model.Model where\nimport Model.Spec public\n"; "Model.Spec", "theory Model.Spec where\n"] in
      let libraries = match Library.resolve ~search:[shelf] model with Ok libraries -> libraries | Error message -> failwith message in
      let workspace = Library.workspace libraries in
      let base = Graded.Foundation.create (Graded.Bootstrap.create ()) in
      let authority = Graded.Theory_loader.authority ~source_exists:(Workspace.readable workspace)
          ~admit:(Library.admits libraries) base in
      let environment = Research_environment.create ~jobs:1 ~authority ~before_install:ignore ~build:"test" ~workspace base in
      let spec = Filename.concat model "Model/Spec.grd" in
      let prepare path text = Research_edits.prepare environment ~dependants:false
          [{uri = Workspace.uri_of_path path; version = None; base_digest = None; move_from = None; content = Research_edits.Text text}] in
      let refusal outcome = match outcome () with
        | _ -> failwith "the edit was prepared"
        | exception Tool_failure.Failed failure -> failure in
      (match prepare spec "theory Model.Spec where\n\nimport Language.Sail.Basic\n" with
       | [edit], _ -> check "a theory importing a requirement's theory, read from its root, checks" edit.verdict.complete
       | _ -> failwith "expected one prepared edit");
      (match prepare spec "theory Model.Spec where\n\nimport Sets.Basic\n" with
       | _ -> check "an import from a library not required is refused" false
       | exception Graded.Diagnostic.Rejected diagnostic ->
           check_eq "an import from a library not required is refused at the import" ~show:Fun.id "import.boundary"
             (Graded.Diagnostic.code_name diagnostic.code);
           check ("the refusal says which requirement to add: " ^ diagnostic.message)
             (contains diagnostic.message "add \"core\" to the requirements"));
      let foreign = refusal (fun () -> prepare (Filename.concat sail "Language/Sail/Basic.grd") "theory Language.Sail.Basic where\n") in
      check_eq "an edit in a requirement's root is refused" ~show:Tool_failure.Code.to_string Commit_read_only foreign.code;
      check ("the refusal names the library and its root: " ^ foreign.error)
        (contains foreign.error "belongs to the library sail" && contains foreign.error sail);
      let unexported = refusal (fun () -> prepare (Filename.concat model "Model/Extra.grd") "theory Model.Extra where\n") in
      check_eq "the library's own directories keep complete owners" ~show:Tool_failure.Code.to_string Commit_structure
        unexported.code;
      check ("the refusal names the owner's missing export: " ^ unexported.error)
        (contains unexported.error "Model.Model: missing public import Model.Extra");
      let created = refusal (fun () -> prepare (Filename.concat core "Sets/Extra.grd") "theory Sets.Extra where\n") in
      check_eq "a new theory in a requirement's namespace is refused" ~show:Tool_failure.Code.to_string Commit_read_only created.code;
      check "the requirements' files are unchanged"
        (In_channel.with_open_bin (Filename.concat sail "Language/Sail/Basic.grd") In_channel.input_all
         = "theory Language.Sail.Basic where\nimport Sets.Basic\n" && not (Sys.file_exists (Filename.concat core "Sets/Extra.grd"))));
  run "a batch moves theories unchanged into a library it creates, checked whole" (fun () ->
      let shelf = temporary_directory "graded-move-" in
      let math = Filename.concat shelf "math" and sail = Filename.concat shelf "sail" in
      let write path text =
        ignore (Workspace.create_parents (Workspace.create shelf) path);
        Out_channel.with_open_bin path (fun channel -> output_string channel text) in
      let theory root name = Filename.concat root (Workspace.file (Graded.Theory_name.of_string name)) in
      Unix.mkdir math 0o700;
      write (Filename.concat math Library.manifest_file) {|{"name": "math", "namespaces": ["Language", "Prelude"]}|};
      let umbrella = "theory Language.Language where\n\nimport Language.Other public\nimport Language.Sail.Sail public\n" in
      List.iter (fun (name, text) -> write (theory math name) text)
        ["Prelude.Prelude", "theory Prelude.Prelude where\n";
         "Language.Language", umbrella;
         "Language.Other", "theory Language.Other where\n";
         "Language.Sail.Sail", "theory Language.Sail.Sail where\n\nimport Language.Sail.Basic public\n";
         "Language.Sail.Basic", "theory Language.Sail.Basic where\n\nimport Language.Other\n"];
      let session writable =
        let libraries = match Library.span ~search:[shelf] ~writable math with
          | Ok libraries -> libraries | Error message -> failwith message in
        let workspace = Library.workspace libraries in
        let base = Graded.Foundation.create (Graded.Bootstrap.create ()) in
        let authority = Graded.Theory_loader.authority ~source_exists:(Workspace.readable workspace)
            ~admit:(Library.admits libraries) base in
        libraries, Research_environment.create ~jobs:1 ~authority ~before_install:ignore ~libraries ~build:"test" ~workspace base in
      let digest path = Workspace.digest (In_channel.with_open_bin path In_channel.input_all) in
      let file ?move_from path content =
        {Research_edits.uri = Workspace.uri_of_path path; version = None; base_digest = None; move_from; content} in
      let manifest text = file (Filename.concat sail Library.manifest_file) (Research_edits.Text text) in
      let relocate name = file (theory sail name) Research_edits.Relocate
          ~move_from:{Research_edits.uri = Workspace.uri_of_path (theory math name); base_digest = digest (theory math name)} in
      let sail_manifest = {|{"name": "sail", "requires": ["math"], "namespaces": ["Language.Sail"]}|} in
      let unwired = file (theory math "Language.Language") (Research_edits.Text "theory Language.Language where\n\nimport Language.Other public\n") in
      let refused environment files = match Research_edits.prepare ~publication:Research_edits.Batch_member environment ~dependants:true files with
        | _ -> failwith "the batch was prepared"
        | exception Tool_failure.Failed failure -> failure in
      let _, closed = session [] in
      let unnamed = refused closed [manifest sail_manifest; relocate "Language.Sail.Basic"; relocate "Language.Sail.Sail"; unwired] in
      check ("a library the session does not name writable is not created: " ^ unnamed.error)
        (unnamed.code = Commit_structure && contains unnamed.error "sail");
      let libraries, environment = session ["sail"] in
      let partial = refused environment [manifest sail_manifest; relocate "Language.Sail.Basic"; unwired] in
      check_eq "a batch leaving a theory beneath the root of a library that no longer owns it is refused"
        ~show:Tool_failure.Code.to_string Commit_structure partial.code;
      check ("the refusal names the theory left behind: " ^ partial.error)
        (contains partial.error "Language.Sail.Sail: the library sail owns it");
      let unmanifested = refused environment [relocate "Language.Sail.Basic"; relocate "Language.Sail.Sail"; unwired] in
      check ("a move without the manifest that gives the theory another library is refused: " ^ unmanifested.error)
        (contains unmanifested.error "outside the root of this library");
      let built_on = refused environment [manifest sail_manifest; relocate "Language.Sail.Basic"; relocate "Language.Sail.Sail";
                                          file (theory math "Language.Other") (Research_edits.Text "theory Language.Other where\n\nimport Language.Sail.Basic\n");
                                          unwired] in
      check ("an import the libraries no longer admit is refused: " ^ built_on.error)
        (built_on.code = Commit_structure && contains built_on.error "which is built on math");
      let moved = Workspace.digest (In_channel.with_open_bin (theory math "Language.Sail.Basic") In_channel.input_all) in
      let edits, _ = match Research_edits.prepare ~publication:Research_edits.Batch_member environment ~dependants:true
                             [manifest sail_manifest; relocate "Language.Sail.Basic"; relocate "Language.Sail.Sail"; unwired] with
        | prepared -> prepared
        | exception Tool_failure.Failed failure -> failwith ("the move was refused: " ^ failure.error) in
      check_eq "each member is of its kind" ~show:(String.concat ", ")
        ["manifest"; "relocation"; "relocation"; "theory"]
        (List.map (fun (edit : Research_edits.edit) -> match edit.kind with
             | Manifest -> "manifest" | Relocation -> "relocation" | Theory_file -> "theory") edits);
      check "every member is appliable" (List.for_all (fun (edit : Research_edits.edit) -> edit.verdict.complete) edits);
      let receipt = Research_apply.apply_batch environment ~token:"move" ~key:"move"
          (List.mapi (fun index edit -> string_of_int index, edit) edits) in
      check "the manifest is written" (Sys.file_exists (Filename.concat sail Library.manifest_file));
      check_eq "the directory the moves emptied in the old library is removed" ~show:(String.concat ",")
        [Workspace.uri_of_path (Filename.concat math "Language/Sail")]
        (J.field "removedDirectories" (J.elements J.as_string) receipt);
      check "the old library keeps its other theories' directory"
        (Sys.file_exists (theory math "Language.Other"));
      check "the moved theories leave the old root"
        (not (Sys.file_exists (theory math "Language.Sail.Basic")) && not (Sys.file_exists (theory math "Language.Sail.Sail")));
      check_eq "a moved theory keeps its text" ~show:Fun.id moved (digest (theory sail "Language.Sail.Basic"));
      check_eq "the session's libraries are those the batch made" ~show:(Option.value ~default:"none") (Some "sail")
        (Option.map (fun (manifest : Library.manifest) -> manifest.name)
           (Library.owner libraries (Graded.Theory_name.of_string "Language.Sail.Basic")));
      check "the session reads a moved theory from its new root"
        (Workspace.path (Library.workspace libraries) (Graded.Theory_name.of_string "Language.Sail.Basic")
         = Ok (theory sail "Language.Sail.Basic"));
      check "the moved library passes the whole audit"
        ((Library_wiring.audit ~search:[shelf] sail).errors = []));
  finish ()
