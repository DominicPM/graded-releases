(** Engines default to the proof cache, batch commands to source checking, and cold mode dominates. *)
open Check

(* The child of the interrupt test: [Runtime_options.main] around a run that
   registers an exit handler and interrupts itself. *)
let () =
  if Array.length Sys.argv = 3 && Sys.argv.(1) = "interrupt-child" then (
    helper ();
    let marker = Sys.argv.(2) in
    Runtime_options.main ~program:"interrupted" ~workload:Solving ~usage:"interrupted" (fun () ->
        at_exit (fun () -> Out_channel.with_open_bin marker (fun channel -> output_string channel "flushed"));
        Unix.kill (Unix.getpid ()) Sys.sigint;
        Unix.sleepf 10.;
        0))

let parse ?(research = false) arguments =
  Runtime_options.parse ~research ~argv:(Array.of_list ("options" :: arguments)) ~usage:"options" () |> fst

(* The store's secret lives under the state directory: keep it out of the real one. *)
let () = Unix.putenv "XDG_STATE_HOME" (temporary_directory "graded-options-state-")

let refused arguments = try ignore (parse arguments); false with Runtime_options.Usage _ -> true

type descriptor = {mutable fd : Unix.file_descr; mutable owned : bool}
let report setup =
  let path = Filename.concat (temporary_directory "graded-options-report-") "report" in
  let saved = {fd = Unix.stderr; owned = false} and output = {fd = Unix.stderr; owned = false} in
  let finally () =
    if saved.owned then (flush stderr; Unix.dup2 saved.fd Unix.stderr; Unix.close saved.fd; saved.owned <- false);
    if output.owned then (Unix.close output.fd; output.owned <- false) in
  let run () =
    saved.fd <- Unix.dup Unix.stderr; saved.owned <- true;
    output.fd <- Unix.openfile path [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC] 0o600; output.owned <- true;
    flush stderr; Unix.dup2 output.fd Unix.stderr;
    Runtime_options.report_artefacts setup in
  (match run () with value -> finally (); value | exception error -> finally (); raise error);
  In_channel.with_open_bin path In_channel.input_all

let fixture prefix files =
  let root = temporary_directory prefix in
  List.iter (fun (name, text) -> Out_channel.with_open_bin (Filename.concat root (name ^ ".grd"))
                (fun channel -> output_string channel text)) files;
  root, Filename.concat root "cache"

let cached ~root ~directory = Runtime_options.setup (parse ["--root"; root; "--artefacts"; "cache"; "--artefact-cache"; directory])
let close setup = Option.iter Graded.Theory_image.close setup.Runtime_options.theory_images

let () =
  (* First, while the collector is still as the process started. *)
  run "a solver collects as the process started, and a checker as the checker's settings say" (fun () ->
      let started = Gc.get () and saved = Sys.getenv_opt "OCAMLRUNPARAM" in
      let settings () =
        let spawned = Domain.join (Graded.Domain_budget.spawn (fun () -> (Gc.get ()).minor_heap_size)) in
        (Gc.get ()).minor_heap_size, (Gc.get ()).space_overhead, spawned in
      Unix.putenv "OCAMLRUNPARAM" "";
      Fun.protect ~finally:(fun () ->
          Unix.putenv "OCAMLRUNPARAM" (Option.value saved ~default:"");
          Gc.set started; Graded.Domain_budget.set_minor_heap started.minor_heap_size) (fun () ->
          Runtime_options.collect_for Checking;
          check "a checker has an 8M-word nursery, 2M words on each domain it spawns and an overhead of 60"
            (settings () = (8 * 1024 * 1024, 60, 2 * 1024 * 1024));
          Runtime_options.collect_for Solving;
          check "a solver has the nursery and overhead the process started with, on every domain"
            (settings () = (started.minor_heap_size, started.space_overhead, started.minor_heap_size));
          Unix.putenv "OCAMLRUNPARAM" "o=90";
          Runtime_options.collect_for Checking;
          check "an overhead that OCAMLRUNPARAM gives stands"
            ((Gc.get ()).space_overhead = started.space_overhead)));
  run "an unusable GRADED_CORES is a usage error, and linking the library never raises it" (fun () ->
      let saved = Sys.getenv_opt "GRADED_CORES" in
      Fun.protect ~finally:(fun () ->
          (* The environment cannot be unset: leave a setting that is valid, as the cores were read at load. *)
          Unix.putenv "GRADED_CORES" (Option.value saved ~default:"1")) (fun () ->
          check "the cores are a positive count whatever the setting at load" (Graded.Domain_budget.cores >= 1);
          List.iter (fun setting ->
              Unix.putenv "GRADED_CORES" setting;
              check ("GRADED_CORES=" ^ setting ^ " is refused by the entry point's setup with the usage message")
                (match Runtime_options.tune_runtime ~workload:Checking () with
                 | () -> false
                 | exception Runtime_options.Usage reason -> String.starts_with ~prefix:"GRADED_CORES must be a positive integer" reason))
            [""; "0"; "-2"; "many"; "1.5"]));
  run "an audit reads command by command what its theories re-export, and nothing else" (fun () ->
      let root, _ = fixture "graded-options-reexports-"
          ["Top", "theory Top where\nimport Shown public\nimport Hidden\n";
           "Shown", "theory Shown where\nimport Deeper public\n";
           "Deeper", "theory Deeper where\nimport Hidden\n";
           "Hidden", "theory Hidden where\n"] in
      (* Read directly: a setup in another mode would disable images. *)
      let read name =
        let path = Filename.concat root (Graded.Theory_name.to_string name ^ ".grd") in
        Ok (Graded.Source.make ~uri:("file://" ^ path) ~version:1 (In_channel.with_open_bin path In_channel.input_all)) in
      check "the public re-export closure, from the headers alone"
        (List.sort compare (Runtime_options.reexported read [Graded.Theory_name.of_string "Top"])
         = ["Deeper"; "Shown"; "Top"]));
  (* First: any later setup in another mode disables images for the process. *)
  run "CLI and HTML reports count theories loaded from images and from source" (fun () ->
      let root, directory = fixture "graded-options-images-"
          ["Recorded", "theory Recorded where\nlemma pair: shows ⊤ ∧ ⊤ by (split; truth)\n";
           "Consumer", "theory Consumer where\nimport Recorded\nlemma again: shows ⊤ ∧ ⊤ by (rule Recorded.pair)\n"] in
      let consumer = Graded.Theory_name.of_string "Consumer" in
      let load setup =
        ignore (Graded.Theory_loader.shared_load ~jobs:1
            (Graded.Theory_loader.authority ?verifier:(Runtime_options.verifier setup) setup.base)
            ~read:setup.read consumer |> success) in
      let first = cached ~root ~directory in
      Fun.protect ~finally:(fun () -> close first) (fun () ->
          load first;
          let text = report first in
          check "a first load checks both theories from source and writes their images"
            (contains text "0 theories installed whole (0 failed), 0 with proofs from images, 0 partly, 2 from source"
             && contains text "2 misses" && contains text "2 images written"));
      let second = cached ~root ~directory in
      Fun.protect ~finally:(fun () -> close second) (fun () ->
          load second;
          let text = report second in
          check "a restarted command installs the import from its image and checks the root from source"
            (contains text "1 theories installed whole (0 failed), 0 with proofs from images, 0 partly, 1 from source"
             && contains text "2 hits" && contains text "0 obligations from images, 0 refused"
             && contains text "0 images written")));
  run "a process memory budget is explicit and can be disabled" (fun () ->
      check "fresh processes have no arbitrary major-heap cap"
        ((Graded.Runtime_memory.usage ()).limit_bytes = None);
      ignore (parse ["--memory-limit"; "4096"]);
      check "an explicit budget is installed"
        ((Graded.Runtime_memory.usage ()).limit_bytes = Some (4096 * 1024 * 1024));
      ignore (parse ["--memory-limit"; "0"]);
      check "zero disables a previously configured budget"
        ((Graded.Runtime_memory.usage ()).limit_bytes = None
         && not (Graded.Runtime_memory.pressured ()) && not (Graded.Runtime_memory.exhausted ()));
      check "a negative budget is a usage error" (refused ["--memory-limit"; "-1"]);
      check "a refused budget leaves the policy unchanged" ((Graded.Runtime_memory.usage ()).limit_bytes = None));
  run "batch commands default to source checking and long-lived engines to the proof cache" (fun () ->
      let options = parse [] in
      check "a batch command opens no store or verifier" (options.artefacts = `Off
          && Option.is_none (Runtime_options.setup options).theory_images);
      let project = temporary_directory "graded-options-project-" in
      Out_channel.with_open_bin (Filename.concat project "dune-project") (fun channel -> output_string channel "(lang dune 3.0)\n");
      let root = Filename.concat project "theories" in
      Unix.mkdir root 0o700;
      let engine = parse ~research:true ["--root"; root] in
      check "an engine uses the cache under the project's dune build directory"
        (engine.artefacts = `Cache
         && engine.artefact_cache = String.concat Filename.dir_sep [project; "_build"; "cache"; "graded"; "proofs"]
         && Graded.Theory_image.default_cache root = engine.artefact_cache
         && Graded.Theory_image.default_cache project = engine.artefact_cache);
      check "an explicit opt-out remains available to engines"
        ((parse ~research:true ["--root"; root; "--artefacts"; "off"]).artefacts = `Off);
      check "a batch command can select the cache explicitly"
        ((parse ["--root"; root; "--artefacts"; "cache"]).artefacts = `Cache);
      check "the superseded recording, compiled and replay modes and their bounds are refused"
        (refused ["--artefacts"; "record"] && refused ["--artefacts"; "compiled"] && refused ["--artefacts"; "replay"]
         && refused ["--artefact-jobs"; "1"] && refused ["--artefact-budget"; "512"]);
      check "unsupported modes are refused" (refused ["--artefacts"; "fast"]));

  run "an unavailable implicit cache leaves artefacts off while an explicit one fails" (fun () ->
      let project = temporary_directory "graded-options-unavailable-" in
      Out_channel.with_open_bin (Filename.concat project "dune-project") (fun channel -> output_string channel "(lang dune 3.0)\n");
      Out_channel.with_open_bin (Filename.concat project "_build") (fun channel -> output_string channel "not a directory");
      let setup = Runtime_options.setup (parse ~research:true ["--root"; project]) in
      check "the engine still starts, checking from source"
        (Option.is_none setup.theory_images && Option.is_none (Runtime_options.verifier setup)
         && Graded_wire.Json.member "mode" (Runtime_options.artefact_status setup) = Graded_wire.Json.String "off");
      check "an explicitly requested cache that cannot be opened is an error"
        (match Runtime_options.setup (parse ~research:true ["--root"; project; "--artefacts"; "cache"]) with
         | _ -> false | exception (Graded.Refusal.Refused _ | Sys_error _ | Unix.Unix_error _) -> true));

  run "a user's image secret is private, created once and then stable" (fun () ->
      let first = Graded.Theory_image.user_secret () in
      let path = List.fold_left Filename.concat (Sys.getenv "XDG_STATE_HOME") ["graded"; "theory-image-secret"] in
      check "the secret is private" ((Unix.lstat path).st_perm land 0o077 = 0);
      check "the secret has its length and is reused"
        (String.length first = 32 && String.equal first (Graded.Theory_image.user_secret ()));
      Unix.chmod path 0o644;
      refused_reporting "a secret others can read is refused" "theory-image-secret is not a private secret of this user"
        (fun () -> Graded.Theory_image.user_secret ());
      Unix.chmod path 0o600);

  run "cold commands never open a cache even when requested in either order" (fun () ->
      let directory = Filename.concat (temporary_directory "graded-options-") "unopened" in
      List.iter (fun arguments ->
          let options = parse arguments in
          check "cold is an unconditional override" (options.cold && options.artefacts = `Off);
          let setup = Runtime_options.setup options in
          check "cold setup has no verifier" (Option.is_none setup.theory_images && Option.is_none (Runtime_options.verifier setup));
          check "the persistent directory was never created" (not (Sys.file_exists directory)))
        [["--cold"; "--artefacts"; "verify"; "--artefact-cache"; directory];
         ["--artefacts"; "verify"; "--artefact-cache"; directory; "--cold"];
         ["--cold"; "--artefacts"; "cache"; "--artefact-cache"; directory];
         ["--artefacts"; "cache"; "--artefact-cache"; directory; "--cold"]];
      check "a long-lived shared engine refuses nominal cold reloads"
        (try ignore (parse ~research:true ["--cold"]); false with Runtime_options.Usage _ -> true));

  run "verification reads no image, checks from source and still writes images" (fun () ->
      let directory = Filename.concat (temporary_directory "graded-options-verify-") "cache" in
      let options = parse ["--artefacts"; "verify"; "--artefact-cache"; directory] in
      let setup = Runtime_options.setup options in
      let images = Option.get setup.theory_images in
      Fun.protect ~finally:(fun () -> Graded.Theory_image.close images) (fun () ->
          check "verification opens the store for writing only"
            (not (Graded.Theory_image.reads images) && Option.is_some (Runtime_options.verifier setup));
          check "the kernel admits no stored theorem for the rest of the process" (Graded.Kernel.Image.disabled ());
          check "the private directory is created only for opt-in" (Sys.file_exists directory);
          let module J = Graded_wire.Json in
          check "status reports the verify mode with every proof from source"
            (J.member "mode" (Runtime_options.artefact_status setup) = J.String "verify"
             && J.member "sourceProofsExecuted" (Runtime_options.artefact_status setup) = J.Bool true)));

  run "the cache installs one theory image provider in a private store" (fun () ->
      let directory = Filename.concat (temporary_directory "graded-options-cache-") "cache" in
      let setup = Runtime_options.setup (parse ["--artefacts"; "cache"; "--artefact-cache"; directory]) in
      let images = Option.get setup.theory_images in
      Fun.protect ~finally:(fun () -> Graded.Theory_image.close images) (fun () ->
          check "the cache installs a verifier" (Option.is_some (Runtime_options.verifier setup));
          let store = Filename.concat directory "images" in
          check "the image store is a directory closed to other users"
            (let stat = Unix.lstat store in stat.st_kind = Unix.S_DIR && stat.st_perm land 0o077 = 0);
          let module J = Graded_wire.Json in
          let status = Runtime_options.artefact_status setup in
          check "an unused cache claims no hits, writes or skipped proofs"
            (J.member "mode" status = J.String "cache"
             && J.member "sourceProofsExecuted" status = J.Bool true
             && J.member "hits" status = J.integer 0 && J.member "writes" status = J.integer 0
             && J.member "fromImage" status = J.integer 0)));

  run "GRADED_SIGNED_IMAGES=off trusts no builder and opens no shared store, whatever the configuration lists" (fun () ->
      (* A configuration directory that trusts a builder and names a shared store. *)
      let configuration = temporary_directory "graded-options-configuration-" in
      let listed = Filename.concat configuration "graded" in
      Unix.mkdir listed 0o700;
      let key = Filename.concat configuration "farm" in
      if Sys.command (Printf.sprintf "ssh-keygen -q -t ed25519 -N '' -C farm -f %s" (Filename.quote key)) <> 0 then
        failwith "ssh-keygen could not make a key";
      let builders = Filename.concat listed "trusted-builders" in
      Out_channel.with_open_bin builders (fun channel ->
          output_string channel (In_channel.with_open_bin (key ^ ".pub") In_channel.input_all));
      Unix.chmod builders 0o600;
      let shared = temporary_directory "graded-options-shared-" in
      Out_channel.with_open_bin (Filename.concat shared "graded-shared-images") (fun channel ->
          output_string channel "graded-shared-image-store 1\n");
      Out_channel.with_open_bin (Filename.concat listed "shared-images") (fun channel -> output_string channel (shared ^ "\n"));
      let saved = List.map (fun name -> name, Sys.getenv_opt name) ["XDG_CONFIG_HOME"; "GRADED_SIGNED_IMAGES"] in
      let restore () = List.iter (fun (name, value) -> Unix.putenv name (Option.value value ~default:"")) saved in
      Fun.protect ~finally:restore (fun () ->
          Unix.putenv "XDG_CONFIG_HOME" configuration;
          let status signed =
            Unix.putenv "GRADED_SIGNED_IMAGES" signed;
            let directory = Filename.concat (temporary_directory "graded-options-signed-") "cache" in
            let setup = Runtime_options.setup (parse ["--artefacts"; "cache"; "--artefact-cache"; directory]) in
            Fun.protect ~finally:(fun () -> close setup) (fun () ->
                let module J = Graded_wire.Json in
                let status = Runtime_options.artefact_status setup in
                J.member "trustedBuilders" status, J.member "sharedStores" status) in
          let module J = Graded_wire.Json in
          check "by default the configured builder is trusted and the configured store read"
            (status "" = (J.integer 1, J.Array [J.String shared]));
          check "with the switch, neither" (status "off" = (J.integer 0, J.Array []));
          Unix.putenv "GRADED_SIGNED_IMAGES" "off";
          List.iter (fun arguments ->
              let option = List.hd arguments in
              check (option ^ " is refused with the switch")
                (try ignore (parse arguments); false
                 with Runtime_options.Usage reason -> contains reason (option ^ " reads signed images, which GRADED_SIGNED_IMAGES=off forbids")))
            [["--shared-images"; shared]; ["--trusted-builder"; key ^ ".pub"]; ["--verify-images"]];
          Unix.putenv "GRADED_SIGNED_IMAGES" "no";
          check "a value other than off is refused" (refused [])));

  run "an interrupt unwinds to the exit handlers and exits 130" (fun () ->
      let marker = Filename.concat (temporary_directory "graded-options-interrupt-") "flushed" in
      (* The program is this one, re-run to interrupt itself: a process that
         has spawned domains cannot fork. *)
      let null = Unix.openfile "/dev/null" [Unix.O_RDWR] 0 in
      let pid = Unix.create_process_env Sys.executable_name [| Sys.executable_name; "interrupt-child"; marker |]
          (Array.append [| "GRADED_INTERRUPT_CHILD=1" |] (Unix.environment ())) null null null in
      Unix.close null;
      let _, status = Unix.waitpid [] pid in
      check "the process exits 130, as an interrupted command does" (status = Unix.WEXITED 130);
      check "the exit handlers ran" (Sys.file_exists marker));

  run "a root that cannot be opened is a usage error, found before any work" (fun () ->
      let missing = Filename.concat (temporary_directory "graded-options-root-") "missing" in
      check "a missing root is refused while parsing" (refused ["--root"; missing]);
      let file = Filename.concat (temporary_directory "graded-options-root-") "file" in
      Out_channel.with_open_bin file (fun channel -> output_string channel "");
      check "a root that is a file is refused while parsing" (refused ["--root"; file]));

  run "a failure is classified by what it says of the input, not by where it arose" (fun () ->
      let status exn = fst (Runtime_options.failure exn) in
      check "an interruption during cleanup is an interruption" (status (Fun.Finally_raised Sys.Break) = 130);
      check "an exhaustion during cleanup is an exhaustion"
        (status (Fun.Finally_raised (Graded.Control_exception.limit "the budget")) = 4);
      check "another failure during cleanup is a defect" (status (Fun.Finally_raised Not_found) = 3);
      check_eq "a usage error states its reason as a fragment" ~show:snd (2, "no theory was named")
        (Runtime_options.failure (Runtime_options.Usage "No theory was named.")));

  finish ()
