(** Trusted theory images: an unchanged imported theory loads from its image
    without its authored tactics, provenance says so, and any change, tamper
    or disabling falls back to source. *)
open Graded
open Check
module I = Theory_image

let base = Foundation.create (Bootstrap.create ())
let secret = String.make 32 's'
let lower = Theory_name.of_string "Lower" and middle = Theory_name.of_string "Middle" and upper = Theory_name.of_string "Upper"

(* Definitions, simplification rules, notation, hypotheses, a classical grade,
   a structured proof, a locale, an interpretation and a proof method, each
   used by an importer after an image load. *)
let lower_text = "theory Lower where\n\
                  def identity : prop → prop where identity x = x\n\
                  lemma identity_apply: fixes p : prop shows identity p = p by (simp add: identity.def)\n\
                  declare identity_apply [simp]\n\
                  notation both : x:10 \"⊞\" y:11 at 10 = x ∧ y\n\
                  lemma presented:\n  fixes p : prop\n  assumes h: p\n  shows p\nby (exact h)\n\
                  lemma (at grade C) classical: fixes p : prop shows p ∨ ¬p by blast\n\
                  lemma implication: shows ∀p : prop. p ⇒ p\nproof -\n  fix p : prop\n  assume given: p\n  show ?thesis by (exact given)\nqed\n\
                  locale Guarded = fixes p : prop assumes holds: p where\n  lemma guarded: shows p by (exact holds)\nend\n\
                  interpretation Truly: Guarded (⊤) by truth\n\
                  method closing = truth\n\
                  def later : prop where later = ⊤\n"
let middle_text = "theory Middle where\nimport Lower\nopen Lower\n\
                   lemma simplified: fixes p : prop shows identity (identity p) = p by simp\n\
                   lemma combined: fixes p q : prop shows (p ⊞ q) = (p ∧ q) by refl\n\
                   lemma (at grade C) excluded: fixes q : prop shows q ∨ ¬q by (rule classical)\n\
                   lemma kept: fixes q : prop assumes h: q shows q by (rule presented; exact h)\n"
let upper_text = "theory Upper where\nimport Lower\nimport Middle\nopen Lower\nlemma again: fixes p : prop shows identity (identity p) = p by (rule Middle.simplified)\n\
                  lemma notated: fixes p q : prop shows identity (p ⊞ q) = (p ∧ q) by simp\n\
                  lemma closed: shows ⊤ by closing\n\
                  lemma transported: shows ⊤ by (rule Truly.guarded)\n\
                  context Guarded where\n  lemma again_guarded: shows p by (rule guarded)\nend\n"

let path root name = Filename.concat root (Theory_name.to_string name ^ ".grd")
let write root name text = Out_channel.with_open_bin (path root name) (fun channel -> output_string channel text)
let read root name =
  match In_channel.with_open_bin (path root name) In_channel.input_all with
  | text -> Ok (Source.make ~uri:("file://" ^ path root name) ~version:1 text)
  | exception Sys_error reason -> Error reason

let fixture prefix =
  let root = temporary_directory prefix in
  write root lower lower_text; write root middle middle_text; write root upper upper_text;
  root, Filename.concat root "images"

(* A fresh store stands for a restarted engine: nothing is retained in memory. *)
let with_store directory action =
  let store = I.create ~secret ~directory () in
  Fun.protect ~finally:(fun () -> I.close store) (fun () -> action store)

let load ?whole ?results ?exactness store root name =
  let loaded, _ = Theory_loader.load ~jobs:1 (Theory_loader.create ~verifier:(I.verifier ?whole ?results ?exactness store) base)
      ~read:(read root) name |> success in
  I.drain store;
  loaded

let checked loaded name = Option.get (Theory_loader.checked (List.assoc name (Theory_loader.entries loaded)))
let source_checked loaded name = (checked loaded name).source_checked

let engine_names = List.map Mechanism_usage.engine_name Mechanism_usage.engines

(* The methods among recorded names, without the engines they entered. *)
let surface names = List.filter (fun name -> not (List.mem name engine_names)) names

let images directory =
  Sys.readdir directory |> Array.to_list |> List.filter (fun file -> Filename.check_suffix file ".gri") |> List.sort compare

(* The files beside the images that keep how long their proofs took. *)
let timings directory =
  Sys.readdir directory |> Array.to_list |> List.filter (fun file -> Filename.check_suffix file ".grt") |> List.sort compare

let timings_of image = Filename.chop_suffix image ".gri" ^ ".grt"

let theorem loaded name declaration =
  let fact = Theory.fact (checked loaded name).theory (Ident.of_string (Theory_name.to_string name ^ "." ^ declaration)) in
  List.hd fact.theorems

(* Separate loads declare separate constants of the same names, so theorems
   of different loads are compared by their printed sequents. *)
let printed theorem =
  let context, hypotheses, conclusion, _ = Kernel.destruct_theorem theorem in
  (* Raw printing: each name is printed in full, without notation. *)
  let show = Printer.string_of_term (Printer.options Syntax_context.empty) in
  List.map show context, List.map show hypotheses, show conclusion

let same_theorem left right =
  printed left = printed right && World.equal (Kernel.grade left) (Kernel.grade right)
  && Kernel.axiom_dependencies left = Kernel.axiom_dependencies right

(* A theorem's image: its statement, grade and every declaration it uses,
   by name and meaning, which separate loads share. *)
let recorded loaded name declaration =
  Kernel.Image.encode (Theory.signature (checked loaded name).theory) [theorem loaded name declaration]

(* What a page links of a theory: each occurrence a command reports, the
   place it names and what it names. *)
let occurrences loaded name =
  List.map (fun (result : Theory_document.result) ->
      List.map (fun (o : Parser.occurrence) -> Source.uri o.range.source, o.range.start, o.range.stop, o.kind) result.occurrences)
    (checked loaded name).results

(* A theory's interface digest, its import closure's sources named from the
   load's own entries. *)
let interface loaded name =
  let named = Hashtbl.create 8 in
  List.iter (fun (theory, entry) -> Option.iter (fun (checked : Theory_document.checked) ->
      Hashtbl.replace named (Source.identity checked.document.source) theory) (Theory_loader.checked entry))
    (Theory_loader.entries loaded);
  Theory_interface.digest ~imported:(fun source -> Hashtbl.find_opt named (Source.identity source)) (checked loaded name)

(* What a theory's commands warned of, by message. *)
let warned loaded name =
  List.concat_map (fun (result : Theory_document.result) ->
      List.map (fun (warning : Diagnostic.t) -> warning.message) result.warnings) (checked loaded name).results

(* The digests a separate process gives the fixture's theories, when this
   executable runs as one: [GRADED_TEST_INTERFACE_CHILD] is the fixture's
   root, its image store, ["store"] to load through the store or ["cold"] to
   check every theory from source, and ["bump"] to declare unrelated
   constants first, so that every stamp the load makes differs. Each line is
   a theory, its digest in hexadecimal and whether it was checked from
   source. *)
let () =
  match Sys.getenv_opt "GRADED_TEST_INTERFACE_CHILD" with
  | None -> ()
  | Some spec ->
      helper ();
      (match String.split_on_char '|' spec with
       | [root; directory; mode; bump] ->
           if bump = "bump" then (
             let bumped = temporary_directory "graded-interface-bump-" and name = Theory_name.of_string "Bump" in
             write bumped name ("theory Bump where\n" ^ String.concat ""
                                  (List.init 40 (fun index -> Printf.sprintf "def value_%d : prop where value_%d = ⊤\n" index index)));
             ignore (success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read:(read bumped) name)));
           let loaded = match mode with
             | "store" -> with_store directory (fun store -> load store root upper)
             | _ -> fst (success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read:(read root) upper)) in
           List.iter (fun name ->
               Printf.printf "%s %s %b\n" (Theory_name.to_string name)
                 (Option.fold ~none:"none" ~some:Digest.BLAKE256.to_hex (interface loaded name)) (source_checked loaded name))
             [lower; middle; upper]
       | _ -> prerr_endline "GRADED_TEST_INTERFACE_CHILD: root|store|mode|bump");
      exit 0

(* Run this executable as such a process, and read its lines. *)
let interface_child root directory mode bump =
  let environment = Array.append (Unix.environment ())
      [|"GRADED_TEST_INTERFACE_CHILD=" ^ String.concat "|" [root; directory; mode; bump]|] in
  let (output, input, errors) as child =
    Unix.open_process_args_full Sys.executable_name [|Sys.executable_name|] environment in
  close_out input;
  let lines = In_channel.input_lines output in
  let complaint = In_channel.input_all errors in
  match Unix.close_process_full child with
  | Unix.WEXITED 0 -> List.map (fun line -> Scanf.sscanf line "%s %s %B" (fun name digest checked -> name, (digest, checked))) lines
  | _ -> failwith ("the digest process failed: " ^ complaint)

let () =
  run "a store records how long each theory's check took, for the next process" (fun () ->
      let root, directory = fixture "graded-image-seconds-" in
      with_store directory (fun store ->
          check "nothing is recorded before a check" (I.recorded_seconds store lower = None);
          ignore (load store root upper));
      let record = Filename.concat directory "check-seconds.tsv" in
      check "the record is written when the store is drained" (Sys.file_exists record);
      with_store directory (fun store ->
          check "a fresh store reads every theory's seconds"
            (List.for_all (fun name -> match I.recorded_seconds store name with
                 | Some seconds -> seconds >= 0. | None -> false) [lower; middle; upper]));
      (* The record is a hint: a malformed line is passed over. *)
      Out_channel.with_open_bin record (fun channel -> output_string channel "Lower\t1500\nMiddle\tlong\n\tseven\n");
      with_store directory (fun store ->
          check "a usable line is read and a malformed one passed over"
            (I.recorded_seconds store lower = Some 1.5 && I.recorded_seconds store middle = None)));
  run "stores sharing a directory keep each other's check seconds" (fun () ->
      let root, directory = fixture "graded-image-seconds-shared-" in
      let alone = Theory_name.of_string "Alone" and other = Theory_name.of_string "Other" in
      write root alone "theory Alone where\nlemma held: shows ⊤ by truth\n";
      let record = Filename.concat directory "check-seconds.tsv" in
      with_store directory (fun first ->
          with_store directory (fun second ->
              (* Both stores opened before either wrote. *)
              ignore (load first root lower);
              check "the first store writes its theory" (Sys.file_exists record);
              (* Another process meanwhile writes its own, stale, entry
                 for the theory the second store is about to check. *)
              let written = In_channel.with_open_bin record In_channel.input_all in
              Out_channel.with_open_bin record (fun channel -> output_string channel (written ^ "Alone\t9999999\nOther\t7\n"));
              ignore (load second root alone)));
      with_store directory (fun store ->
          check "the first store's theory survives the second's write" (Option.is_some (I.recorded_seconds store lower));
          check "the second store's own entry replaces the file's"
            (match I.recorded_seconds store alone with Some seconds -> seconds < 9999. | None -> false);
          check "an entry neither store recorded is kept" (I.recorded_seconds store other = Some 0.007)));
  run "a rule set and its members load from an image as they were checked" (fun () ->
      let root = temporary_directory "graded-image-rule-set-" in
      let directory = Filename.concat root "images" in
      let owner = Theory_name.of_string "Owner" and user = Theory_name.of_string "User" in
      write root owner "theory Owner where\n\
                        /// Laws.\nruleset laws\n\
                        /// Truth.\nlemma truth_holds [laws]: shows ⊤ by truth\n\
                        /// A premise.\nlemma premise: fixes p : prop assumes h: p shows p by (exact h)\n\
                        declare premise [laws]\n";
      write root user "theory User where\nimport Owner\nlemma used: shows ⊤ by (rule Owner.truth_holds)\n";
      let members loaded = Option.map (List.map printed)
          (Environment.rule_set (Theory.environment (checked loaded owner).theory) (Ident.of_string "Owner.laws")) in
      let cold = with_store directory (fun store -> load store root user) in
      with_store directory (fun store ->
          let warm = load store root user in
          check "the owner was installed from its image" (not (source_checked warm owner));
          check "with the set's members in order"
            (members warm = members cold && Option.map List.length (members cold) = Some 2)));
  run "a fact carried across a sublocale edge of the ancestry is installed from its image" (fun () ->
      let root = temporary_directory "graded-image-ancestral-" in
      let directory = Filename.concat root "images" in
      let name = Theory_name.of_string in
      let owner = name "Owner" and view = name "View" and hidden = name "Hidden" and carrier = name "Carrier"
      and late = name "Late" and final = name "Final" in
      write root owner "theory Owner where\n\
                        locale Pointed = fixes p : prop assumes h: p where\n  lemma original: shows p by exact h\nend\n";
      write root view "theory View where\nimport Owner\nlocale View = Owner.Pointed p + fixes p : prop\n";
      (* Only Hidden imports View: Carrier sees its sublocale edge through nothing but its ancestry. *)
      write root hidden "theory Hidden where\nimport View\ndef marker : prop where marker = ⊤\n";
      write root carrier "theory Carrier where\nimport Hidden\ndef carried : prop where carried = ⊤\n";
      write root late "theory Late where\nimport Owner\nimport Carrier\n\
                       context Owner.Pointed where\n  lemma later: shows p ∧ p by (split; exact h)\nend\n";
      write root final "theory Final where\nimport Late\n";
      let transported loaded = List.hd (Theory.fact (checked loaded late).theory (Ident.of_string "View.View.Pointed.later")).theorems in
      let cold = with_store directory (fun store -> load store root final) in
      with_store directory (fun store ->
          let warm = load store root final in
          check "every import was installed whole, Late with its transported fact"
            ((I.usage store).installed = 5 && (I.usage store).install_failures = 0);
          check "the fact crossed the edge of the ancestry as it did when checked"
            (same_theorem (transported cold) (transported warm))));

  run "a first load checks from source and writes an image of every theory" (fun () ->
      let root, directory = fixture "graded-image-first-" in
      with_store directory (fun store ->
          let loaded = load store root upper in
          check "every theory is checked from source"
            (List.for_all (source_checked loaded) [lower; middle; upper]);
          let usage = I.usage store in
          check "every theory missed and was written"
            (usage.misses = 3 && usage.hits = 0 && usage.from_source = 3 && usage.writes = 3 && usage.accepted = 0);
          check "one private image per theory with its timings, the record of check durations and no temporary"
            (List.length (images directory) = 3 && timings directory = List.map timings_of (images directory)
             && List.for_all (fun file -> (Unix.stat (Filename.concat directory file)).st_perm = 0o600)
                  ("check-seconds.tsv" :: images directory @ timings directory)
             && Array.for_all (fun file -> Filename.check_suffix file ".gri" || Filename.check_suffix file ".grt"
                                           || Filename.check_suffix file ".gpt" || file = "check-seconds.tsv")
                  (Sys.readdir directory))));

  run "the background writer bounds retained encoded image bytes" (fun () ->
      let root, directory = fixture "graded-image-queue-bound-" in
      (* One encoder, so that no two images are encoded beside each other. *)
      let limits = {I.default_limits with max_queued_bytes = 1; max_encoders = 1} in
      let store = I.create ~secret ~limits ~directory () in
      Fun.protect ~finally:(fun () -> I.close store) (fun () ->
          ignore (load store root upper);
          let sizes = List.map (fun file -> (Unix.stat (Filename.concat directory file)).st_size) (images directory) in
          let largest = List.fold_left max 0 sizes in
          let usage = I.usage store in
          check "one oversized image at a time is the complete retained queue"
            (usage.writes = 3 && usage.queued = 0 && usage.queued_bytes = 0
             && usage.peak_queued_bytes = largest);
          let module J = Graded_wire.Json in
          check "status reports current and peak retained queue bytes"
            (J.member "queuedBytes" (I.json store) = J.integer 0
             && J.member "peakQueuedBytes" (I.json store) = J.integer largest)));

  run "the encoded image queue allowance must be positive" (fun () ->
      let _, directory = fixture "graded-image-queue-invalid-" in
      let limits = {I.default_limits with max_queued_bytes = 0} in
      invalid_with "a zero byte queue is refused" "theory image allowances must be positive"
        (fun () -> I.create ~secret ~limits ~directory ());
      invalid_with "a store with no encoder is refused" "theory image allowances must be positive"
        (fun () -> I.create ~secret ~limits:{I.default_limits with max_encoders = 0} ~directory ()));

  run "a store opened without housekeeping removes no image or temporary" (fun () ->
      let root, directory = fixture "graded-image-no-housekeeping-" in
      with_store directory (fun store -> ignore (load store root upper));
      let temporary = Filename.concat directory ".gri-write-interrupted" in
      Out_channel.with_open_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o600 temporary
        (fun channel -> output_string channel "partial");
      let old = Unix.gettimeofday () -. 7200. in
      Unix.utimes temporary old old;
      let limits = {I.default_limits with max_files = 1} in
      let store = I.create ~secret ~limits ~housekeeping:false ~directory () in
      Fun.protect ~finally:(fun () -> I.close store) (fun () -> ignore (load store root upper));
      check "every image and the stale temporary remain beyond the allowance"
        (List.length (images directory) = 3 && Sys.file_exists temporary);
      I.close (I.create ~secret ~limits ~directory ());
      check "a store that keeps house removes them"
        (List.length (images directory) = 1 && not (Sys.file_exists temporary)));

  run "a used image records its use, and housekeeping evicts unreadable and superseded images before others" (fun () ->
      let root, directory = fixture "graded-image-eviction-" in
      let other = Theory_name.of_string "Other" in
      write root other "theory Other where\n";
      let stamp files time =
        List.iter (fun file -> let path = Filename.concat directory file in Unix.utimes path time time) files in
      let mtime file = (Unix.stat (Filename.concat directory file)).st_mtime in
      with_store directory (fun store -> ignore (load store root upper));
      let superseded = images directory in
      stamp superseded 2000.;
      with_store directory (fun store -> ignore (load store root upper));
      check "a load from images records each use"
        (List.for_all (fun file -> mtime file > 1_000_000.) superseded);
      stamp superseded 2000.;
      with_store directory (fun store -> ignore (load store root other));
      let unrelated = List.filter (fun file -> not (List.mem file superseded)) (images directory) in
      stamp unrelated 1000.;
      write root lower (lower_text ^ "def changed : prop where changed = ⊤\n");
      with_store directory (fun store -> ignore (load store root upper));
      let current = List.filter (fun file -> not (List.mem file (superseded @ unrelated))) (images directory) in
      stamp current 3000.;
      let unreadable = String.make 64 '0' ^ ".gri" in
      Out_channel.with_open_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o600
        (Filename.concat directory unreadable) (fun channel -> output_string channel "not an image");
      stamp [unreadable] 4000.;
      check "the fixture holds three images of each generation and one of another theory"
        (List.length superseded = 3 && List.length current = 3 && List.length unrelated = 1);
      check "each image written has its timings beside it"
        (timings directory = List.map timings_of (List.sort compare (superseded @ unrelated @ current)));
      (* Timings whose image is gone: one written over an hour ago, and one
         that may yet be followed by its image. *)
      let orphan = String.make 64 '1' ^ ".grt" and fresh = String.make 64 '2' ^ ".grt" in
      List.iter (fun file -> Out_channel.with_open_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o600
                    (Filename.concat directory file) (fun channel -> output_string channel "0\n")) [orphan; fresh];
      stamp [orphan] 1000.;
      I.close (I.create ~secret ~limits:{I.default_limits with max_files = 4} ~directory ());
      check "the unreadable file and the superseded generation went first, though the other theory was used least lately"
        (images directory = List.sort compare (unrelated @ current));
      check "with their timings, and old timings whose image is gone; recent ones may await their image"
        (timings directory = List.sort compare (fresh :: List.map timings_of (unrelated @ current))));

  run "a write that cannot be renamed into place leaves no temporary" (fun () ->
      let _, directory = fixture "graded-image-rename-" in
      let key = Digest.BLAKE256.string "blocked" in
      let store = I.create ~secret ~directory () in
      Fun.protect ~finally:(fun () -> I.close store) (fun () ->
          Unix.mkdir (Filename.concat directory (Digest.BLAKE256.to_hex key ^ ".gri")) 0o700;
          I.For_test.submit store ~control:(Search_control.start Search_control.default) ~key ~name:"Blocked"
            (fun () -> "bytes");
          I.drain store;
          check "the write failed and its temporary is gone"
            ((I.usage store).write_failures = 1
             && Array.for_all (fun file -> not (String.starts_with ~prefix:".gri-write-" file)) (Sys.readdir directory))));

  (* A watchdog releases encoders held for a test once no load could still
     delay a correct run, so that a check that would otherwise wait for ever
     fails instead. *)
  let watchdog release = Domain.spawn (fun () ->
      let deadline = patient_deadline () in
      while not (Atomic.get release) && not (Deadline.expired deadline) do Unix.sleepf 0.01 done;
      Atomic.set release true) in
  let held encoding release bytes () =
    Atomic.incr encoding;
    while not (Atomic.get release) do Unix.sleepf 0.001 done;
    bytes in
  (* Cancelled once it has had to wait: nothing wakes it but its own
     polling, since the encoders run on until released. *)
  let cancelled_while_waiting store name encode =
    let polls = Atomic.make 0 in
    let control = Search_control.start
        {Search_control.default with cancelled = (fun () -> Atomic.fetch_and_add polls 1 >= 3)} in
    match I.For_test.submit store ~control ~key:(Digest.BLAKE256.string name) ~name encode with
    | () -> false
    | exception Search_control.Cancelled -> true in

  run "a theory is accepted before its image is encoded, and closing the store waits for the image" (fun () ->
      let _, directory = fixture "graded-image-deferred-" in
      let store = I.create ~secret ~directory () in
      let encoding = Atomic.make 0 and release = Atomic.make false in
      let watchdog = watchdog release in
      (* Its check is cancelled as it completes: the image is still written. *)
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      I.For_test.submit store ~control ~key:(Digest.BLAKE256.string "deferred") ~name:"Deferred"
        (held encoding release "deferred bytes");
      while Atomic.get encoding = 0 && not (Atomic.get release) do Unix.sleepf 0.001 done;
      check "the submission returned while its image encodes"
        (Atomic.get encoding = 1 && not (Atomic.get release) && (I.usage store).encoding = 1);
      let closed = Atomic.make false in
      let closer = Domain.spawn (fun () -> I.close store; Atomic.set closed true) in
      Unix.sleepf 0.05;
      check "closing waits for the encoding" (not (Atomic.get closed) && not (Atomic.get release));
      Atomic.set release true;
      Domain.join closer;
      Domain.join watchdog;
      let usage = I.usage store in
      check "the image of the cancelled check was written once the store closed"
        (Atomic.get closed && usage.writes = 1 && usage.encoding = 0 && List.length (images directory) = 1));

  run "a submission encoding on its check while the encoders are busy notices its cancellation" (fun () ->
      let _, directory = fixture "graded-image-queue-waiting-" in
      let store = I.create ~secret ~limits:{I.default_limits with max_encoders = 1} ~directory () in
      Fun.protect ~finally:(fun () -> I.close store) (fun () ->
          let encoding = Atomic.make 0 and release = Atomic.make false in
          let watchdog = watchdog release in
          let submit name = I.For_test.submit store ~control:(Search_control.start Search_control.default)
              ~key:(Digest.BLAKE256.string name) ~name (held encoding release (name ^ " bytes")) in
          (* One encodes and one awaits its turn: as many as one encoder defers. *)
          submit "First"; submit "Second";
          while Atomic.get encoding = 0 && not (Atomic.get release) do Unix.sleepf 0.001 done;
          check "one encodes, the other awaits it" (Atomic.get encoding = 1 && (I.usage store).encoding = 2);
          let cancelled = cancelled_while_waiting store "Third" (fun () -> Atomic.incr encoding; "third bytes") in
          check "a third waits on its check, and is cancelled while the first encodes"
            (cancelled && Atomic.get encoding = 1 && not (Atomic.get release));
          Atomic.set release true;
          Domain.join watchdog;
          I.drain store;
          check "only the deferred images were written" ((I.usage store).writes = 2)));

  run "a deferred image that outlasts its allowance is stopped and refused, and its encoder freed" (fun () ->
      let _, directory = fixture "graded-image-allowance-" in
      let store = I.create ~secret ~limits:{I.default_limits with max_encode_seconds = 0.05} ~directory () in
      Fun.protect ~finally:(fun () -> I.close store) (fun () ->
          (* Work charged as the kernel's encoding charges each node it
             writes, without end unless something stops it. *)
          let completed = ref false and deadline = patient_deadline () in
          let late () =
            while not (Deadline.expired deadline) do Work_budget.step () done;
            completed := true;
            "late bytes" in
          I.For_test.submit store ~control:(Search_control.start Search_control.default)
            ~key:(Digest.BLAKE256.string "Late") ~name:"Late" late;
          I.drain store;
          check "the encoding was stopped before its work ended" (not !completed);
          let usage = I.usage store in
          check "no image was written, and the write is counted as failed"
            (usage.writes = 0 && usage.write_failures = 1 && images directory = []);
          check "the refusal says it took longer than its allowance"
            (List.exists (fun (name, reason) -> name = "Late" && contains reason "longer than its allowance") (I.refusals store));
          I.For_test.submit store ~control:(Search_control.start Search_control.default)
            ~key:(Digest.BLAKE256.string "Prompt") ~name:"Prompt" (fun () -> "prompt bytes");
          I.drain store;
          check "the encoder goes on to the next image" ((I.usage store).writes = 1)));

  run "encoders run at once up to their allowance, and one beyond what they defer waits and notices its cancellation" (fun () ->
      let _, directory = fixture "graded-image-encoders-" in
      let store = I.create ~secret ~limits:{I.default_limits with max_encoders = 2} ~directory () in
      Fun.protect ~finally:(fun () -> I.close store) (fun () ->
          let encoding = Atomic.make 0 and release = Atomic.make false in
          let watchdog = watchdog release in
          let submit name = I.For_test.submit store ~control:(Search_control.start Search_control.default)
              ~key:(Digest.BLAKE256.string name) ~name (held encoding release (name ^ " bytes")) in
          List.iter submit ["First"; "Second"; "Third"; "Fourth"];
          (* Two encode at once, or this check waits until its watchdog
             releases them and then fails. *)
          while Atomic.get encoding < 2 && not (Atomic.get release) do Unix.sleepf 0.001 done;
          check "two encoders run at once, and two images await them"
            (Atomic.get encoding = 2 && not (Atomic.get release) && (I.usage store).encoding = 4);
          let cancelled = cancelled_while_waiting store "Fifth" (fun () -> Atomic.incr encoding; "fifth bytes") in
          check "a fifth waits on its check, and is cancelled while they encode"
            (cancelled && Atomic.get encoding = 2 && not (Atomic.get release));
          Atomic.set release true;
          Domain.join watchdog;
          I.drain store;
          check "the four deferred images were written" ((I.usage store).writes = 4)));

  run "an image is the same bytes however its nodes are shared in memory, and however many checks and encoders run beside it" (fun () ->
      (* Two theories over Lower that a load of three jobs checks side by
         side, so that what is interned when varies from load to load, and
         a load of one job checks in turn on its caller. *)
      let left = Theory_name.of_string "Left" and right = Theory_name.of_string "Right"
      and top = Theory_name.of_string "Top" in
      let side name = "theory " ^ name ^ " where\nimport Lower\nopen Lower\n\
                       lemma " ^ String.lowercase_ascii name ^ ": fixes p : prop shows identity (identity p) = p by simp\n" in
      let root, _ = fixture "graded-image-encoded-alike-" in
      write root left (side "Left"); write root right (side "Right");
      write root top "theory Top where\nimport Left\nimport Right\nlemma top: shows ⊤ by truth\n";
      (* The same sources, at the same paths, into separate stores. *)
      let images_of ~jobs ~max_encoders store_name =
        let directory = Filename.concat root store_name in
        let store = I.create ~secret ~limits:{I.default_limits with max_encoders} ~directory () in
        Fun.protect ~finally:(fun () -> I.close store) (fun () ->
            ignore (Theory_loader.load ~jobs (Theory_loader.create ~verifier:(I.verifier store) base)
                      ~read:(read root) top |> success);
            I.drain store);
        List.map (fun file -> file, In_channel.with_open_bin (Filename.concat directory file) In_channel.input_all)
          (images directory) in
      let first = images_of ~jobs:1 ~max_encoders:1 "first" in
      check "every theory has an image" (List.length first = 4);
      check "every load writes the same bytes"
        (List.for_all (fun store_name -> images_of ~jobs:3 ~max_encoders:3 store_name = first) ["second"; "third"; "fourth"]));

  run "an image records a datatype's distinctness by its derivation, which its reader derives when cited" (fun () ->
      let shapes = Theory_name.of_string "Shapes" and uses = Theory_name.of_string "Uses"
      and cites = Theory_name.of_string "Cites" in
      let root, directory = fixture "graded-image-derived-" in
      write root shapes "theory Shapes where\n\
                         data shape α = Point | Line α | Arc α α | Ring nat | Pair α nat | Box (shape α) | Fan α (shape α) | Spot\n";
      write root uses "theory Uses where\nimport Shapes\nopen Shapes\nlemma kept: shows ⊤ by truth\n";
      write root cites "theory Cites where\nimport Shapes\nopen Shapes\n\
                        lemma (at grade I) one: shows ¬(Point = Box s) by (simp only: shape.distinct(5))\n";
      let undistinguished theory =
        let shape = Datatype_registry.datatype (Environment.datatypes (Environment.create (Theory.environment theory)))
            (Ident.of_string "Shapes.shape") in
        match shape.shape with
        | Indexed {distinct; _} -> Option.is_none (Deferred.peek distinct)
        | Enumeration _ | General _ -> false in
      let distinct theory = (Theory.fact theory (Ident.of_string "Shapes.shape.distinct")).theorems in
      let cold = with_store directory (fun store -> load store root shapes) in
      let cold_theory = (checked cold shapes).theory in
      check "writing the image derived no distinctness rule" (undistinguished cold_theory);
      with_store directory (fun store ->
          let loaded = load store root uses in
          let usage = I.usage store in
          check "the datatype's theory was installed whole from its image" (usage.installed = 1);
          let installed = (checked loaded shapes).theory in
          check "installing it derived no distinctness rule" (undistinguished installed);
          let warm = distinct installed in
          check "citing the fact derives each rule, as the check did"
            (List.length warm = 56 && List.for_all2 same_theorem (distinct cold_theory) warm);
          let citing = load store root cites in
          check "an importer of the installed theory cites a rule by its place"
            (source_checked citing cites && (I.usage store).installed = 2)));

  run "imported WP rules and contracts replay from a cold theory image" (fun () ->
      let root, directory = fixture "graded-image-program-logic-" in
      let rules = Theory_name.of_string "ProgramRules" and client = Theory_name.of_string "Client" in
      let laws = [
        "reflexive", "below p p";
        "transitive", "below p q ⇒ below q r ⇒ below p r";
        "monotone", "below a b ⇒ below c d ⇒ below (both a c) (both b d)";
        "commutative", "below (both a b) (both b a)";
        "associative", "both (both a b) c = both a (both b c)";
        "unit_intro", "below p (both (⊤) p)"
      ] in
      let law (name, formula) = "lemma " ^ name ^ ": shows " ^ formula ^ "\nby (auto simp: below.def both.def)\n" in
      write root rules ({|theory ProgramRules where
def below : prop → prop → prop where below p q = (p ⇒ q)
def both : prop → prop → prop where both p q = (p ∧ q)
def execute : prop → prop where execute p = p
def contract : prop → prop where contract p = p
|} ^ String.concat "\n" (List.map law laws) ^ {|register separation_entailment where
  entails = below,
  star = both,
  emp = ⊤
using |} ^ String.concat " " (List.map fst laws) ^ {|

lemma call [wp]:
  assumes below p q
    shows below p (execute q)
  using assms by (simp add: execute.def)

lemma provided [spec]:
  shows below p (contract p)
  by (simp add: contract.def below.def)
|});
      write root client {|theory Client where
open import ProgramRules
lemma verify: shows below p (execute (contract p))
by sep
|};
      with_store directory (fun store -> ignore (load store root rules));
      with_store directory (fun store ->
          let loaded = load store root client in
          check "the client used the image's executable rule databases"
            ((I.usage store).installed = 1 && source_checked loaded client)));

  run "an image records an instance's unfoldings, which its reader finds by class and carrier" (fun () ->
      let pointed = Theory_name.of_string "Pointed" and uses = Theory_name.of_string "UsesPointed" in
      let root, directory = fixture "graded-image-instance-" in
      write root pointed "theory Pointed where\nclass pointed α where point : α\n\
                          instance pointed prop where\n  def point : prop where\n    point = ⊤\nby truth\n";
      write root uses "theory UsesPointed where\nimport Pointed\nlemma kept: shows ⊤ by truth\n";
      let unfoldings theory =
        match Class_registry.find_at (Theory.syntax theory).classes ~type_class:(Ident.of_string "Pointed.pointed")
                Kernel.prop_type with
        | Some instance -> List.map printed instance.unfoldings
        | None -> [] in
      let cold = with_store directory (fun store -> load store root pointed) in
      let expected = unfoldings (checked cold pointed).theory in
      check "the checked instance registers its unfoldings" (expected <> []);
      with_store directory (fun store ->
          let loaded = load store root uses in
          check "the instance's theory was installed whole from its image" ((I.usage store).installed = 1);
          check "the installed registry carries the same unfoldings"
            (unfoldings (checked loaded pointed).theory = expected)));

  run "a payload is the same bytes however its theorems and terms were shared" (fun () ->
      let source = Source.make ~uri:"file:///Shared.grd" ~version:1 "" in
      let signature = Kernel.Signature.initial in
      let encoded record =
        let writer = Image_codec.writer ~source () in
        record writer;
        Image_codec.contents writer ~origin:signature signature in
      let statement () = Syntax.make_conjunction (Syntax.truth_term, Syntax.truth_term) in
      let first = statement () and second = statement () in
      let proved = Kernel.reflexivity first and again = Kernel.reflexivity second in
      check "the copies are distinct values" (first != second && proved != again);
      let shared = encoded (fun writer ->
          Image_codec.thm writer proved; Image_codec.thm writer proved;
          Image_codec.term writer first; Image_codec.term writer first) in
      let apart = encoded (fun writer ->
          Image_codec.thm writer proved; Image_codec.thm writer again;
          Image_codec.term writer first; Image_codec.term writer second) in
      check "recording copies writes what recording one value twice does" (String.equal shared apart);
      let other = encoded (fun writer ->
          Image_codec.thm writer proved; Image_codec.thm writer (Kernel.reflexivity Syntax.truth_term);
          Image_codec.term writer first; Image_codec.term writer Syntax.truth_term) in
      check "while different values are recorded apart" (not (String.equal shared other)));

  run "an image records a transported fact by its interpretation, which its reader transports when cited" (fun () ->
      let carried = Theory_name.of_string "Carried" and uses = Theory_name.of_string "Uses"
      and cites = Theory_name.of_string "Cites" in
      let root, directory = fixture "graded-image-transported-" in
      write root carried "theory Carried where\n\
                          locale Guarded = fixes p : prop assumes holds: p where\n  lemma guarded: shows p by (exact holds)\nend\n\
                          locale Paired = fixes p q : prop assumes left: p and right: q where\n\
                         \  sublocale First: Guarded p by (exact left)\nend\n\
                          interpretation Truly: Guarded (⊤) by truth\n\
                          interpretation Both: Paired (⊤) (⊤) by (repeat (intro | split); truth)\n";
      write root uses "theory Uses where\nimport Carried\nlemma kept: shows ⊤ by truth\n";
      write root cites "theory Cites where\nimport Carried\nopen Carried\n\
                        lemma once: shows ⊤ by (rule Truly.guarded)\n\
                        lemma twice: shows ⊤ by (rule Both.First.guarded)\n\
                        context Paired where\n  lemma inner: shows p by (rule First.guarded)\nend\n";
      (* Each is transported along an interpretation: into the theory, into a
         locale, and into the theory from what was transported into that
         locale. *)
      let transported = ["Carried.Truly.guarded"; "Carried.Paired.First.guarded"; "Carried.Both.First.guarded"] in
      let theorems theory name = (Theory.fact theory (Ident.of_string name)).theorems in
      (* Deriving a fact is work of the theory's, which no citing proof is
         charged for but a bounded scope still observes; a derived one is
         already in hand. *)
      let underived theory name =
        let observed = ref 0 in
        let (), charged = Work_budget.measured (fun () ->
            Work_budget.with_limit ~steps:max_int ~observe:(fun () -> incr observed) ~poll:ignore
              (fun () -> ignore (theorems theory name))) in
        (* The scope itself charges one step as it opens. *)
        check "citing a fact charges nothing for its derivation" (charged = 1);
        !observed > 0 in
      let encoded (checked : Theory_document.checked) =
        let writer = Image_codec.writer ~source:checked.document.source () in
        Theory.write_image writer checked.theory;
        Image_codec.contents writer ~origin:(Theory.signature checked.initial) (Theory.signature checked.theory) in
      let cold = checked (with_store directory (fun store -> load store root carried)) carried in
      let before = encoded cold in
      (* The image records what each concludes, which it derives them for. *)
      check "writing the image transported each of them"
        (List.for_all (fun name -> not (underived cold.theory name)) transported);
      check "the image is the same bytes once they are transported" (String.equal before (encoded cold));
      with_store directory (fun store ->
          let loaded = load store root uses in
          check "the theory was installed whole from its image" ((I.usage store).installed = 1);
          let installed = (checked loaded carried).theory in
          (* A search for the theorems concluding a term, here every one
             concluding a negation, files the facts by the conclusions their
             image recorded, deriving none that it does not find. *)
          let negation = match Syntax.make_negation Syntax.truth_term with
            | Kernel.Application (head, _, _) -> head
            | (Kernel.Variable _ | Constant _ | Abstraction _) as term -> term in
          let _, concluding = Theory.support_concluding installed in
          Seq.iter ignore (concluding negation);
          check "installing it and searching it transported none of them" (List.for_all (underived installed) transported);
          check "citing one transports it, as the check did"
            (List.for_all (fun name ->
                 List.for_all2 same_theorem (theorems cold.theory name) (theorems installed name)) transported);
          check "and transports it once" (List.for_all (fun name -> not (underived installed name)) transported);
          let citing = load store root cites in
          check "an importer of the installed theory cites each by its place"
            (source_checked citing cites && (I.usage store).installed = 2)));


  run "an image says whether its theory reads alike without its imports" (fun () ->
      let root, directory = fixture "graded-image-exportable-" in
      let defining = Theory_name.of_string "Defining" and repeated = Theory_name.of_string "Repeated" in
      write root defining "theory Defining where\ndata tally = Nought | More tally\n\
                           fun total : tally → tally → tally where\n  total Nought t = t |\n  total (More s) t = More (total s t)\n";
      write root repeated "theory Repeated where\nimport Defining\nopen Defining\n\
                           lemma restated [simp]: shows total Nought t = t by simp\n";
      let loaded = with_store directory (fun store -> load store root upper) in
      let again = with_store directory (fun store -> load store root repeated) in
      check "a theory of facts, notation and simplification rules reads alike"
        (I.exportable (checked loaded middle) = Ok ());
      check "and one with a locale context and a transported fact"
        (I.exportable (checked loaded upper) = Ok ());
      let shown = function Ok () -> "alike" | Error what -> what in
      (* Its definition is recorded in the signature it had partway through
         the theory, which a reader without the imports does not make. *)
      check "one that defines a proof method does not" (Result.is_error (I.exportable (checked loaded lower)));
      (* Over the imports, a rule the same as one of theirs adds nothing;
         read without them, it would be this theory's own. *)
      check_eq "nor one that registers a rule its imports registered already" ~show:shown
        (Error "registrations") (I.exportable (checked again repeated)));

  run "an unchanged closure loads its imports from images, executing none of their tactics" (fun () ->
      let root, directory = fixture "graded-image-warm-" in
      let original = with_store directory (fun store -> load store root upper) in
      with_store directory (fun store ->
          let admitted = Kernel.Image.admitted () in
          let loaded = load store root upper in
          let usage = I.usage store in
          check "both imports were installed whole from their images, elaborating no command"
            (usage.installed = 2 && usage.from_image = 0 && usage.install_failures = 0 && usage.fallbacks = []
             && (checked loaded lower).results = [] && (checked loaded middle).results = []
             && not (source_checked loaded lower) && not (source_checked loaded middle));
          check "the kernel admitted the stored theorems" (Kernel.Image.admitted () > admitted);
          check "the requested root is always checked from source" (source_checked loaded upper);
          check "each command whose proof came from an image says so"
            (List.for_all (fun (result : Theory_document.result) -> Option.is_none result.theorem || not result.source_checked)
               (checked loaded middle).results);
          check "nothing current is written again" (usage.writes = 0);
          List.iter (fun (name, declaration) ->
              check (declaration ^ " has its exact sequent, grade and axioms")
                (same_theorem (theorem original name declaration) (theorem loaded name declaration));
              check (declaration ^ " is recorded as it was when checked")
                (String.equal (recorded original name declaration) (recorded loaded name declaration)))
            [lower, "identity.def"; lower, "identity_apply"; lower, "presented"; lower, "classical";
             lower, "implication"; lower, "Guarded.guarded"; lower, "Truly.guarded"; middle, "simplified"; middle, "combined"; middle, "excluded"; middle, "kept"];
          check "the comparison distinguishes different theorems"
            (not (same_theorem (theorem original lower "presented") (theorem loaded lower "classical"))
             && not (same_theorem (theorem original lower "identity.def") (theorem loaded lower "identity_apply")));
          (* What a signature declares beyond the imports a load joined. *)
          let declared loaded signature =
            Kernel.Signature.declared_since ~origin:(Theory.signature (checked loaded lower).initial) signature in
          let defined loaded =
            Theory.signature (Option.get (Theory.find_macro (checked loaded lower).theory
                                            (Ident.of_string "Lower.closing"))).macro_definition in
          check "a proof method's theory has the signature it was defined in, without later declarations"
            (declared original (defined original) = declared loaded (defined loaded)
             && declared loaded (defined loaded) <> declared loaded (Theory.signature (checked loaded lower).theory));
          check "a classical theorem keeps its grade"
            (World.equal (Kernel.grade (theorem loaded middle "excluded")) World.classical);
          let module J = Graded_wire.Json in
          let status = I.json store in
          check "status reports whole installs"
            (J.member "installed" status = J.integer 2 && J.member "hits" status = J.integer 3
             && J.member "fallbacks" status = J.Array [])));

  run "an installed theory's results are what its pages show of the checked ones" (fun () ->
      let root, directory = fixture "graded-image-presentation-" in
      let original = with_store directory (fun store -> load store root upper) in
      with_store directory (fun store ->
          let loaded = load ~results:true store root upper in
          check "both imports were installed whole" ((I.usage store).installed = 2);
          let occurrence (o : Parser.occurrence) = Source.uri o.range.source, o.range.start, o.range.stop, o.kind in
          let entities = List.map (fun (entity : Documentation.entity) -> entity.kind, Ident.to_string entity.name) in
          let shown (result : Theory_document.result) =
            List.map occurrence result.occurrences, entities result.declared,
            List.map (fun (documented, documentation) -> entities documented, Documentation.text (Documentation.source documentation))
              result.documented,
            List.map (fun ((entity : Documentation.entity), (pragma : Pragma.t)) ->
                (entity.kind, Ident.to_string entity.name), pragma.allowed, pragma.range.start) result.allowed,
            entities result.locales,
            List.map (fun (warning : Diagnostic.t) -> warning.code, warning.message, warning.primary.start) result.warnings,
            Option.map printed result.theorem,
            Ident.to_string (Namespace.qualify (Theory.scope result.theory) (Ident.of_string "x")) in
          List.iter (fun name ->
              let before = (checked original name).results and after = (checked loaded name).results in
              check (Theory_name.to_string name ^ " has one result for each command, as it was checked")
                (List.length after = List.length (checked loaded name).document.commands
                 && List.map shown before = List.map shown after);
              check (Theory_name.to_string name ^ "'s results ran no authored proof")
                (List.for_all (fun (result : Theory_document.result) -> not result.source_checked) after);
              check (Theory_name.to_string name ^ "'s documentation resolves as it did")
                (List.for_all2 (fun (left : Theory_document.result) (right : Theory_document.result) ->
                     List.for_all2 (fun (_, left) (_, right) -> Documentation.equal left right) left.documented right.documented)
                    before after))
            [lower; middle];
          check "a reopened locale is the one its command resolved"
            (List.exists (fun (result : Theory_document.result) ->
                 entities result.locales = [Documentation.Locale, "Lower.Guarded"]) (checked loaded upper).results)));

  run "an image reads imported ranges in the current checkout" (fun () ->
      let root, directory = fixture "graded-image-foreign-range-" in
      let moved_root, _ = fixture "graded-image-moved-range-" in
      let foreign_fact = Ident.of_string "Middle.foreign_range" in
      with_store directory (fun store ->
          let verify (input : Theory_loader.verification_input) =
            Option.map (fun (session : Theory_loader.verification_session) ->
                if input.verification_document.name <> middle then session else
                let _, _, identity = List.find (fun (name, _, _) -> name = lower) input.verification_imports in
                let origin = match Theory_loader.identity_view identity with
                  | Checked_source {source; _} -> Source.range source 0 6
                  | Builtin_source _ -> failwith "the fixture import must have source" in
                let complete_theory (checked : Theory_document.checked) =
                  let theory = Theory.publish ~origin checked.theory foreign_fact [Kernel.reflexivity Syntax.truth_term] in
                  session.complete_theory
                    (Theory_document.installed ~results:checked.results checked.document ~initial:checked.initial theory) in
                {session with complete_theory}) (I.verifier store input) in
          let state = Theory_loader.create ~verifier:verify base in
          ignore (Theory_loader.load ~jobs:1 state ~read:(read root) upper |> success));
      List.iter (fun root ->
          with_store directory (fun store ->
              let loaded = load ~results:true store root upper in
              let usage = I.usage store in
              check "both imports were installed whole" (usage.installed = 2 && usage.install_failures = 0);
              let lower_source = (checked loaded lower).document.source in
              let fact = Theory.fact (checked loaded middle).theory foreign_fact in
              check "the range uses the live import source and its original offsets"
                (match fact.origins with
                 | [origin] -> origin.source == lower_source && Source.uri origin.source = "file://" ^ path root lower
                               && origin.start = 0 && origin.stop = 6
                 | _ -> false)))
        [root; moved_root]);

  run "a theory the predicate refuses is checked with the image's proofs, not installed" (fun () ->
      let root, directory = fixture "graded-image-predicate-" in
      ignore (with_store directory (fun store -> load store root upper));
      with_store directory (fun store ->
          let loaded = load ~whole:(fun name -> Theory_name.to_string name <> Theory_name.to_string lower) store root upper in
          let usage = I.usage store in
          check "only the theory the predicate allows is installed"
            (usage.installed = 1 && (checked loaded lower).results <> [] && (checked loaded middle).results = []
             && not (source_checked loaded lower))));

  run "a changed import invalidates itself and every importer" (fun () ->
      let root, directory = fixture "graded-image-changed-" in
      with_store directory (fun store -> ignore (load store root upper));
      write root lower (lower_text ^ "lemma later: shows ⊤ by truth\n");
      with_store directory (fun store ->
          let loaded = load store root upper in
          let usage = I.usage store in
          check "the changed theory and its importers miss, and none is installed"
            (usage.misses = 3 && usage.hits = 0 && usage.installed = 0 && source_checked loaded lower);
          check "the changed theory checks from source, and its importers with the proofs their pointers offer"
            (usage.from_source = 2 && usage.from_image = 1 && usage.pointed = 2 && usage.refused = 0
             && not (source_checked loaded middle) && (checked loaded middle).results <> []);
          check "each is written under its new key" (usage.writes = 3 && List.length (images directory) = 6)));

  run "an import's changed interface offers its importers the stored proofs their pointers name, each certified again" (fun () ->
      let root, directory = fixture "graded-image-pointers-" in
      ignore (with_store directory (fun store -> load store root upper));
      let pointers () = Sys.readdir directory |> Array.to_list |> List.filter (fun file -> Filename.check_suffix file ".gpt") in
      check "each image written has a pointer to it" (List.length (pointers ()) = 3);
      let replace old replacement text =
        let index = Option.get (Seq.find (fun index -> String.sub text index (String.length old) = old)
            (Seq.init (String.length text - String.length old + 1) Fun.id)) in
        String.sub text 0 index ^ replacement ^ String.sub text (index + String.length old) (String.length text - index - String.length old) in
      (* A definition the importers' theorems use changes its meaning. *)
      write root lower (replace "identity x = x" "identity x = (x ∧ ⊤)" lower_text);
      with_store directory (fun store ->
          let loaded = load store root upper in
          let cold = fst (success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read:(read root) upper)) in
          let usage = I.usage store in
          check "the importers' keys miss, and their pointers offer the images of their unchanged sources"
            (usage.misses = 3 && usage.pointed = 2 && usage.installed = 0);
          check "their whole records are not installed, since their imports changed"
            (List.mem ("its imports changed since its image was written", 1) usage.fallbacks
             && (checked loaded middle).results <> []);
          check "theorems that used the changed definition are refused and proved again, and the others accepted"
            (usage.refused >= 1 && usage.accepted > 0 && usage.partial = 1);
          check "the importers have what a cold check gives"
            (interface loaded middle = interface cold middle
             && same_theorem (theorem loaded middle "simplified") (theorem cold middle "simplified")
             && same_theorem (theorem loaded upper "notated") (theorem cold upper "notated"));
          check "each is written under its new key, with its pointer moved there"
            (usage.writes = 3 && List.length (pointers ()) = 4));
      with_store directory (fun store ->
          ignore (load store root upper);
          check "the next load installs the imports from their new images" ((I.usage store).installed = 2));
      (* A pointer that is altered, or names an image no longer there, offers nothing. *)
      List.iter (fun file ->
          let path = Filename.concat directory file in
          let bytes = Bytes.of_string (In_channel.with_open_bin path In_channel.input_all) in
          let last = Bytes.length bytes - 1 in
          Bytes.set bytes last (Char.chr (Char.code (Bytes.get bytes last) lxor 1));
          Out_channel.with_open_bin path (fun channel -> output_bytes channel bytes)) (pointers ());
      write root lower (replace "def later : prop where later = ⊤" "def later : prop where later = ⊥" lower_text);
      with_store directory (fun store ->
          let loaded = load store root upper in
          check "an altered pointer is not followed"
            ((I.usage store).pointed = 0 && List.for_all (source_checked loaded) [lower; middle; upper]));
      List.iter (fun file -> Sys.remove (Filename.concat directory file)) (images directory);
      write root lower lower_text;
      with_store directory (fun store ->
          let loaded = load store root upper in
          check "a pointer to a removed image is a miss"
            ((I.usage store).pointed = 0 && List.for_all (source_checked loaded) [lower; middle; upper]));
      let stale = String.make 64 '3' ^ ".gpt" in
      Out_channel.with_open_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o600
        (Filename.concat directory stale) (fun channel -> output_string channel "not a pointer");
      let old = Unix.gettimeofday () -. 7200. in
      List.iter (fun file -> let path = Filename.concat directory file in Unix.utimes path old old) (pointers ());
      let live = List.length (images directory) in
      I.close (I.create ~secret ~directory ());
      check "housekeeping removes old pointers that name no image, and keeps those that do"
        (not (List.mem stale (pointers ())) && List.length (pointers ()) = live));

  run "an applied proposal is promoted with its image, which a restarted engine installs" (fun () ->
      (* A proposal records no image while it checks; its promotion records
         one, so an engine that no longer holds the applied theory warm, after
         a trim or a restart, installs it as it does the unchanged theories
         beside it, rather than checking it again. *)
      let root, directory = fixture "graded-image-promoted-" in
      let edited = middle_text ^ "lemma added: fixes p : prop shows p ⇒ p by (intro; assumption)\n"
      and upper_edited = upper_text ^ "lemma further: shows ⊤ by truth\n" in
      let proposing name text other =
        if Theory_name.equal other name then Ok (Source.make ~uri:("file://" ^ path root name) ~version:2 text)
        else read root other in
      let prepare authority ?on_activity name text =
        ignore (Theory_loader.shared_check ~jobs:1 ?on_activity ~proposals:[name] authority ~read:(proposing name text) [name]
                |> success) in
      with_store directory (fun store ->
          let authority = Theory_loader.authority ~verifier:(I.verifier store) base in
          ignore (Theory_loader.shared_load ~jobs:1 authority ~read:(read root) upper |> success);
          prepare authority middle edited;
          I.drain store;
          check_eq "a proposal records no image while it checks" ~show:string_of_int 3 (List.length (images directory));
          write root middle edited;
          check_eq "the applied proposal is promoted" ~show:string_of_int 1
            (Theory_loader.promote_proposals authority ~read:(read root));
          I.drain store;
          check_eq "the promoted theory has its image" ~show:string_of_int 4 (List.length (images directory));
          let checking = ref [] in
          let on_activity = function
            | Theory_loader.Checking name -> checking := Theory_name.to_string name :: !checking
            | _ -> () in
          prepare authority ~on_activity upper upper_edited;
          check_eq "a preparation over the applied theory checks only its own edit" ~show:(String.concat ", ")
            ["Upper"] !checking);
      with_store directory (fun store ->
          prepare (Theory_loader.authority ~verifier:(I.verifier store) base) upper upper_edited;
          let usage = I.usage store in
          check "a restarted engine installs the applied theory and its import from their images"
            (usage.installed = 2 && usage.misses = 0 && usage.from_source = 0)));

  run "applying a pressured batch records presentation images for the checked prerequisites" (fun () ->
      let root, directory = fixture "graded-image-promoted-prerequisite-" in
      let consumer = Theory_name.of_string "Consumer" in
      write root consumer "theory Consumer where\nimport Upper\nlemma result: shows ⊤ by truth\n";
      let edited = [lower, lower_text ^ "lemma added: shows ⊤ by truth\n";
                    upper, upper_text ^ "lemma added: shows ⊤ by truth\n"] in
      let propose name = match List.assoc_opt name edited with
        | Some text -> Ok (Source.make ~uri:("file://" ^ path root name) ~version:2 text)
        | None -> read root name in
      let use_host physical available =
        Runtime_memory.install_host ~physical_bytes:physical ~footprint:(fun () -> 0) ~available:(fun () -> available) in
      with_store directory (fun store ->
          let authority = Theory_loader.authority ~verifier:(I.verifier store) base in
          ignore (Theory_loader.shared_load ~jobs:1 authority ~read:(read root) upper |> success);
          let outcomes = Fun.protect ~finally:(fun () -> use_host 0 0) (fun () ->
              use_host (32 * 1024 * 1024 * 1024) (1024 * 1024 * 1024);
              Theory_loader.shared_check ~jobs:1 ~proposals:[lower; upper] authority ~read:propose [lower; upper] |> success) in
          check "both edited theories checked" (List.for_all (fun (_, result) -> Result.is_ok result) outcomes);
          List.iter (fun (name, text) -> write root name text) edited;
          check_eq "the edited theories and their private prerequisite are promoted" ~show:string_of_int 3
            (Theory_loader.promote_proposals authority ~read:(read root));
          I.drain store);
      with_store directory (fun store ->
          let loaded = load ~results:true store root consumer in
          check "all three imports install with presentation data"
            (List.for_all (fun name ->
                 let ready = checked loaded name in
                 not ready.source_checked && List.length ready.results = List.length ready.document.commands)
               [lower; middle; upper])));

  run "a failing source proof is never rescued by an image" (fun () ->
      let root, directory = fixture "graded-image-failing-" in
      with_store directory (fun store -> ignore (load store root upper));
      write root lower (lower_text ^ "lemma bad: shows ⊥ by truth\n");
      with_store directory (fun store ->
          check "the changed theory fails"
            (match Theory_loader.load ~jobs:1 (Theory_loader.create ~verifier:(I.verifier store) base)
                     ~read:(read root) upper with
             | Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "proof.failed"
             | Ok _ -> false);
          I.drain store;
          check "nothing is accepted or written" ((I.usage store).accepted = 0 && (I.usage store).writes = 0)));

  run "a load that fails keeps the images of every theory it checked" (fun () ->
      let root, directory = fixture "graded-image-kept-" in
      write root upper (upper_text ^ "lemma bad: shows ⊥ by truth\n");
      with_store directory (fun store ->
          check "the root fails"
            (Result.is_error (Theory_loader.load ~jobs:1 (Theory_loader.create ~verifier:(I.verifier store) base)
                                ~read:(read root) upper));
          I.drain store;
          check "both checked imports have their images" ((I.usage store).writes = 2 && List.length (images directory) = 2)));

  run "a tampered, truncated or foreign image is refused and rewritten" (fun () ->
      let root, directory = fixture "graded-image-tampered-" in
      with_store directory (fun store -> ignore (load store root middle));
      let files = match images directory with
        | [_; _] as files -> List.map (Filename.concat directory) files
        | _ -> failwith "expected two images" in
      let damage action = List.iter (fun file ->
          let bytes = In_channel.with_open_bin file In_channel.input_all in
          Out_channel.with_open_gen [Open_wronly; Open_trunc; Open_binary] 0o600 file
            (fun channel -> output_string channel (action bytes))) files in
      let flip bytes = let copy = Bytes.of_string bytes in
        let index = String.length bytes / 2 in
        Bytes.set copy index (Char.chr (Char.code bytes.[index] lxor 1)); Bytes.to_string copy in
      List.iter (fun (label, action) ->
          damage action;
          with_store directory (fun store ->
              let loaded = load store root middle in
              let usage = I.usage store in
              check (label ^ " is refused and its theory checked from source")
                (usage.unusable >= 1 && usage.accepted = 0 && source_checked loaded lower
                 && I.refusals store <> []);
              check (label ^ " is written again") (usage.writes >= 1));
          with_store directory (fun store ->
              let loaded = load store root middle in
              check (label ^ ": the rewritten image loads") (not (source_checked loaded lower)
                  && (I.usage store).unusable = 0)))
        ["a flipped byte", flip;
         "a truncated image", (fun bytes -> String.sub bytes 0 (String.length bytes - 7));
         "an empty file", (fun _ -> "")];
      (* Swap two images: each is intact but names another key and theory. *)
      (match List.map (fun file -> file, In_channel.with_open_bin file In_channel.input_all) files with
       | [first, a; second, b] ->
           Out_channel.with_open_bin first (fun channel -> output_string channel b);
           Out_channel.with_open_bin second (fun channel -> output_string channel a);
           Unix.chmod first 0o600; Unix.chmod second 0o600
       | _ -> ());
      with_store directory (fun store ->
          let loaded = load store root middle in
          check "an intact image under another key is refused"
            ((I.usage store).unusable >= 1 && source_checked loaded lower)));

  run "a well-sealed image with a length that overflows into the sign bit is refused" (fun () ->
      let root, directory = fixture "graded-image-negative-" in
      with_store directory (fun store -> ignore (load store root middle));
      List.iter (fun file ->
          let file = Filename.concat directory file in
          let bytes = In_channel.with_open_bin file In_channel.input_all in
          (* The magic line, the format and the key, then the name's length. *)
          let body = String.sub bytes 0 (20 + 1 + 32) ^ "\xff\xff\xff\xff\xff\xff\xff\xff\x7f" in
          Out_channel.with_open_gen [Open_wronly; Open_trunc; Open_binary] 0o600 file
            (fun channel -> output_string channel (body ^ Digest.BLAKE256.string (secret ^ body)))) (images directory);
      with_store directory (fun store ->
          let loaded = load store root middle in
          check "the theories are checked from source, not failed"
            ((I.usage store).unusable >= 1 && source_checked loaded lower)));

  run "an image sealed without this user's secret is refused" (fun () ->
      let root, directory = fixture "graded-image-seal-" in
      with_store directory (fun store -> ignore (load store root middle));
      let reseal digest = List.iter (fun file ->
          let file = Filename.concat directory file in
          let bytes = In_channel.with_open_bin file In_channel.input_all in
          let body = String.sub bytes 0 (String.length bytes - Digest.BLAKE256.hash_length) in
          Out_channel.with_open_gen [Open_wronly; Open_trunc; Open_binary] 0o600 file
            (fun channel -> output_string channel (body ^ digest body))) (images directory) in
      reseal Digest.BLAKE256.string;
      with_store directory (fun store ->
          let loaded = load store root middle in
          check "a digest anyone could compute is refused" ((I.usage store).unusable >= 1 && source_checked loaded lower));
      let other = I.create ~secret:(String.make 32 'o') ~directory () in
      Fun.protect ~finally:(fun () -> I.close other) (fun () ->
          let loaded = load other root middle in
          check "another user's image is refused" ((I.usage other).unusable >= 1 && source_checked loaded lower)));

  run "an image another user could write is never read" (fun () ->
      let root, directory = fixture "graded-image-mode-" in
      with_store directory (fun store -> ignore (load store root middle));
      List.iter (fun file -> Unix.chmod (Filename.concat directory file) 0o666) (images directory);
      with_store directory (fun store ->
          let loaded = load store root middle in
          check "an image writable by others is refused" ((I.usage store).unusable >= 1 && source_checked loaded lower));
      Unix.chmod directory 0o777;
      invalid_with "a store others can write is refused" "theory image store must be a real owned directory, not writable by other users"
        (fun () -> I.create ~secret ~directory ()));

  run "status says source proofs were replaced once a theory is installed whole" (fun () ->
      let root, directory = fixture "graded-image-provenance-" in
      with_store directory (fun store -> ignore (load store root upper));
      with_store directory (fun store ->
          ignore (load store root upper);
          let module J = Graded_wire.Json in
          check "the imports were installed and no obligation was offered"
            ((I.usage store).installed >= 2 && (I.usage store).accepted = 0);
          check "status does not claim that their proofs ran"
            (J.member "sourceProofsExecuted" (I.json store) = J.Bool false)));

  run "two front ends retain their own whole records after the foreign proofs are certified" (fun () ->
      let root, directory = fixture "graded-image-frontend-" in
      let original = with_store directory (fun store -> load store root upper) in
      let portable = images directory |> List.map (fun image ->
          let path = Filename.concat directory image in
          path, In_channel.with_open_bin path In_channel.input_all) in
      let with_foreign action =
        let store = I.For_test.create ~secret ~frontend:"another front end" ~directory () in
        Fun.protect ~finally:(fun () -> I.close store) (fun () -> action store) in
      let elaborated = with_foreign (fun foreign ->
          let loaded = load ~results:true foreign root upper in
          let usage = I.usage foreign in
          check "no theory was installed, and the imports were elaborated with certified proofs"
            (usage.installed = 0 && usage.accepted > 0 && usage.refused = 0 && not (source_checked loaded lower));
          check "the imports report the occurrences of their proofs, which no proof ran to report"
            (List.for_all (fun name -> occurrences loaded name = occurrences original name) [lower; middle; upper]);
          check "among them a name only a proof reads"
            (List.exists (List.exists (fun (_, _, _, kind) -> kind = Parser.Fact "Lower.presented"))
               (occurrences loaded middle));
          loaded) in
      check "the portable records retained their exact bytes"
        (List.for_all (fun (path, bytes) -> In_channel.with_open_bin path In_channel.input_all = bytes) portable);
      let check_warm store expected =
        let loaded = load ~results:true store root upper in
        let usage = I.usage store in
        check "both imports were installed without replay or image writes"
          (usage.installed = 2 && usage.accepted = 0 && usage.writes = 0);
        let imported = checked loaded lower in
        check "the restored import has a presentation for each command"
          (List.length imported.results = List.length imported.document.commands);
        check "which links what its proofs name as the checked theory did"
          (List.for_all (fun name -> occurrences loaded name = occurrences expected name) [lower; middle]);
        check "the consumer theorem retained its sequent, grade and axioms"
          (same_theorem (theorem loaded upper "transported") (theorem expected upper "transported")) in
      with_store directory (fun store -> check_warm store original);
      with_foreign (fun store -> check_warm store elaborated);
      with_store directory (fun store -> check_warm store original));

  run "a whole record is installed only under the parse allowance it was written under" (fun () ->
      let installed parse_items =
        let root, directory = fixture "graded-image-allowance-" in
        let writer = I.For_test.create ~secret ~frontend:(I.For_test.frontend ~parse_items ()) ~directory () in
        Fun.protect ~finally:(fun () -> I.close writer) (fun () -> ignore (load writer root upper));
        with_store directory (fun store -> ignore (load store root upper); (I.usage store).installed) in
      check "a record written under this process's allowance is installed whole"
        (installed Parse_allowance.setting = 2);
      check "one written under another allowance, which may parse what this one refuses, is not"
        (installed (Parse_allowance.setting ^ "0") = 0));

  run "whole-record variants yield to portable images under limits and a damaged variant can be replaced" (fun () ->
      let root, directory = fixture "graded-image-variants-" in
      let read path = In_channel.with_open_bin path In_channel.input_all in
      let write path bytes =
        Out_channel.with_open_gen [Open_wronly; Open_creat; Open_trunc; Open_binary] 0o600 path
          (fun channel -> output_string channel bytes) in
      with_store directory (fun store -> ignore (load store root upper));
      let primary = images directory in
      let foreign action =
        let store = I.For_test.create ~secret ~frontend:"another front end" ~directory () in
        Fun.protect ~finally:(fun () -> I.close store) (fun () -> action store) in
      foreign (fun store -> ignore (load store root upper));
      let variants = List.filter (fun file -> not (List.mem file primary)) (images directory) in
      check "three additional whole-record variants" (List.length variants = 3);
      let cap = Filename.concat root "limited" in
      Unix.mkdir cap 0o700;
      List.iter (fun file ->
          let path = Filename.concat cap file in
          write path (read (Filename.concat directory file));
          let time = if List.mem file primary then 1000. else 2000. in
          Unix.utimes path time time) (primary @ variants);
      let limited = I.create ~secret ~limits:{I.default_limits with max_files = 3} ~directory:cap () in
      Fun.protect ~finally:(fun () -> I.close limited) (fun () ->
          check "newer variants were removed before older portable images" (images cap = primary);
          ignore (load limited root upper);
          let usage = I.usage limited in
          check "the preserved portable records installed without replay or source misses"
            (usage.installed = 2 && usage.misses = 0 && usage.accepted = 0 && usage.writes = 0));
      let damaged = List.map (fun file ->
          let path = Filename.concat directory file in
          let portable = String.sub file 0 (String.index file '.') ^ ".gri" |> Filename.concat directory in
          let bytes = read path in
          write portable bytes;
          write path "truncated";
          path, portable, bytes) variants in
      foreign (fun store ->
          ignore (load store root upper);
          let usage = I.usage store in
          check "a corrupt preferred file leaves its authenticated portable fallback usable"
            (usage.unusable = 3 && usage.installed = 2 && usage.writes = 0);
          ignore (load store root upper);
          let usage = I.usage store in
          check "the same rejected file is not read or reported again"
            (usage.unusable = 3 && usage.installed = 4 && usage.writes = 0);
          List.iter (fun (path, portable, bytes) ->
              let replacement = path ^ ".replacement" in
              write replacement bytes;
              Unix.rename replacement path;
              Unix.unlink portable) damaged;
          ignore (load store root upper);
          let usage = I.usage store in
          check "a replacement inode is read and used without needing the portable fallback"
            (usage.unusable = 3 && usage.installed = 6 && usage.misses = 0 && usage.writes = 0)));

  run "two checks of the same sources give each theory one interface digest" (fun () ->
      let root, _ = fixture "graded-interface-determinism-" in
      let from_source () = fst (success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read:(read root) upper)) in
      let first = from_source () and second = from_source () in
      List.iter (fun name ->
          let digest = interface first name in
          check (Theory_name.to_string name ^ " has a digest") (Option.is_some digest);
          check (Theory_name.to_string name ^ " has the same digest in a separate check, whose constants are distinct")
            (digest = interface second name))
        [lower; middle; upper]);
  run "a theory's interface digest is the same in separate processes, cold, warm, and with every stamp moved" (fun () ->
      let root, directory = fixture "graded-interface-processes-" in
      let digests lines = List.map (fun (name, (digest, _)) -> name, digest) lines in
      let checked_from_source lines name = snd (List.assoc (Theory_name.to_string name) lines) in
      let cold = interface_child root directory "store" "plain" in
      check "the first process checks every theory from source, and each has a digest"
        (List.length cold = 3 && List.for_all (fun (_, (digest, checked)) -> digest <> "none" && checked) cold);
      let warm = interface_child root directory "store" "bump" in
      check "a second process installs the imports from their images"
        (not (checked_from_source warm lower) && not (checked_from_source warm middle));
      check "and, its stamps moved by other declarations first, gives every theory the same digest"
        (digests warm = digests cold);
      let bumped = interface_child root directory "cold" "bump" in
      check "as does a third, checking every theory from source after other declarations"
        (List.for_all (checked_from_source bumped) [lower; middle; upper] && digests bumped = digests cold);
      let here = fst (success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read:(read root) upper)) in
      check "and this process, which has declared many other constants"
        (List.map (fun name -> Theory_name.to_string name, Option.fold ~none:"none" ~some:Digest.BLAKE256.to_hex (interface here name))
           [lower; middle; upper]
         = digests cold));
  run "a theory installed from its image has its checked digest, and its importer the same results" (fun () ->
      let root, directory = fixture "graded-interface-image-" in
      let cold = with_store directory (fun store -> load store root upper) in
      with_store directory (fun store ->
          let warm = load store root upper in
          check "the imports were installed from their images"
            (not (source_checked warm lower) && not (source_checked warm middle));
          List.iter (fun name ->
              check (Theory_name.to_string name ^ " installed has the digest of its check from source")
                (Option.is_some (interface cold name) && interface warm name = interface cold name))
            [lower; middle];
          (* The importer was checked from source both times: once over its
             imports checked from source, once over them installed. *)
          check "the importer's own digest is the same over either" (interface warm upper = interface cold upper);
          check "and so are its warnings" (warned warm upper = warned cold upper);
          check "and its theorems" (same_theorem (theorem warm upper "notated") (theorem cold upper "notated"))));
  run "an importer's image serves an import rechecked with its interface unchanged, as a cold check would" (fun () ->
      let root, directory = fixture "graded-interface-keys-" in
      ignore (with_store directory (fun store -> load ~results:true store root upper));
      let edit old replacement text =
        let index = Option.get (Seq.find (fun index -> String.sub text index (String.length old) = old)
            (Seq.init (String.length text - String.length old + 1) Fun.id)) in
        String.sub text 0 index ^ replacement ^ String.sub text (index + String.length old) (String.length text - index - String.length old) in
      (* Another proof, and blank lines moving every command after the
         header, Middle's uses of Lower among them. *)
      write root lower (lower_text |> edit "show ?thesis by (exact given)\nqed" "show ?thesis using given by assumption\nqed"
                        |> edit "theory Lower where\n" "theory Lower where\n\n\n");
      with_store directory (fun store ->
          let warm = load ~results:true store root upper in
          let cold = fst (success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read:(read root) upper)) in
          check "the edited import is checked from source" (source_checked warm lower);
          check "its importer is installed from the image keyed by its interface" (not (source_checked warm middle));
          check "which has the interface a cold check of the edited sources gives"
            (Option.is_some (interface cold middle) && interface warm middle = interface cold middle);
          check "and links each name it uses to where the edited import now declares it"
            (occurrences warm middle = occurrences cold middle);
          check "and the root checked over it gives the cold check's warnings" (warned warm upper = warned cold upper);
          check "and theorems" (same_theorem (theorem warm upper "notated") (theorem cold upper "notated")));
      write root lower (edit "def later : prop where later = ⊤" "def later : prop where later = ⊥" lower_text);
      with_store directory (fun store ->
          let changed = load store root upper in
          check "an import whose definition changed has its importer checked again, not installed"
            ((checked changed middle).results <> [] && (I.usage store).installed = 0)));
  run "an interface digest changes with what importers see, and only with that" (fun () ->
      let root = temporary_directory "graded-interface-edits-" in
      let digest text =
        write root lower text;
        let loaded = fst (success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read:(read root) lower)) in
        Option.get (interface loaded lower) in
      let original = digest lower_text in
      let replace old replacement =
        let index = Option.get (Seq.find (fun index -> String.sub lower_text index (String.length old) = old)
            (Seq.init (String.length lower_text - String.length old + 1) Fun.id)) in
        String.sub lower_text 0 index ^ replacement
        ^ String.sub lower_text (index + String.length old) (String.length lower_text - index - String.length old) in
      List.iter (fun (what, text) -> check ("unchanged by " ^ what) (digest text = original))
        ["another proof of the same statement",
         replace "show ?thesis by (exact given)\nqed" "show ?thesis using given by assumption\nqed";
         "blank lines moving every command", replace "theory Lower where\n" "theory Lower where\n\n\n";
         "a longer proof moving the commands after it",
         replace "shows p\nby (exact h)" "shows p\nproof -\n  show ?thesis by (exact h)\nqed"];
      List.iter (fun (what, text) -> check ("changed by " ^ what) (digest text <> original))
        ["a simplification rule withdrawn", replace "declare identity_apply [simp]\n" "";
         "a notation's precedence", replace "\"⊞\" y:11 at 10" "\"⊞\" y:11 at 12";
         "a statement", replace "shows p ∨ ¬p by blast" "shows ¬p ∨ p by blast";
         "a lemma added", lower_text ^ "lemma extra: shows ⊤ by truth\n";
         "a definition", replace "def later : prop where later = ⊤" "def later : prop where later = ⊥"]);

  run "an image records the methods each theory's proofs called" (fun () ->
      let root, directory = fixture "graded-image-methods-" in
      let tried = Theory_name.of_string "Tried" in
      (* omega proves the first; it fails on the second, which has no
         arithmetic, and its alternative proves it: a failed call is a use
         of the method too. *)
      write root tried "theory Tried where\nlemma proved: shows ⊤ by omega\n\
                        lemma tried: fixes p : prop assumes h: p shows p ∨ ⊥ by (omega | (left; exact h))\n";
      let recorded name = List.find_map (fun (usage : I.proof_usage) ->
          if usage.theory = Theory_name.to_string name then Some usage.methods else None) (I.proof_usages ~directory ()) in
      let methods name = Option.map surface (recorded name) in
      let timing loaded name declaration =
        List.find_map (fun (result : Theory_document.result) ->
            let named (entity : Documentation.entity) = Ident.to_string entity.name = Theory_name.to_string name ^ "." ^ declaration in
            match result.timing with
            | Some timing when List.exists named result.declared -> Some timing.methods
            | Some _ | None -> None) (checked loaded name).results in
      let timed loaded name declaration = Option.map surface (timing loaded name declaration) in
      let cold = with_store directory (fun store ->
          let alone = load store root tried in
          check "a proof by omega alone names omega" (timed alone tried "proved" = Some ["omega"]);
          check "and the omega test it entered"
            (match timing alone tried "proved" with Some names -> List.mem "omega_test" names | None -> false);
          load store root upper) in
      check "a theory proved by simp records simp, among the others its proofs called"
        (match methods lower with
         | Some methods -> List.for_all (fun name -> List.mem name methods) ["simp"; "blast"; "exact"; "truth"]
         | None -> false);
      check "and only those" (methods middle = Some ["exact"; "refl"; "rule"; "simp"]);
      check "a theory proved by omega records omega, failed as it was" (methods tried = Some ["exact"; "left"; "omega"]);
      check "a macro is recorded by its canonical name, with the calls of its body"
        (match methods upper with Some methods -> List.mem "Lower.closing" methods && List.mem "truth" methods | None -> false);
      check "a command's timing names the methods its proof called" (timed cold middle "simplified" = Some ["simp"]);
      check "and the simplifier they entered"
        (match timing cold middle "simplified" with Some names -> List.mem "simplifier" names | None -> false);
      check "and every usage records seconds, read from the timings beside its image"
        (List.for_all (fun (usage : I.proof_usage) -> usage.proof_seconds >= 0. && Option.is_some usage.check_seconds)
           (I.proof_usages ~directory ())
         && timings directory = List.map timings_of (images directory));
      (* Each stored proof is said to have taken 7.777 seconds, which no
         proof of these theories takes when it runs. *)
      let read file = In_channel.with_open_bin (Filename.concat directory file) In_channel.input_all in
      let portable = List.map (fun file ->
          let obligations = List.filter_map (fun line -> match String.split_on_char ' ' line with
              | [offset; ordinal; _] -> Some (offset ^ " " ^ ordinal ^ " 7777\n")
              | _ -> None) (String.split_on_char '\n' (read file)) in
          let contents = String.concat "" ((string_of_int (7777 * List.length obligations) ^ "\n") :: obligations) in
          Out_channel.with_open_bin (Filename.concat directory file) (fun channel -> output_string channel contents);
          file, contents) (timings directory) in
      let before = List.map recorded [lower; middle; upper] in
      (* Another front end checks the theories with their proofs from the
         images, running none, and writes images of its own. *)
      let foreign = I.For_test.create ~secret ~frontend:"another front end" ~directory () in
      let elaborated = Fun.protect ~finally:(fun () -> I.close foreign) (fun () -> load foreign root upper) in
      check "no proof ran" (not (source_checked elaborated lower) && (I.usage foreign).writes = 3);
      check "the images written from proofs that did not run keep what the proofs used"
        (List.map recorded [lower; middle; upper] = before);
      check "as do the commands' timings" (timed elaborated middle "simplified" = Some ["simp"]);
      (* The root's proofs ran, as a requested root's always do. *)
      check "and the timings beside them keep how long each proof that did not run took when it ran"
        (let variants = List.filter (fun file -> not (List.mem_assoc file portable)) (timings directory) in
         let counterpart variant = List.find (fun (file, _) ->
             String.starts_with ~prefix:(Filename.chop_suffix file ".grt" ^ ".") variant) portable in
         let kept = List.filter (fun variant -> read variant = snd (counterpart variant)) variants in
         List.length variants = 3 && List.length kept = 2
         && List.for_all (fun variant -> List.mem variant kept || not (String.ends_with ~suffix:" 7777" (List.nth (String.split_on_char '\n' (read variant)) 1)))
              variants);
      (* A theory installed whole keeps its record; it writes nothing. *)
      with_store directory (fun store ->
          ignore (load store root upper);
          check "installed whole" ((I.usage store).installed = 2 && (I.usage store).writes = 0));
      check "and the record is unchanged" (List.map recorded [lower; middle; upper] = before);
      (* Timings are not sealed: what they say is what the usages report. *)
      List.iter (fun file ->
          Out_channel.with_open_bin (Filename.concat directory file) (fun channel -> output_string channel "1500\n"))
        (timings directory);
      check "the seconds reported are those the timings record"
        (List.for_all (fun (usage : I.proof_usage) -> usage.proof_seconds = 1.5) (I.proof_usages ~directory ())));

  run "a method records the engines it runs, which another method's engine may run too" (fun () ->
      let root, directory = fixture "graded-image-engines-" in
      let engines = Theory_name.of_string "Engines" in
      write root engines "theory Engines where\n\
                          def identity : prop → prop where identity x = x\n\
                          lemma identity_apply: fixes p : prop shows identity p = p by (simp add: identity.def)\n\
                          declare identity_apply [simp]\n\
                          lemma by_auto: fixes p : prop shows identity (identity p) = p by auto\n\
                          lemma by_clarsimp: fixes p : prop shows identity (identity p) = p by clarsimp\n\
                          lemma by_blast: fixes p q : prop shows p ∧ q ⇒ q ∧ p by blast\n";
      let loaded = with_store directory (fun store -> load store root engines) in
      let names declaration =
        List.find_map (fun (result : Theory_document.result) ->
            let named (entity : Documentation.entity) = Ident.to_string entity.name = "Engines." ^ declaration in
            match result.timing with
            | Some timing when List.exists named result.declared -> Some timing.methods
            | Some _ | None -> None) (checked loaded engines).results
        |> Option.value ~default:[] in
      check "a proof by auto that rewrites records the simplifier, with auto and the reasoner"
        (List.for_all (fun name -> List.mem name (names "by_auto")) ["auto"; "reasoner"; "simplifier"]
         && not (List.mem "simp" (names "by_auto")));
      check "a proof by clarsimp records the simplifier too"
        (List.for_all (fun name -> List.mem name (names "by_clarsimp")) ["clarsimp"; "reasoner"; "simplifier"]);
      check "a proof by blast that never simplifies records the tableau and not the simplifier"
        (List.mem "tableau" (names "by_blast") && not (List.mem "simplifier" (names "by_blast")));
      check "the theory's image records the engines of all its proofs"
        (match List.find_opt (fun (usage : I.proof_usage) -> usage.theory = "Engines") (I.proof_usages ~directory ()) with
         | Some usage -> List.for_all (fun name -> List.mem name usage.methods) ["simplifier"; "reasoner"; "tableau"]
         | None -> false));

  run "no engine is named as a built-in method" (fun () ->
      let methods = List.map fst Proof_method.documentation in
      check "the two vocabularies are disjoint" (List.for_all (fun name -> not (List.mem name methods)) engine_names);
      check "and each engine has its own name"
        (List.length (List.sort_uniq String.compare engine_names) = List.length Mechanism_usage.engines));

  run "what a proof used is not part of its theory's interface" (fun () ->
      let root, directory = fixture "graded-image-methods-interface-" in
      let replace old replacement =
        let index = Option.get (Seq.find (fun index -> String.sub lower_text index (String.length old) = old)
            (Seq.init (String.length lower_text - String.length old + 1) Fun.id)) in
        String.sub lower_text 0 index ^ replacement
        ^ String.sub lower_text (index + String.length old) (String.length lower_text - index - String.length old) in
      let methods () = List.find_map (fun (usage : I.proof_usage) ->
          if usage.theory = "Lower" then Some usage.methods else None) (I.proof_usages ~directory ()) in
      let before = with_store directory (fun store -> load store root upper) in
      let recorded = methods () in
      write root lower (replace "shows p ∨ ¬p by blast" "shows p ∨ ¬p by (omega | blast)");
      with_store directory (fun store ->
          let after = load store root upper in
          check "the edited theory records the method its proof now also calls"
            (methods () <> recorded && match methods () with Some methods -> List.mem "omega" methods | None -> false);
          check "with the interface digest it had" (Option.is_some (interface after lower) && interface after lower = interface before lower);
          check "so that its importers keep their images" (source_checked after lower && not (source_checked after middle))));

  (* {2 Packs}

     The images of a library packed into one index and a few segments,
     read without a file of their own, and every way a pack can be stale,
     altered or incomplete falling back to the loose images or the source. *)
  let every _ = true in
  let pack_directory directory = Filename.concat directory "packs" in
  let pack_files directory suffix =
    match Sys.readdir (pack_directory directory) with
    | exception Sys_error _ -> []
    | names -> Array.to_list names |> List.filter (fun file -> Filename.check_suffix file suffix && file.[0] <> '.')
               |> List.sort compare in
  let packed ?(library = "fixture") store =
    let packing = I.pack store ~library ~library_digest:"digest" ~member:every in
    match packing.pack_file with
    | Some file -> file
    | None -> failwith ("not packed: " ^ String.concat ", " packing.unpacked) in
  (* Load and pack the fixture, its images written by an earlier load and
     measured as [graded_cli pack] measures them. *)
  let packed_fixture prefix =
    let root, directory = fixture prefix in
    with_store directory (fun store -> ignore (load store root upper));
    let index = with_store directory (fun store -> ignore (load ~exactness:true store root upper); packed store) in
    root, directory, index in
  let refused_for store theory fragment =
    List.exists (fun (name, reason) -> contains name theory && contains reason fragment) (I.refusals store) in
  let alter path index =
    let text = In_channel.with_open_bin path In_channel.input_all in
    let index = if index < 0 then String.length text + index else index in
    Out_channel.with_open_bin path (fun channel ->
        output_string channel (String.mapi (fun at c -> if at = index then Char.chr (Char.code c lxor 1) else c) text)) in
  let remove_loose directory =
    Array.iter (fun file ->
        if Filename.check_suffix file ".gri" || Filename.check_suffix file ".grt" then Sys.remove (Filename.concat directory file))
      (Sys.readdir directory) in
  let cold root = fst (success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read:(read root) upper)) in

  run "a library's images are packed byte for byte and read without a file of their own" (fun () ->
      let root, directory, index = packed_fixture "graded-image-pack-" in
      let pack = Pack.read ~secret ~max_bytes:max_int index in
      check "the pack names its library and this build" ((Pack.header pack).library = "fixture"
                                                         && (Pack.header pack).trusted = Trusted_identity.digest
                                                         && (Pack.header pack).frontend = I.For_test.frontend ());
      check "a member for each image" (Pack.members pack = List.length (images directory) && Pack.members pack = 3);
      check "each member's payload is its loose image's, seal aside"
        (List.for_all (fun file ->
             let loose = In_channel.with_open_bin (Filename.concat directory file) In_channel.input_all in
             match Pack.find pack file with
             | Some rank -> Bytes.to_string (Pack.payload pack rank ~room:0) = String.sub loose 0 (String.length loose - 32)
             | None -> false) (images directory));
      check "each with its direct imports, by name"
        (List.exists (fun rank -> Pack.name pack rank = "Upper" && List.mem "Lower" (Pack.imports pack rank)
                                  && List.mem "Middle" (Pack.imports pack rank)) (List.init (Pack.members pack) Fun.id));
      let exportable name = List.map (Pack.exportable pack) (Pack.named pack name) in
      check "an import the measuring load installed that reads alike is recorded as read over its export view"
        (exportable "Middle" <> [] && List.for_all Fun.id (exportable "Middle"));
      check "but not one that defines a proof method, nor the root it checked rather than installed"
        (List.for_all not (exportable "Lower" @ exportable "Upper"));
      check "a load that measures nothing leaves every theory unmeasured"
        (with_store directory (fun store -> ignore (load store root upper); I.unmeasured store ~member:every)
         = ["Lower"; "Middle"; "Upper"]);
      (* Another build of the same images, by another user, in another store. *)
      let again = with_store directory (fun store -> ignore (load ~exactness:true store root upper); packed store) in
      check "packing the same images again gives the same identity" (Filename.basename again = Filename.basename index);
      let other_root, other_directory = fixture "graded-image-pack-other-" in
      let other_secret = String.make 32 'o' in
      let other = I.create ~secret:other_secret ~directory:other_directory () in
      let elsewhere = Fun.protect ~finally:(fun () -> I.close other) (fun () ->
          ignore (load other other_root upper); ignore (load ~exactness:true other other_root upper); packed other) in
      check "and so does another user's check of the same sources"
        (Pack.identity (Pack.read ~secret:other_secret ~max_bytes:max_int elsewhere) = Pack.identity pack);
      let usages () = List.map (fun (usage : I.proof_usage) -> usage.theory, usage.methods) (I.proof_usages ~directory ())
                      |> List.sort compare in
      let loose_usages = usages () in
      remove_loose directory;
      check "what each packed theory's proofs used is still reported from the pack"
        (loose_usages <> [] && usages () = loose_usages);
      with_store directory (fun store ->
          let opened = I.For_test.opened () in
          let loaded = load store root upper in
          check "with no loose image left, the imports are installed from the pack"
            (not (source_checked loaded lower) && not (source_checked loaded middle) && source_checked loaded upper);
          check "every image read came from the pack" ((I.usage store).packed = 3 && (I.usage store).hits = 3);
          check "opening its index and its one segment, and no file for any member" (I.For_test.opened () - opened = 2);
          check "the theorems are a check from source's"
            (same_theorem (theorem (cold root) lower "classical") (theorem loaded lower "classical"));
          check "the status names the pack"
            (match I.packs_used store with
             | [{library = "fixture"; members_read = 3; identity; _}] -> identity = Pack.identity pack
             | _ -> false)));

  (* A theory installed from a pack whose interface digest the pack gives
     has its facts' theorems admitted by the kernel when each is first read,
     and a search for the theorems concluding a term admits only the facts
     the image files under the term's symbol, finding the theorems, in the
     order, that reading every fact finds. *)
  run "a pack records its library's interface digest when every member has one" (fun () ->
      let top = Theory_name.of_string "Top" in
      let root, directory = fixture "graded-image-pack-interface-" in
      write root top "theory Top where\nimport Upper\n";
      let member name = not (String.equal name "Top") in
      (* As [graded_cli pack] loads a library: every theory an import, then
         measured as installed from its image. *)
      let measured () =
        with_store directory (fun store -> ignore (load store root top));
        with_store directory (fun store ->
            let loaded = load ~exactness:true store root top in
            loaded, I.pack store ~library:"fixture" ~library_digest:"digest" ~member) in
      let loaded, packing = measured () in
      let expected = Pack.library_interface_digest ~library:"fixture" ~view:Pack.theories_view
          (List.map (fun (name, imports) -> name, Option.get (interface loaded (Theory_name.of_string name)), imports)
             ["Upper", ["Middle"; "Lower"]; "Lower", []; "Middle", ["Lower"]]) in
      check "every member has an interface digest" (packing.uninterfaced = []);
      check "and the pack records the library's, over the theories' interface digests and their imports"
        (packing.library_interface = Some {Pack.view = Pack.theories_view; digest = expected}
         && Option.map (fun index -> Pack.interface_of (Pack.read ~secret ~max_bytes:max_int index)) packing.pack_file
            = Some packing.library_interface);
      check "the digest does not depend on the order theories are listed in"
        (Pack.library_interface_digest ~library:"fixture" ~view:Pack.theories_view
           (List.rev (List.map (fun (name, imports) -> name, Option.get (interface loaded (Theory_name.of_string name)), imports)
                        ["Upper", ["Lower"; "Middle"]; "Lower", []; "Middle", ["Lower"]])) = expected);
      check "but does on the library's name, the view and each import edge"
        (List.for_all (fun (library, view, upper_imports) ->
             Pack.library_interface_digest ~library ~view
               (List.map (fun (name, imports) -> name, Option.get (interface loaded (Theory_name.of_string name)), imports)
                  ["Upper", upper_imports; "Lower", []; "Middle", ["Lower"]]) <> expected)
            ["other", Pack.theories_view, ["Middle"; "Lower"]; "fixture", "public", ["Middle"; "Lower"];
             "fixture", Pack.theories_view, ["Middle"]]);
      write root lower (lower_text ^ "lemma proof_only: shows ⊤ by truth\n");
      let _, added = measured () in
      check "a new declaration changes it" (Option.is_some added.library_interface && added.library_interface <> packing.library_interface);
      write root lower (lower_text ^ "lemma proof_only: shows ⊤ by (blast | truth)\n");
      let _, reproved = measured () in
      check "an edit inside a proof does not" (reproved.library_interface = added.library_interface);
      (* A load that measures nothing takes no digest for the library's
         interface, even of the imports whose importers' images it looked up. *)
      let root, directory, _ = packed_fixture "graded-image-pack-interface-root-" in
      let unmeasured = with_store directory (fun store ->
          ignore (load store root upper); I.pack store ~library:"fixture" ~library_digest:"digest" ~member:every) in
      check "a pack with a member lacking an interface digest records no library interface"
        (unmeasured.uninterfaced = ["Lower"; "Middle"; "Upper"] && unmeasured.library_interface = None);
      let measured_root = with_store directory (fun store ->
          ignore (load ~exactness:true store root upper); I.pack store ~library:"fixture" ~library_digest:"digest" ~member:every) in
      check "while a measuring load takes the digest of the root it checks, too"
        (measured_root.uninterfaced = [] && Option.is_some measured_root.library_interface));

  run "a theory installed from a pack admits each fact when it is first read" (fun () ->
      let root, directory, _ = packed_fixture "graded-image-pack-lazy-" in
      with_store directory (fun store ->
          (* The import is shown over the join of what its own imports
             declare themselves; its importer joins its facts. *)
          let kept = ref None and imported = ref None in
          let on_checked name (checked : Theory_document.checked) =
            if Theory_name.equal name middle then imported := Some checked.source_checked;
            if Theory_name.equal name upper then kept := Some checked in
          let _, statuses = success (Theory_loader.check ~jobs:1 ~release:Theory_loader.Documents ~on_checked
                                       (Theory_loader.create ~verifier:(I.verifier store) ~vouched:(I.vouches store) base)
                                       ~read:(read root) upper) in
          I.drain store;
          check "every theory passes" (List.for_all (fun (_, status) -> status = Theory_loader.Passed) statuses);
          check "the import was installed from the pack" (!imported = Some false);
          let installed = (Option.get !kept).theory in
          let fact name = (Theory.fact installed (Ident.of_string name)).theorems in
          let admitted = Kernel.Image.admitted () in
          let first = fact "Middle.kept" in
          check "reading a fact admits its theorem" (Kernel.Image.admitted () = admitted + 1);
          check "reading it again admits nothing" (fact "Middle.kept" == first && Kernel.Image.admitted () = admitted + 1);
          let equation = match Kernel.conclusion (List.hd (fact "Lower.identity_apply")) with
            | conclusion -> (match snd (Syntax.strip_forall conclusion) with
                | Kernel.Application (head, _, _) -> head
                | (Kernel.Variable _ | Constant _ | Abstraction _) as body -> body) in
          let _, concluding = Theory.support_concluding installed in
          let before = Kernel.Image.admitted () in
          let found = List.of_seq (concluding equation) in
          let searched = Kernel.Image.admitted () - before in
          let applied theorem =
            let _, body = Syntax.strip_forall (Kernel.conclusion theorem) in
            match snd (Syntax.strip_implications body) with
            | Kernel.Application (head, _, _) -> Kernel.alpha_equal head equation
            | Kernel.Variable _ | Constant _ | Abstraction _ -> false in
          let _, theorems = Theory.support installed in
          let expected = List.filter applied (List.of_seq theorems) in
          check "the search finds the theorems concluding the term" (expected <> []);
          check "the same theorems in the same order as reading every fact" (List.equal ( == ) expected found);
          check "having admitted fewer theorems than reading every fact"
            (searched < Kernel.Image.admitted () - before)));

  run "a batch check reads only the header of an import its pack vouches for, and takes the pack's interface digest" (fun () ->
      let root, directory, index = packed_fixture "graded-image-pack-header-" in
      let pack = Pack.read ~secret ~max_bytes:max_int index in
      let member name = List.hd (Pack.named pack (Theory_name.to_string name)) in
      let source name = Result.get_ok (read root name) in
      let reference = cold root in
      check "each member records the digest of its source"
        (List.for_all (fun name -> Pack.source_digest pack (member name) = Digest.BLAKE256.string (Source.text (source name)))
           [lower; middle; upper]);
      check "and the interface digest of each theory imported, which a check from source gives"
        (Pack.interface pack (member lower) = Some (interface reference lower)
         && Pack.interface pack (member middle) = Some (interface reference middle)
         && Option.is_some (interface reference lower) && Pack.interface pack (member upper) = None);
      check "while the digest the measuring load took of every theory, the root's too, is recorded apart"
        (List.for_all (fun name -> Pack.measured pack (member name) = interface reference name) [lower; middle; upper]
         && Option.is_some (interface reference upper));
      (* A command-line check: imports released once their importers have them. *)
      let joined_facts = Hashtbl.create 4 in
      let batch ?(vouching = true) store =
        let documents = Hashtbl.create 4 in
        let on_checked name (checked : Theory_document.checked) =
          (* What the theory declares itself: an import installed over its
             header is shown over its imports' own declarations. *)
          let own (fact : Theory.fact) =
            String.starts_with ~prefix:(Theory_name.to_string name ^ ".") (Ident.to_string fact.name) in
          Hashtbl.replace joined_facts (Theory_name.to_string name, vouching)
            (List.exists (fun fact -> not (own fact)) (Theory.facts checked.theory));
          Hashtbl.replace documents name (List.length checked.document.commands, checked.source_checked,
                                          List.filter own (Theory.facts checked.theory)
                                          |> List.map (fun (fact : Theory.fact) -> Ident.to_string fact.name, List.map printed fact.theorems)
                                          |> List.sort compare) in
        let vouched = if vouching then Some (I.vouches store) else None in
        let _, statuses = success (Theory_loader.check ~jobs:1 ~release:Theory_loader.Documents ~on_checked
                                     (Theory_loader.create ~verifier:(I.verifier store) ?vouched base) ~read:(read root) upper) in
        I.drain store;
        check "every theory passes" (List.for_all (fun (_, status) -> status = Theory_loader.Passed) statuses);
        documents in
      let commands documents name = let count, _, _ = Hashtbl.find documents name in count in
      let facts documents name = let _, _, facts = Hashtbl.find documents name in facts in
      with_store directory (fun store ->
          check "the store vouches for each packed source, but not for an edited one"
            (I.vouches store lower (source lower) && I.vouches store middle (source middle)
             && not (I.vouches store upper (source upper))
             && not (I.vouches store lower (Source.make ~uri:"file:///Lower.grd" ~version:2 (lower_text ^ "\n")))));
      let whole = with_store directory (fun store -> batch ~vouching:false store) in
      with_store directory (fun store ->
          let headers = batch store in
          check "the imports are installed over their headers alone"
            (commands headers lower = 0 && commands headers middle = 0 && commands whole lower > 0 && commands whole middle > 0);
          check "the requested theory is read whole" (commands headers upper = commands whole upper);
          check "every theory declares what it does when read whole"
            (List.for_all (fun name -> facts headers name = facts whole name) [lower; middle; upper]);
          check "every import came from the pack" ((I.usage store).packed = 3);
          (* [Lower] defines a proof method, which no image reads without
             its imports, and [Middle] is installed over what [Lower]
             declares, without the facts of the joined imports. *)
          check "an import over its header holds what it declares, not the facts its imports join"
            (Hashtbl.find joined_facts ("Middle", true) = false && Hashtbl.find joined_facts ("Middle", false)
             && Hashtbl.find joined_facts ("Lower", true) && Hashtbl.find joined_facts ("Upper", true)));
      (* An edited import is read whole and checked; what it imports is still
         installed over its header. *)
      write root middle (middle_text ^ "lemma further: shows ⊤ by truth\n");
      with_store directory (fun store ->
          let edited = batch store in
          check "a stale member's theory is read whole and checked from source, its unchanged import over its header"
            (commands edited middle > 0 && commands edited lower = 0
             && (let _, checked, _ = Hashtbl.find edited middle in checked)));
      (* A load that keeps its documents, as an editor's does, reads every theory whole. *)
      with_store directory (fun store ->
          let loaded, _ = Theory_loader.load ~jobs:1 (Theory_loader.create ~verifier:(I.verifier store) ~vouched:(I.vouches store) base)
              ~read:(read root) upper |> success in
          I.drain store;
          check "a load keeping its documents reads every import whole"
            (List.length (checked loaded lower).document.commands > 0 && List.length (checked loaded middle).document.commands > 0)));

  run "a pack is refused for a theory without a current image, and another build's pack is not read" (fun () ->
      let root, directory = fixture "graded-image-pack-missing-" in
      with_store directory (fun store -> ignore (load store root upper));
      with_store directory (fun store ->
          ignore (load store root upper);
          (* An image names its theory after the magic line, the format and the key. *)
          let theory_of text = String.sub text 54 (Char.code text.[53]) in
          List.iter (fun file ->
              let image = Filename.concat directory file in
              if theory_of (In_channel.with_open_bin image In_channel.input_all) = "Middle" then Sys.remove image)
            (images directory);
          let packing = I.pack store ~library:"fixture" ~library_digest:"digest" ~member:every in
          check "nothing is written, naming the theory"
            (packing.pack_file = None && packing.unpacked = ["Middle"] && pack_files directory ".grp" = []));
      let other = I.For_test.create ~secret ~frontend:"another front end" ~directory () in
      Fun.protect ~finally:(fun () -> I.close other) (fun () -> ignore (load other root upper); ignore (packed other));
      with_store directory (fun store ->
          ignore (load store root upper);
          check "this front end reads no member of another front end's pack" ((I.usage store).packed = 0)));

  run "a stale member, an altered segment or index, or a missing segment falls back to loose images or the source" (fun () ->
      let expected root loaded =
        same_theorem (theorem (cold root) lower "classical") (theorem loaded lower "classical")
        && same_theorem (theorem (cold root) middle "excluded") (theorem loaded middle "excluded") in
      (* A stale member: an edited import gives every theory another key. *)
      let root, directory, _ = packed_fixture "graded-image-pack-stale-" in
      write root lower (lower_text ^ "def added : prop where added = ⊤\n");
      with_store directory (fun store ->
          let loaded = load store root upper in
          check "stale members are never read, nor any import installed"
            ((I.usage store).packed = 0 && (I.usage store).installed = 0 && source_checked loaded lower);
          check "and the theorems are the edited sources'" (expected root loaded));
      (* An altered segment, with and without the loose images. *)
      let root, directory, _ = packed_fixture "graded-image-pack-segment-" in
      let segment = Filename.concat (pack_directory directory) (List.hd (pack_files directory ".grs")) in
      alter segment 100;
      with_store directory (fun store ->
          let loaded = load store root upper in
          check "an altered member is refused and its loose image read"
            ((I.usage store).packed < 3 && (I.usage store).hits = 3 && not (source_checked loaded lower)
             && refused_for store "" "do not match its digest");
          check "with the theorems of the sources" (expected root loaded));
      remove_loose directory;
      with_store directory (fun store ->
          let loaded = load store root upper in
          check "without its loose image, the theory is checked from source"
            (List.exists (source_checked loaded) [lower; middle] && expected root loaded));
      (* An altered index: its canonical part, or its local part. *)
      List.iter (fun (what, offset, fragment) ->
          let root, directory, index = packed_fixture ("graded-image-pack-index-" ^ what ^ "-") in
          alter index offset;
          remove_loose directory;
          with_store directory (fun store ->
              let loaded = load store root upper in
              check (what ^ ": nothing is read from the altered pack")
                ((I.usage store).packed = 0 && List.for_all (source_checked loaded) [lower; middle; upper] && expected root loaded);
              check (what ^ ": the pack is refused") (refused_for store "packs" fragment)))
        ["canonical", 88 + 100, "root"; "local", -33, "seal"];
      (* A missing segment. *)
      let root, directory, _ = packed_fixture "graded-image-pack-no-segment-" in
      List.iter (fun file -> Sys.remove (Filename.concat (pack_directory directory) file)) (pack_files directory ".grs");
      with_store directory (fun store ->
          let loaded = load store root upper in
          check "a missing segment leaves the loose images to be read"
            ((I.usage store).packed = 0 && (I.usage store).hits = 3 && not (source_checked loaded lower) && expected root loaded
             && refused_for store "" "cannot be read")));

  run "housekeeping keeps the latest pack of a library, the one before it for an hour, and counts packs against the allowances" (fun () ->
      let root, directory, first = packed_fixture "graded-image-pack-housekeeping-" in
      write root upper (upper_text ^ "def added : prop where added = ⊤\n");
      let second = with_store directory (fun store -> ignore (load store root upper); ignore (load store root upper); packed store) in
      write root upper (upper_text ^ "def other : prop where other = ⊤\n");
      let third = with_store directory (fun store -> ignore (load store root upper); ignore (load store root upper); packed store) in
      check "three packs of one library" (List.length (pack_files directory ".grp") = 3
                                         && List.sort_uniq compare [first; second; third] |> List.length = 3);
      I.close (I.create ~secret ~directory ());
      check "the oldest is removed, the one before the latest kept within the hour"
        (List.map (Filename.concat (pack_directory directory)) (pack_files directory ".grp") = List.sort compare [second; third]);
      (* Two hours earlier, each file keeping its place in the order of writing. *)
      Array.iter (fun file ->
          let path = Filename.concat (pack_directory directory) file in
          let past = (Unix.stat path).st_mtime -. 7200. in
          Unix.utimes path past past)
        (Sys.readdir (pack_directory directory));
      I.close (I.create ~secret ~directory ());
      check "an hour after the latest was written, only it is kept"
        (List.map (Filename.concat (pack_directory directory)) (pack_files directory ".grp") = [third]);
      let named = (Option.get (Pack.summary ~max_bytes:max_int third)).summary_segments in
      check "with only the segments it names" (pack_files directory ".grs" = List.sort compare named);
      let loose = List.length (images directory) in
      I.close (I.create ~secret ~limits:{I.default_limits with max_files = loose} ~directory ());
      check "packs count against the allowances, and loose images are evicted to keep within them"
        (List.length (images directory) <= loose - 1 - List.length named && pack_files directory ".grp" <> []));

  (* {2 Signed images}

     A builder, with a secret of its own, publishes into a shared store; a
     client with this file's secret copies what a key it trusts signed. *)
  let builder_secret = String.make 32 'b' in
  let keys = temporary_directory "graded-image-keys-" in
  let key_pair name =
    let path = Filename.concat keys name in
    if Sys.command (Printf.sprintf "ssh-keygen -q -t ed25519 -N '' -C %s -f %s" name (Filename.quote path)) <> 0 then
      failwith "ssh-keygen could not make a key";
    let line = String.trim (In_channel.with_open_bin (path ^ ".pub") In_channel.input_all) in
    path, (match String.split_on_char ' ' line with algorithm :: encoded :: _ -> algorithm ^ " " ^ encoded | _ -> line) in
  let farm, farm_public = key_pair "farm" and _, other_public = key_pair "other" in
  let trusting ?revoked public = Builder_signature.parse ?revoked ~name:"list" ("ci@farm " ^ public ^ "\n") in
  let farm_trust = trusting farm_public in
  let publish ?(prover = Trusted_identity.digest) root shared =
    let store = I.create ~secret:builder_secret ~read:false ~directory:(Filename.concat root "builder") () in
    Fun.protect ~finally:(fun () -> I.close store) (fun () ->
        ignore (load store root upper);
        I.For_test.publish ~prover store ~signing_key:farm ~destination:shared) in
  let signed_fixture prefix =
    let root, directory = fixture prefix in
    let shared = Filename.concat root "shared" in
    root, directory, shared, publish root shared in
  let with_client ?(trust = farm_trust) ?(compare = false) shared directory action =
    let store = I.create ~secret ~trust ~shared:[shared] ~read:(not compare) ~compare ~directory () in
    Fun.protect ~finally:(fun () -> I.close store) (fun () -> action store) in
  let refused_for store theory fragment =
    List.exists (fun (name, reason) -> contains name theory && contains reason fragment) (I.refusals store) in
  (* The published image of a theory, from the index's own lines. *)
  let index_lines shared =
    let directory = Filename.concat shared "indexes" in
    Array.to_list (Sys.readdir directory)
    |> List.concat_map (fun file ->
        String.split_on_char '\n' (In_channel.with_open_bin (Filename.concat directory file) In_channel.input_all)
        |> List.filter_map (fun line -> match String.split_on_char ' ' line with
            | ["image"; image; digest; theory] -> Some (theory, (image, digest))
            | _ -> None)) in
  let published shared theory = Filename.concat shared (fst (List.assoc (Theory_name.to_string theory) (index_lines shared))) in
  let rewrite path edit =
    let text = In_channel.with_open_bin path In_channel.input_all in
    Out_channel.with_open_bin path (fun channel -> output_string channel (edit text)) in
  let flip_last text = String.mapi (fun index c -> if index = String.length text - 1 then Char.chr (Char.code c lxor 1) else c) text in
  (* An index the farm signs, in the documented format, of these lines. *)
  let sign_index ?(prover = Trusted_identity.digest) shared lines =
    let message = String.concat "" (("graded-image-index 1\nprover " ^ prover ^ "\n")
                                    :: List.map (fun (theory, (image, digest)) -> Printf.sprintf "image %s %s %s\n" image digest theory) lines) in
    let signature = Builder_signature.sign ~key_file:farm message in
    let path = List.fold_left Filename.concat shared ["indexes"; Digest.BLAKE256.to_hex (Digest.BLAKE256.string message) ^ ".index"] in
    Out_channel.with_open_bin path (fun channel -> output_string channel (message ^ signature)) in

  run "a builder's signed images install on a machine that trusts its key, naming the builder" (fun () ->
      let root, directory, shared, publication = signed_fixture "graded-image-signed-" in
      check "every image is published under one signed index"
        (publication.published = 3 && publication.foreign = 0 && Option.is_some publication.index
         && Sys.file_exists (Filename.concat shared "graded-shared-images"));
      let cold = fst (success (Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read:(read root) upper)) in
      with_client shared directory (fun store ->
          let loaded = load store root upper in
          check "the imports are installed from the signed images, the requested root checked"
            (not (source_checked loaded lower) && not (source_checked loaded middle) && source_checked loaded upper);
          check "with the theorems a check from source proves"
            (same_theorem (theorem cold lower "classical") (theorem loaded lower "classical"));
          check "every image was copied into the client's store" ((I.usage store).copied = 3 && List.length (images directory) = 3);
          check "the two installed theories are counted for the builder, by the trust list's name and key"
            (match I.trusted store with
             | [{builder = "ci@farm"; public_key; fingerprint; theories = 2}] ->
                 public_key = farm_public && contains fingerprint "SHA256:"
             | _ -> false);
          let module J = Graded_wire.Json in
          check "the status names the builder"
            (match J.member "trusted" (I.json store) with
             | J.Array [entry] -> J.member "builder" entry = J.String "ci@farm" && J.member "theories" entry = J.integer 2
             | _ -> false));
      with_client shared directory (fun store ->
          ignore (load store root upper);
          check "a later process reads its own copies, still naming the builder"
            ((I.usage store).hits = 3 && (I.usage store).copied = 0
             && List.map (fun (use : I.builder_use) -> use.theories) (I.trusted store) = [2]));
      with_client shared directory (fun store ->
          check "a client does not publish again what a builder signed"
            ((I.publish (ignore (load store root upper); store) ~signing_key:farm
                ~destination:(Filename.concat root "republished")).foreign = 3)));

  run "without trust in the signing key, signed images are refused and checked from source" (fun () ->
      let root, directory, shared, _ = signed_fixture "graded-image-unsigned-" in
      Unix.mkdir directory 0o700;
      List.iter (fun (what, trust) ->
          with_client ~trust shared (Filename.concat directory what) (fun store ->
              let loaded = load store root upper in
              check (what ^ ": every theory checked from source")
                (List.for_all (source_checked loaded) [lower; middle; upper] && (I.usage store).copied = 0
                 && I.trusted store = []);
              check (what ^ ": the index is refused") (refused_for store "indexes" "not a trusted builder's")))
        ["no-builder", Builder_signature.none; "another-key", trusting other_public]);

  run "revoking a key withdraws the images it signed, copies included" (fun () ->
      let root, directory, shared, _ = signed_fixture "graded-image-revoked-" in
      with_client shared directory (fun store -> ignore (load store root upper));
      with_client ~trust:(trusting ~revoked:(farm_public ^ "\n") farm_public) shared directory (fun store ->
          let loaded = load store root upper in
          check "the copies are refused and every theory checked from source"
            (List.for_all (source_checked loaded) [lower; middle; upper] && refused_for store "Lower" "does not trust");
          check "and the shared index is refused too" (refused_for store "indexes" "revoked"));
      with_client shared directory (fun store ->
          ignore (load store root upper);
          check "the images written again are this user's own, crediting no builder"
            ((I.usage store).hits = 3 && I.trusted store = [])));

  run "a store that trusts no builder, as with GRADED_SIGNED_IMAGES=off, reads none of its copies of signed images" (fun () ->
      let root, directory, shared, _ = signed_fixture "graded-image-no-signed-" in
      with_client shared directory (fun store ->
          ignore (load store root upper);
          check "the trusting client copied every image" ((I.usage store).copied = 3));
      let store = I.create ~secret ~directory () in
      Fun.protect ~finally:(fun () -> I.close store) (fun () ->
          let loaded = load store root upper in
          check "every theory is checked from source, crediting no builder"
            (List.for_all (source_checked loaded) [lower; middle; upper] && I.trusted store = [] && (I.usage store).copied = 0);
          check "each copy refused for its builder" (refused_for store "Lower" "does not trust")));

  run "a changed image, a moved image or an altered index is refused" (fun () ->
      let root, directory, shared, _ = signed_fixture "graded-image-tampered-" in
      rewrite (published shared lower) flip_last;
      let middle_image = published shared middle in
      Sys.rename (published shared upper) middle_image;
      with_client shared directory (fun store ->
          let loaded = load store root upper in
          check "the changed and the moved image are checked from source"
            (source_checked loaded lower && source_checked loaded middle && (I.usage store).copied = 0);
          check "each refused as vouched for by no signed index"
            (refused_for store "Lower" "no index a trusted builder signed" && refused_for store "Middle" "no index"));
      let root, directory, shared, _ = signed_fixture "graded-image-altered-index-" in
      let indexes = Filename.concat shared "indexes" in
      (* A theory renamed in the signed text, its signature left alone. *)
      Array.iter (fun file -> rewrite (Filename.concat indexes file) (fun text ->
          let at = Option.get (List.find_map (fun index ->
              if String.sub text index 6 = "Upper\n" then Some index else None) (List.init (String.length text - 6) Fun.id)) in
          String.sub text 0 at ^ "Vpper\n" ^ String.sub text (at + 6) (String.length text - at - 6))) (Sys.readdir indexes);
      with_client shared directory (fun store ->
          let loaded = load store root upper in
          check "an altered index admits nothing" (List.for_all (source_checked loaded) [lower; middle; upper]);
          check "since its name is no longer its digest" (refused_for store "indexes" "not the digest of its text")));

  run "images another kernel checked, or keyed to other imports, are not admitted" (fun () ->
      let root, directory = fixture "graded-image-other-prover-" in
      let shared = Filename.concat root "shared" in
      ignore (publish ~prover:(String.make 64 '0') root shared);
      with_client shared directory (fun store ->
          let loaded = load store root upper in
          check "every theory checked from source" (List.for_all (source_checked loaded) [lower; middle; upper]);
          check "the index refused for its prover" (refused_for store "indexes" "another build of the kernel"));
      let root, directory, shared, _ = signed_fixture "graded-image-other-imports-" in
      write root lower (lower_text ^ "def added : prop where added = ⊤\n");
      with_client shared directory (fun store ->
          let loaded = load store root upper in
          check "a changed import gives every theory another key, which no published image has"
            (List.for_all (source_checked loaded) [lower; middle; upper] && (I.usage store).copied = 0)));

  run "comparing signed images with fresh checks finds agreement, and reports a changed record" (fun () ->
      let root, directory, shared, _ = signed_fixture "graded-image-compare-" in
      invalid_with "comparing requires reading none" "a theory image store that compares signed images reads none"
        (fun () -> I.create ~secret ~trust:farm_trust ~shared:[shared] ~compare:true ~directory ());
      with_client ~compare:true shared directory (fun store ->
          let loaded = load store root upper in
          check "every theory checked from source" (List.for_all (source_checked loaded) [lower; middle; upper]);
          check "every signed image agrees with its fresh check" (I.comparisons store = (3, [])));
      (* The farm signs a Lower whose record differs from what it means. *)
      let lower_image = published shared lower in
      rewrite lower_image flip_last;
      let digest = Digest.BLAKE256.to_hex (Digest.BLAKE256.file lower_image) in
      sign_index shared [Theory_name.to_string lower, (Filename.basename lower_image, digest)];
      with_client ~compare:true shared (Filename.concat root "compared") (fun store ->
          ignore (load store root upper);
          match I.comparisons store with
          | 3, [difference] ->
              check "the changed record is a difference, named with its signer"
                (difference.differing = "Lower" && difference.signer = "ci@farm" && contains difference.reason "record")
          | compared, differences ->
              check (Printf.sprintf "one difference among three (%d, %d)" compared (List.length differences)) false));

  (* {2 Signed packs}

     The builder publishes the pack of the fixture into the shared store;
     a client copies what a key it trusts signed and reads its copy. *)
  let publish_pack ?(prover = Trusted_identity.digest) root shared =
    let store = I.create ~secret:builder_secret ~read:false ~directory:(Filename.concat root "builder") () in
    Fun.protect ~finally:(fun () -> I.close store) (fun () ->
        ignore (load store root upper);
        I.For_test.publish_pack ~prover store ~library:"fixture" ~library_digest:"digest" ~member:every ~signing_key:farm
          ~destination:shared) in
  let signed_pack_fixture prefix =
    let root, directory = fixture prefix in
    let shared = Filename.concat root "shared" in
    root, directory, shared, publish_pack root shared in
  let shared_files shared suffix = pack_files shared suffix |> List.map (Filename.concat (pack_directory shared)) in
  let copies directory = pack_files directory ".grp" |> List.map (Filename.concat (pack_directory directory)) in
  let copied_by directory =
    List.map (fun index -> Pack.copied (Pack.read ~secret ~max_bytes:max_int index)) (copies directory) in
  let from_source loaded = List.for_all (source_checked loaded) [lower; middle; upper] in

  run "a builder's signed pack is copied and read on a machine that trusts its key, naming the builder" (fun () ->
      let root, directory, shared, publication = signed_pack_fixture "graded-pack-signed-" in
      check "the pack is published with its segments, its theories all the builder's own"
        (publication.pack_members = 3 && publication.foreign_theories = [] && publication.unpacked = []
         && List.length (shared_files shared ".grp") = 1 && shared_files shared ".grs" <> []
         && Sys.file_exists (Filename.concat shared "graded-shared-images"));
      with_client shared directory (fun store ->
          let loaded = load store root upper in
          check "the imports are installed from the copied pack, the requested root checked"
            (not (source_checked loaded lower) && not (source_checked loaded middle) && source_checked loaded upper);
          check "with the theorems a check from source proves"
            (same_theorem (theorem (cold root) lower "classical") (theorem loaded lower "classical"));
          check "every image read came from the pack, and no loose image was copied"
            ((I.usage store).packed = 3 && (I.usage store).copied = 0);
          check "the copy is this store's, naming the builder"
            (match copied_by directory with
             | [Some (Pack.Signed {builder = "ci@farm"; public_key; _})] -> public_key = farm_public
             | _ -> false);
          check "the installed theories are counted for the builder"
            (List.map (fun (use : I.builder_use) -> use.builder, use.theories) (I.trusted store) = ["ci@farm", 2]);
          check "the status names the pack's builder"
            (match I.packs_used store with
             | [{signed_by = Some "ci@farm"; members_read = 3; _}] -> true
             | _ -> false));
      with_client shared directory (fun store ->
          ignore (load store root upper);
          check "a later process reads its copy without copying again"
            ((I.usage store).packed = 3 && List.length (copies directory) = 1)));

  run "without trust in the signing key for packs, a signed pack is refused and nothing copied" (fun () ->
      let root, directory, shared, _ = signed_pack_fixture "graded-pack-unsigned-" in
      Unix.mkdir directory 0o700;
      let images_only = Builder_signature.parse ~name:"list" ("ci@farm namespaces=\"graded-image-index\" " ^ farm_public ^ "\n") in
      List.iter (fun (what, trust, reason) ->
          let directory = Filename.concat directory what in
          with_client ~trust shared directory (fun store ->
              let loaded = load store root upper in
              check (what ^ ": every theory checked from source")
                (from_source loaded && (I.usage store).packed = 0 && I.trusted store = [] && copies directory = []);
              check (what ^ ": the pack is refused") (refused_for store "packs" reason)))
        ["no-builder", Builder_signature.none, "not a trusted builder's";
         "another-key", trusting other_public, "not a trusted builder's";
         "images-only", images_only, "does not let the signing key sign"]);

  run "revoking a key withdraws the pack it signed, copies included, as a store trusting no builder does" (fun () ->
      let root, directory, shared, _ = signed_pack_fixture "graded-pack-revoked-" in
      with_client shared directory (fun store ->
          ignore (load store root upper);
          check "the trusting client read the copied pack" ((I.usage store).packed = 3));
      with_client ~trust:(trusting ~revoked:(farm_public ^ "\n") farm_public) shared directory (fun store ->
          let loaded = load store root upper in
          check "the revoked builder's members are refused and their theories checked from source"
            (source_checked loaded lower && source_checked loaded middle && (I.usage store).packed = 0
             && refused_for store "Lower" "does not trust"));
      let root, directory, shared, _ = signed_pack_fixture "graded-pack-no-signed-" in
      with_client shared directory (fun store -> ignore (load store root upper));
      (* As with GRADED_SIGNED_IMAGES=off: no trust and no shared store. *)
      let store = I.create ~secret ~directory () in
      Fun.protect ~finally:(fun () -> I.close store) (fun () ->
          let loaded = load store root upper in
          check "a store that trusts no builder reads none of its copied pack"
            (source_checked loaded lower && source_checked loaded middle && (I.usage store).packed = 0 && I.trusted store = []
             && refused_for store "Lower" "does not trust"));
      ignore shared);

  run "an altered member, an altered or re-signed index, or a renamed index of a published pack is refused" (fun () ->
      let refused_copy prefix tamper fragment =
        let root, directory, shared, _ = signed_pack_fixture prefix in
        tamper shared;
        with_client shared directory (fun store ->
            let loaded = load store root upper in
            check (prefix ^ ": nothing is copied and every theory is checked from source")
              (from_source loaded && copies directory = [] && (I.usage store).packed = 0);
            check (prefix ^ ": the pack is refused") (refused_for store "packs" fragment)) in
      refused_copy "graded-pack-altered-segment-" (fun shared -> alter (List.hd (shared_files shared ".grs")) 100)
        "does not match its digest";
      refused_copy "graded-pack-altered-index-" (fun shared -> alter (List.hd (shared_files shared ".grp")) (88 + 100))
        "does not match its root";
      refused_copy "graded-pack-renamed-index-" (fun shared ->
          let index = List.hd (shared_files shared ".grp") in
          Sys.rename index (Filename.concat (Filename.dirname index) (String.make 64 'a' ^ ".grp")))
        "its name is not its identity";
      (* Another pack, consistent in itself, under the first pack's signature. *)
      refused_copy "graded-pack-resigned-" (fun shared ->
          let armour = "-----BEGIN SSH SIGNATURE-----" in
          let signature text =
            let rec find at = if String.sub text at (String.length armour) = armour then at else find (at - 1) in
            let at = find (String.length text - String.length armour) in
            String.sub text 0 at, String.sub text at (String.length text - at) in
          let first = List.hd (shared_files shared ".grp") in
          let _, first_signature = signature (In_channel.with_open_bin first In_channel.input_all) in
          let root = Filename.dirname shared in
          write root upper (upper_text ^ "def added : prop where added = ⊤\n");
          ignore (publish_pack root shared);
          Sys.remove first;
          let second = List.hd (shared_files shared ".grp") in
          let body, own = signature (In_channel.with_open_bin second In_channel.input_all) in
          let grown = String.length first_signature - String.length own in
          (* The preamble gives the signature's length. *)
          let body = Bytes.of_string body in
          Bytes.set_int64_le body 80 (Int64.add (Bytes.get_int64_le body 80) (Int64.of_int grown));
          Out_channel.with_open_bin second (fun channel ->
              output_bytes channel body; output_string channel first_signature))
        "");

  run "packs another kernel checked, or keyed to other imports, are not admitted" (fun () ->
      let root, directory = fixture "graded-pack-other-prover-" in
      let shared = Filename.concat root "shared" in
      ignore (publish_pack ~prover:(String.make 64 '0') root shared);
      with_client shared directory (fun store ->
          let loaded = load store root upper in
          check "every theory checked from source" (from_source loaded && copies directory = []);
          check "the pack refused for its prover" (refused_for store "packs" "another build of the kernel"));
      let root, directory, shared, _ = signed_pack_fixture "graded-pack-other-imports-" in
      write root lower (lower_text ^ "def added : prop where added = ⊤\n");
      with_client shared directory (fun store ->
          let loaded = load store root upper in
          check "a changed import gives every theory another key, which no member has"
            (from_source loaded && (I.usage store).packed = 0)));

  run "comparing a signed pack's members with fresh checks finds agreement" (fun () ->
      let root, directory, shared, _ = signed_pack_fixture "graded-pack-compare-" in
      with_client ~compare:true shared directory (fun store ->
          let loaded = load store root upper in
          check "every theory checked from source" (from_source loaded);
          check "every member agrees with its fresh check" (I.comparisons store = (3, []));
          check "the members compared came from the copied pack"
            (match copied_by directory with [Some (Pack.Signed {builder = "ci@farm"; _})] -> true | _ -> false)));

  run "the store holds the only authority to admit stored theorems" (fun () ->
      let _, directory = fixture "graded-image-authority-" in
      with_store directory ignore;
      fails_with "nothing else can claim it" "image: the authority to admit stored theorems is already held"
        (fun () -> Kernel.Image.claim ()));

  run "disabling images in the kernel makes every theory check from source" (fun () ->
      let root, directory = fixture "graded-image-disabled-" in
      with_store directory (fun store -> ignore (load store root upper));
      Kernel.Image.disable ();
      with_store directory (fun store ->
          let loaded = load store root upper in
          check "no session, no image, every proof from source"
            ((I.usage store).theories = 0 && List.for_all (source_checked loaded) [lower; middle; upper])));
  finish ()
