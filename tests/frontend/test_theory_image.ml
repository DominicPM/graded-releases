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

let load ?whole ?results store root name =
  let loaded, _ = Theory_loader.load ~jobs:1 (Theory_loader.create ~verifier:(I.verifier ?whole ?results store) base)
      ~read:(read root) name |> success in
  I.drain store;
  loaded

let checked loaded name = Option.get (List.assoc name (Theory_loader.entries loaded)).Theory_loader.checked
let source_checked loaded name = (checked loaded name).source_checked

let images directory =
  Sys.readdir directory |> Array.to_list |> List.filter (fun file -> Filename.check_suffix file ".gri") |> List.sort compare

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

(* What a page links of a theory: each occurrence a command reports, the
   place it names and what it names. *)
let occurrences loaded name =
  List.map (fun (result : Theory_document.result) ->
      List.map (fun (o : Parser.occurrence) -> Source.uri o.range.source, o.range.start, o.range.stop, o.kind) result.occurrences)
    (checked loaded name).results

let () =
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
          check "one private image per theory and no temporary"
            (List.length (images directory) = 3
             && List.for_all (fun file -> (Unix.stat (Filename.concat directory file)).st_perm = 0o600) (images directory)
             && Array.for_all (fun file -> Filename.check_suffix file ".gri") (Sys.readdir directory))));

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
      check "writing the image transported none of them"
        (List.for_all (underived cold.theory) transported);
      check "the image is the same bytes once they are transported" (String.equal before (encoded cold));
      with_store directory (fun store ->
          let loaded = load store root uses in
          check "the theory was installed whole from its image" ((I.usage store).installed = 1);
          let installed = (checked loaded carried).theory in
          check "installing it transported none of them" (List.for_all (underived installed) transported);
          check "citing one transports it, as the check did"
            (List.for_all (fun name ->
                 List.for_all2 same_theorem (theorems cold.theory name) (theorems installed name)) transported);
          check "and transports it once" (List.for_all (fun name -> not (underived installed name)) transported);
          let citing = load store root cites in
          check "an importer of the installed theory cites each by its place"
            (source_checked citing cites && (I.usage store).installed = 2)));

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
                (same_theorem (theorem original name declaration) (theorem loaded name declaration)))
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
          check "the changed theory and its importers miss and check from source"
            (usage.misses = 3 && usage.hits = 0 && usage.from_image = 0
             && List.for_all (source_checked loaded) [lower; middle; upper]);
          check "each is written under its new key" (usage.writes = 3 && List.length (images directory) = 6)));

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
