(** Source methods remain untrusted across imports, edits and tactic failures. *)
open Graded
open Graded_host
open Check

let bootstrap = Bootstrap.create ()

let base = Foundation.create bootstrap

(* The theories here import no prelude, so a datatype standing for any
   type gives a constructor an argument: an enumeration numbers its
   constructors by the prelude's natural numerals. *)

let config = Ml_compile.development ~directory:(Unix.realpath (built "../src")) ()

(* Compiling and initialising an extension is not what these tests time. *)
let backend = Ml_document.backend ~timeout:patience config

let source ?(version = 1) name text = Source.make ~uri:("file:///" ^ name ^ ".grd") ~version text

let load ?jobs ?state files name =
  let read name = match List.assoc_opt (Theory_name.to_string name) files with
    | Some source -> Ok source | None -> Error "missing test theory" in
  let state = match state with Some state -> state | None -> Theory_loader.create base in
  Theory_loader.load ?jobs ~backend state ~read (Theory_name.of_string name)

let proved entry name =
  let theorem = List.hd (Theory.fact entry.Theory_loader.theory (Ident.of_string name)).theorems in
  check "proof is closed" (Kernel.hypotheses theorem = [] && (let context, _, _, _ = Kernel.destruct_theorem theorem in context = []));
  check "proof is constructive" (Kernel.grade theorem = World.intuitionistic);
  theorem

let tools = {|
theory Tools where import Foundation

ML Counter : {
  val count : unit -> int
  val hit : Extension.method_
} = {
  let calls = ref 0

  let count () = !calls

  let hit _connection goal =
    incr calls;
    snd (List.hd goal.Extension.assumptions)
}

method hit = Counter.hit

lemma (at grade I) first: shows p ⇒ p by (intro; hit)


|}

let example imports = "theory Example where\n" ^ String.concat "\n" (List.map (fun name -> "import " ^ name) (String.split_on_char ' ' imports)) ^ "\n" ^ {|
ML Observer : { val observe : Extension.method_ } = {
  let observed = Tools.Counter.count ()

  let observe _connection goal =
    if observed <> 0 then failwith "ancestor proof state leaked into a private session";
    snd (List.hd goal.Extension.assumptions)
}

method observe = Observer.observe

lemma (at grade I) identity: shows p ⇒ p by (intro; observe)
|}

let () =
  run "source ML imports initialise fresh private state" (fun () ->
      let files = ["Tools", source "Tools" tools; "Example", source "Example" (example "Tools")] in
      let cache, entry = load files "Example" |> success in
      ignore (proved entry "Example.identity");
      let document = Option.get (Theory_loader.checked entry) in
      check "private state prevents prefix caching" (not document.reusable && document.reused = 0);
      let files = ("Example", source ~version:2 "Example" (example "Tools" ^ "\n// edited")) :: List.remove_assoc "Example" files in
      let _, edited = load ~state:cache files "Example" |> success in
      ignore (proved edited "Example.identity");
      check "edits reconstruct the closure" (edited.theory != entry.theory));

  run "import order does not choose a worker initialisation order" (fun () ->
      let extra = source "Extra" "theory Extra where import Foundation \nML Empty : { val value : int } = { let value = 42 }\n" in
      let check_order imports =
        load ["Tools", source "Tools" tools; "Extra", extra; "Example", source "Example" (example imports)] "Example"
        |> success |> snd |> fun entry -> proved entry "Example.identity" in
      let left = check_order "Tools Extra" and right = check_order "Extra Tools" in
      check "same checked proposition" (Kernel.alpha_equal (Kernel.conclusion left) (Kernel.conclusion right)));

  run "quoted facts capture the declaration context" (fun () ->
      let text = {|
theory Example where import Foundation

lemma earlier: shows ⊤ by truth

ML Quoted : { val prove : Extension.method_ } = {
  let earlier = @{thm earlier}

  let prove _connection _goal = earlier
}

method quoted = Quoted.prove

lemma (at grade I) later: shows ⊤ by quoted


|} in
      ignore (load ["Example", source "Example" text] "Example" |> success |> snd |> fun entry -> proved entry "Example.later");
      let marker = "@{thm earlier}" in
      let offset = Option.get (Text.find text marker) in
      let text = String.sub text 0 offset ^ "@{thm later}" ^
          String.sub text (offset + String.length marker) (String.length text - offset - String.length marker) in
      match load ["Example", source "Example" text] "Example" with
      | Ok _ -> check "forward quotation rejected" false
      | Error diagnostic -> check "quotation range retained" (Source.slice diagnostic.primary = "later"));

  run "method arguments are elaborated in their invocation context" (fun () ->
      let prefix = {|
theory Example where import Foundation

ML Arguments : { val supplied : Extension.method_ } = {
  let supplied connection goal =
    match goal.Extension.arguments with
    | [Extension.Term term] -> Kernel.reflexivity connection goal.context term
    | [Extension.Facts [theorem]] -> theorem
    | [Extension.Facts facts; Extension.Term term] when List.length facts > 1 ->
        Kernel.reflexivity connection goal.context term
    | _ -> failwith "expected a term, one theorem, or a fact bundle and a term"
}

method supplied = Arguments.supplied

lemma (at grade I) earlier: shows ⊤ by truth

|} in
      let body = {|
lemma (at grade I) later: shows ⊤ by supplied earlier

lemma (at grade I) reflexive: shows (n:nat) = n by (intro; supplied (n))

lemma (at grade I) bundled: shows (n:nat) = n
  by (intro; supplied Prelude.Nat.peano_rewrites (n))

lemma (at grade I) local_fact: shows p ⇒ p
proof
  fix p : prop
  assume premise : p
  show p by supplied premise
qed
|} in
      let _, entry = load ["Example", source "Example" (prefix ^ body)] "Example" |> success in
      List.iter (fun name -> ignore (proved entry ("Example." ^ name))) ["later"; "reflexive"; "bundled"; "local_fact"];
      List.iter (fun (proof, fragment) ->
          let input = source "Example" (prefix ^ "lemma invalid: shows ⊤ by " ^ proof ^ "\n") in
          match load ["Example", input] "Example" with
          | Ok _ -> check ("invalid argument rejected before invocation: " ^ proof) false
          | Error diagnostic -> check ("argument retains its exact original source: " ^ proof)
              (diagnostic.primary.source == input && Source.slice diagnostic.primary = fragment))
        ["supplied missing", "missing"; "supplied (⊤ Zero)", "Zero"]);

  run "failed methods preserve worker state for alternatives" (fun () ->
      let text = {|
theory Example where import Foundation

ML Attempt : { val once : Extension.method_ } = {
  let count = ref 0

  let once _connection goal =
    incr count;
    if !count = 1 then failwith "try another method";
    snd (List.hd goal.Extension.assumptions)
}

method once = Attempt.once

lemma (at grade I) first: shows p ⇒ p by (intro; (once | assumption))

lemma (at grade I) second: shows p ⇒ p by (intro; once)


|} in
      ignore (load ["Example", source "Example" text] "Example" |> success |> snd |> fun entry -> proved entry "Example.second"));

  run "any exception from a method is an ordinary failure" (fun () ->
      let text = {|
theory Example where import Foundation

lemma earlier: shows ⊤ by truth

ML Broken : { val raises : Extension.method_ val truth : Extension.method_ } = {
  let raises _connection _goal = raise Not_found

  let earlier = @{thm earlier}

  let truth _connection _goal = earlier
}

method broken = Broken.raises

method checked_truth = Broken.truth

lemma (at grade I) alternative: shows ⊤ by (broken | checked_truth)

lemma (at grade I) attempted: shows ⊤ by (try broken; checked_truth)

lemma (at grade I) failing: shows ⊤ by broken


|} in
      match load ["Example", source "Example" text] "Example" with
      | Ok _ -> check "a raising method cannot prove" false
      | Error diagnostic ->
          check_eq "raised exception reported" ~show:Fun.id "Not_found" diagnostic.message;
          check_eq "reported at the final call" ~show:Fun.id "broken" (Source.slice diagnostic.primary));

  run "an exception from an initialiser names the exception" (fun () ->
      let text = "theory Example where import Foundation \nML Init : {} = { let () = invalid_arg \"bad initial state\" }\n" in
      match load ["Example", source "Example" text] "Example" with
      | Ok _ -> check "a raising initialiser is rejected" false
      | Error diagnostic ->
          check_eq "initialiser exception reported" ~show:Fun.id
            "extension.execution: OCaml initialiser raised Invalid_argument(\"bad initial state\")"
            ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message);
          check_eq "reported at the ML block" ~show:Fun.id "ML" (String.sub (Source.slice diagnostic.primary) 0 2));

  run "worker output explains failed methods and exits" (fun () ->
      let text = {|
theory Example where import Foundation

ML Noisy : { val refuse : Extension.method_ val quit : Extension.method_ } = {
  let refuse _connection _goal =
    print_endline "printed before refusing";
    failwith "refused"

  let quit _connection _goal =
    prerr_endline "leaving now";
    exit 3
}

method refuse = Noisy.refuse

method quit = Noisy.quit

lemma (at grade I) refused: shows ⊤ by refuse


|} in
      let failure text = match load ["Example", source "Example" text] "Example" with
        | Ok _ -> "no failure"
        | Error diagnostic -> diagnostic.message in
      check_eq "method failure carries its output" ~show:Fun.id
        "refused\nworker output:\nprinted before refusing" (failure text);
      let replace text before after =
        let index = ref 0 in
        while String.sub text !index (String.length before) <> before do incr index done;
        String.sub text 0 !index ^ after
        ^ String.sub text (!index + String.length before) (String.length text - !index - String.length before) in
      check_eq "worker exit carries its output" ~show:Fun.id
        "worker exited before returning a response\nworker output:\nprinted before refusing\nleaving now"
        (failure (replace text "shows ⊤ by refuse" "shows ⊤ by (refuse | quit)")));

  run "scope errors outside ML are the checker's" (fun () ->
      let text = "theory Example where import Foundation \ncontext Nonexistent where\nend\n" in
      match load ["Example", source "Example" text] "Example" with
      | Ok _ -> check "unknown locale rejected" false
      | Error diagnostic ->
          check_eq "not an extension error" ~show:Fun.id "locale.unknown: unknown locale Nonexistent"
            ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message));

  run "a wrong returned theorem cannot be rescued by an alternative" (fun () ->
      let text = {|
theory Example where import Foundation

ML Invalid : { val prove : Extension.method_ } = {
  let prove connection goal = Kernel.reflexivity connection goal.Extension.context goal.conclusion
}

method invalid = Invalid.prove

lemma (at grade I) falsehood: shows ⊥ by (invalid | truth)


|} in
      match load ["Example", source "Example" text] "Example" with
      | Ok _ -> check "invalid theorem rejected" false
      | Error diagnostic -> check "invalid result reported at method" ((Diagnostic.code_name diagnostic.code) = "extension.execution" && Source.slice diagnostic.primary = "invalid"));

  run "unrelated sibling methods are unavailable" (fun () ->
      let other = source "Zother" "theory Zother where import Foundation \nlemma identity: shows p ⇒ p by (intro; Tools.hit)\n" in
      let root = source "Root" "theory Root where import Tools import Zother  " in
      match load ["Tools", source "Tools" tools; "Zother", other; "Root", root] "Root" with
      | Ok _ -> check "missing import rejected" false
      | Error diagnostic -> check "unimported method" ((Diagnostic.code_name diagnostic.code) = "proof.unknown_method"));
  run "OCaml modules and methods are visible only along public imports" (fun () ->
      let chain = ["Tools", source "Tools" tools;
                   "Private", source "Private" "theory Private where import Tools ";
                   "Public", source "Public" "theory Public where import Tools public ";
                   "Mixed", source "Mixed" "theory Mixed where import Private public "] in
      let method_use importer = source "Root" ("theory Root where import " ^ importer
                                               ^ "\nlemma use: shows p ⇒ p by (intro; Tools.hit)\n") in
      let module_use importer = source "Root" ("theory Root where import " ^ importer
                                               ^ "\nML Use : { val prove : Extension.method_ } = { let prove = Tools.Counter.hit }\n") in
      List.iter (fun importer ->
          ignore (load (("Root", method_use importer) :: chain) "Root" |> success);
          ignore (load (("Root", module_use importer) :: chain) "Root" |> success)) ["Tools"; "Public"];
      List.iter (fun importer ->
          (match load (("Root", method_use importer) :: chain) "Root" with
           | Ok _ -> check ("a method through " ^ importer ^ " is hidden") false
           | Error diagnostic -> check ("a method through " ^ importer ^ ": " ^ diagnostic.message)
                                   ((Diagnostic.code_name diagnostic.code) = "proof.unknown_method"));
          match load (("Root", module_use importer) :: chain) "Root" with
          | Ok _ -> check ("a module through " ^ importer ^ " is hidden") false
          | Error diagnostic -> check ("a module through " ^ importer ^ ": " ^ diagnostic.message)
                                  (contains diagnostic.message "Tools")) ["Private"; "Mixed"]);
  run "empty grouping theories cannot reorder OCaml initialisation" (fun () ->
      let core = source "Core" {|theory Core where
ML Log : { val record : string -> unit val contents : unit -> string } = {
  let entries = ref ""

  let record name = entries := !entries ^ name

  let contents () = !entries
}
|} in
      let branch name = name, source name (Printf.sprintf
          "theory %s where import Core  ML Init : {} = { let () = Core.Log.record %S } " name name) in
      let group = source "Group" "theory Group where import A import C  " in
      let root imports = source "Root" ("theory Root where " ^ String.concat " " (List.map (fun name -> "import " ^ name) (String.split_on_char ' ' imports)) ^ {|
ML Check : {} = {
  let () = if Core.Log.contents () <> "ABC" then failwith "noncanonical initialisation order"
}
|}) in
      let files = ["Core", core; branch "A"; branch "B"; branch "C"; "Group", group] in
      (* Root names Core's module, so it imports Core: its imports import
         Core privately. *)
      check_ok "imported directly, A, B and C initialise in canonical order" (load (("Root", root "A B C Core") :: files) "Root");
      check_ok "through an empty grouping theory, the order is the same" (load (("Root", root "Group B Core") :: files) "Root"));

  run "OCaml modules respect namespace aliases" (fun () ->
      let text = {|theory Example where import Tools as Imported

ML Local : { val prove : Extension.method_ } = {
  let prove = Imported.Counter.hit
}

import Example.Local as LocalAlias

method selected = LocalAlias.prove

lemma identity: shows p ⇒ p by (intro; selected)
|} in
      check_ok "the method reached through both aliases proves the lemma"
        (load ["Tools", source "Tools" tools; "Example", source "Example" text] "Example"));
  run "isolated ML initialisers overlap across siblings" (fun () ->
      let directory = temporary_directory "graded-ml-parallel-" in
      let a = Filename.concat directory "A" and b = Filename.concat directory "B" in
      let branch name own peer = source name (Printf.sprintf {|theory %s where
ML Barrier : {} = {
  let () =
    Out_channel.with_open_text %S (fun channel -> output_string channel (string_of_int (Unix.getpid ())));
    let deadline = Unix.gettimeofday () +. %F in
    while not (Sys.file_exists %S) do
      if Unix.gettimeofday () > deadline then failwith "ML siblings did not overlap";
      Unix.sleepf 0.001
    done
}
|} name own patience peer) in
      let files = ["A", branch "A" a b; "B", branch "B" b a;
                   "Root", source "Root" "theory Root where import A import B  "] in
      ignore (load ~jobs:2 files "Root" |> success);
      (* Root owns another private session, so its imported initialisers
         write the same PID to both files. A and B could finish only after
         their separate processes reached the barrier above. *)
      check "root reinitialised both imported modules privately"
        (In_channel.with_open_text a In_channel.input_all = In_channel.with_open_text b In_channel.input_all));
  run "imported quotations retain their declaration's nominal objects" (fun () ->
      let ancestor = source "Ancestor" {|theory Ancestor where
 data flag = Off | On nat
 lemma first: shows Off = Off by (refl)
 ML Quotes : { val first : Extension.method_ } = {
   let original = @{thm first}
   let first _ _ = original
 }
 method quoted = Quotes.first
 |} in
      let root = source "Root" {|theory Root where import Ancestor
 lemma imported: shows Ancestor.Off = Ancestor.Off by (Ancestor.quoted)
 |} in
      List.iter (fun jobs ->
          let _, entry = load ~jobs ["Ancestor", ancestor; "Root", root] "Root" |> success in
          ignore (proved entry "Root.imported")) [1; 2]);
  run "an extension host is given the same ancestors whether or not their results were released" (fun () ->
      let pure = source "Pure" "theory Pure where import Foundation def pure_mark : prop where pure_mark = ⊤" in
      let header = "theory Tools where import Foundation" in
      let at = Option.get (List.find_opt (fun index -> String.sub tools index (String.length header) = header)
                             (List.init (String.length tools - String.length header) Fun.id)) in
      let tools = source "Tools" (String.sub tools 0 at ^ header ^ " import Pure"
                                  ^ String.sub tools (at + String.length header) (String.length tools - at - String.length header)) in
      let root version = source ~version "Root" (Printf.sprintf {|theory Root where import Pure import Tools
ML Use : { val prove : Extension.method_ } = { let prove = Tools.Counter.hit }
method use = Use.prove
lemma (at grade I) used: shows pure_mark ⇒ pure_mark by (intro; use)
// revision %d
|} version) in
      let files version = ["Pure", pure; "Tools", tools; "Root", root version] in
      let read version name = match List.assoc_opt (Theory_name.to_string name) (files version) with
        | Some source -> Ok source | None -> Error "missing test theory" in
      (* The ancestors each host of Root was started with: name, source and
         whether their results were at hand. *)
      let started = ref [] in
      let recording = Theory_document.backend ~native:true (fun control base ancestors document ->
          if Theory_name.to_string document.Theory_syntax.name = "Root" then
            started := List.map (fun (checked : Theory_document.checked) ->
                Theory_name.to_string checked.document.name, checked.document.source) ancestors :: !started;
          backend.Theory_document.start control base ancestors document) in
      let passed (loader, statuses) =
        check "every theory checks" (List.for_all (fun (_, status) -> match status with Theory_loader.Passed -> true | _ -> false) statuses);
        loader in
      let check_root ?(release = Theory_loader.Keep) loader version =
        passed (Theory_loader.check ~jobs:1 ~backend:recording ~release loader ~read:(read version)
                  (Theory_name.of_string "Root") |> success) in
      ignore (check_root (Theory_loader.create base) 1);
      let documents = check_root ~release:Documents (Theory_loader.create base) 1 in
      let entry loader name = List.assoc (Theory_name.of_string name) (Theory_loader.entries loader) in
      check "the pure ancestor of a theory a host checks keeps its document, for the host"
        (let pure = entry documents "Pure" in
         match pure.held with Without_results checked -> checked.results = [] | Base | Whole _ | Released -> false);
      check "the ancestor running OCaml keeps its document and results"
        (match (entry documents "Tools").held with Whole _ -> true | Base | Without_results _ | Released -> false);
      let released = check_root ~release:Results (Theory_loader.create base) 1 in
      let pure_entry = List.assoc (Theory_name.of_string "Pure") (Theory_loader.entries released) in
      check "the pure ancestor's results were released"
        (match pure_entry.held with Without_results checked -> checked.results = [] | Base | Whole _ | Released -> false);
      let tools_entry = List.assoc (Theory_name.of_string "Tools") (Theory_loader.entries released) in
      check "the ancestor running OCaml keeps its results"
        (match tools_entry.held with Whole _ -> true | Base | Without_results _ | Released -> false);
      (* An edited Root over the released entries starts a host again, replaying
         Tools's declarations, while Pure is taken as it was. *)
      ignore (check_root released 2);
      match !started with
      | [after_edit; released_run; documents_run; full_run] ->
          let names = List.map fst in
          check_eq "the host sees the same ancestors, in order" ~show:(String.concat " ") (names full_run) (names released_run);
          check_eq "whatever the release" ~show:(String.concat " ") (names full_run) (names documents_run);
          check_eq "and after an edit over released entries" ~show:(String.concat " ") (names full_run) (names after_edit);
          check "with the same sources" (List.for_all2 (fun (_, a) (_, b) -> a == b) full_run released_run
                                         && List.for_all2 (fun (_, a) (_, b) -> a == b) full_run after_edit)
      | runs -> check (Printf.sprintf "four hosts of Root were started, not %d" (List.length runs)) false);
  run "cancelling parallel initialisation closes its process" (fun () ->
      let directory = temporary_directory "graded-ml-cancel-" in
      let marker = Filename.concat directory "worker" in
      let a = source "A" (Printf.sprintf {|theory A where
ML Spin : {} = {
 let () =
   let marker = %S in
   Out_channel.with_open_text (marker ^ ".pending") (fun channel -> output_string channel (string_of_int (Unix.getpid ())));
   Sys.rename (marker ^ ".pending") marker;
   while true do Unix.sleepf 0.001 done
}
|} marker) in
      let files = ["A", a; "B", source "B" "theory B where ";
                   "Root", source "Root" "theory Root where import A import B  "] in
      let read name = match List.assoc_opt (Theory_name.to_string name) files with
        | Some source -> Ok source | None -> Error "missing" in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> Sys.file_exists marker)} in
      let stopped = try
          ignore (Theory_loader.load ~jobs:2 ~control ~backend (Theory_loader.create base) ~read (Theory_name.of_string "Root")); false
        with Search_control.Cancelled -> true in
      check "initialiser cancellation propagates" stopped;
      let pid = In_channel.with_open_text marker In_channel.input_all |> int_of_string in
      check "the initialiser process was reaped before return"
        (try Unix.kill pid 0; false with Unix.Unix_error (Unix.ESRCH, _, _) -> true));
  finish ()
