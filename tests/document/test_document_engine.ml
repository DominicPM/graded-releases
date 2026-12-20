(** Document jobs cannot publish stale, cancelled or unproved results. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let base = Foundation.create bootstrap

let id = Ident.of_string
let theory_name = Theory_name.of_string

let source name version text = Source.make ~uri:("file:///" ^ name ^ ".grd") ~version text

let get state name = Option.get (Document_engine.find state (theory_name name))

let checked state name = match (get state name).status with
  | Checked entry -> entry
  | _ -> failwith ("document is not checked: " ^ name)

let read_none _ = Error "no disk source"

let initial text = Document_engine.update (Document_engine.create base) ~name:(theory_name "A") (source "A" 1 text)

let () =
  run "captured buffers produce reusable kernel theorems" (fun () ->
      let state, job = Document_engine.start
          (initial "theory A where lemma (at grade I) identity: shows x = x by (intro; refl) ") (theory_name "A") in
      let state, finished = Document_engine.finish state (Document_engine.run job ~read:read_none) in
      check "current result accepted" (finished = Installed);
      let first = checked state "A" in
      let theorem = List.hd (Theory.fact first.theory (id "A.identity")).theorems in
      check "closed constructive theorem" (Kernel.context theorem = [] && Kernel.hypotheses theorem = []
          && Kernel.grade theorem = World.intuitionistic);
      let state, job = Document_engine.start state (theory_name "A") in
      let state, finished = Document_engine.finish state (Document_engine.run job ~read:read_none) in
      check "unchanged document retains its checked context" (finished = Installed && (checked state "A").theory == first.theory));

  run "cached diagnostic readers do not retain earlier engine snapshots" (fun () ->
      let weak = Weak.create 1 in
      let load () =
        let state = initial "theory A where lemma identity: shows ⊤ by truth " in
        Weak.set weak 0 (Some state);
        let state, job = Document_engine.start state (theory_name "A") in
        fst (Document_engine.finish state (Document_engine.run job ~read:read_none)) in
      let state = load () in
      Gc.full_major ();
      check "the job's prior engine is collectible" (not (Weak.check weak 0));
      check "the current checked theory remains usable"
        (Option.is_some (Theory.find_fact (checked state "A").theory (id "A.identity"))));

  run "edits and new jobs supersede older publications" (fun () ->
      let state, job = Document_engine.start (initial "theory A where lemma old: shows ⊤ by truth ") (theory_name "A") in
      let outcome = Document_engine.run job ~read:read_none in
      let state = Document_engine.change state ~name:(theory_name "A") ~version:2
          [Replace_all "theory A where lemma impossible: shows ⊥ by try assumption "] in
      let state, finished = Document_engine.finish state outcome in
      check "old result discarded after edit" (finished = Superseded && (get state "A").status = Pending);
      let state, previous = Document_engine.start state (theory_name "A") in
      let state, current = Document_engine.start state (theory_name "A") in
      let state, finished = Document_engine.finish state (Document_engine.run previous ~read:read_none) in
      check "equal-version older job discarded" (finished = Superseded && (get state "A").status = Checking);
      let state, finished = Document_engine.finish state (Document_engine.run current ~read:read_none) in
      check "unproved lemma publishes only a current diagnostic" (finished = Installed && match (get state "A").status with
          | Failed {diagnostic; _} -> (Diagnostic.code_name diagnostic.code) = "proof.incomplete" && Source.version diagnostic.primary.source = 2
          | _ -> false));

  run "failed suffixes retain query prefixes without becoming imports" (fun () ->
      let complete = "theory A where lemma earlier: shows ⊤ by truth lemma later: shows ⊤ by truth " in
      let state, job = Document_engine.start (initial complete) (theory_name "A") in
      let state, _ = Document_engine.finish state (Document_engine.run job ~read:read_none) in
      let original = List.hd (Theory.fact (checked state "A").theory (id "A.earlier")).theorems in
      let broken = "theory A where\nlemma earlier: shows ⊤ by truth\nlemma later: shows ⊥ by exact earlier\nlemma unseen: shows ⊤ by truth " in
      let state = Document_engine.change state ~name:(theory_name "A") ~version:2 [Replace_all broken] in
      let state, job = Document_engine.start state (theory_name "A") in
      let state, finished = Document_engine.finish state (Document_engine.run job ~read:read_none) in
      check "failed check installed" (finished = Installed);
      (match (get state "A").status with
       | Failed {prefix = Some prefix; _} ->
           let earlier = Theory.fact prefix.theory (id "A.earlier") in
           check "prefix retains the checked theorem object" (List.hd earlier.theorems == original);
           check "prefix provenance is relocated to the current version"
             (List.for_all (fun origin -> Source.version origin.Source.source = 2) earlier.origins);
           check "failed and unchecked facts absent"
             (Theory.find_fact prefix.theory (id "A.later") = None
              && Theory.find_fact prefix.theory (id "A.unseen") = None)
       | _ -> check "checked prefix is available" false);
      let state = Document_engine.update state ~name:(theory_name "B")
          (source "B" 1 "theory B where import A  lemma inherited: shows ⊤ by exact A.earlier ") in
      let state, job = Document_engine.start state (theory_name "B") in
      let state, _ = Document_engine.finish state (Document_engine.run job ~read:read_none) in
      check "an incomplete theory cannot supply an import" (match (get state "B").status with
          | Failed {prefix = None; _} -> true | _ -> false));

  run "incomplete syntax retains only complete preceding commands" (fun () ->
      List.iter (fun suffix ->
          let text = "theory A where\nlemma earlier: shows ⊤ by truth\n" ^ suffix in
          let state, job = Document_engine.start (initial text) (theory_name "A") in
          let state, _ = Document_engine.finish state (Document_engine.run job ~read:read_none) in
          check ("syntax recovery remains a failed document after " ^ String.escaped suffix) (match (get state "A").status with
              | Failed {diagnostic; prefix = Some prefix} ->
                  diagnostic.primary.source == (get state "A").source
                  && prefix.document.source == (get state "A").source
                  && Option.is_some (Theory.find_fact prefix.theory (id "A.earlier"))
                  && Theory.find_fact prefix.theory (id "A.incomplete") = None
              | _ -> false)) [
        "lemma incomplete: shows ⊤ end";
        "lemma incomplete: shows ⊤ by (";
        "lemma incomplete: shows ⊤ proof fix";
        "lemma incomplete: shows ⊤ by truth \"unterminated";
        "ML Broken : { val run : unit } = { (* unterminated";
      ];
      let state, job = Document_engine.start (initial "theory A") (theory_name "A") in
      let state, _ = Document_engine.finish state (Document_engine.run job ~read:read_none) in
      check "an incomplete header has no execution context" (match (get state "A").status with
          | Failed {prefix = None; _} -> true | _ -> false));

  run "dependency changes guard both checked and running documents" (fun () ->
      let state, job = Document_engine.start
          (initial "theory A where import B  lemma inherited: shows ⊤ by exact B.truth ") (theory_name "A") in
      let read name = if Theory_name.to_string name <> "B" then Error "missing"
        else Ok (source "B" 1 "theory B where lemma truth: shows ⊤ by truth ") in
      let outcome = Document_engine.run job ~read in
      let changed, finished = Document_engine.finish (Document_engine.invalidate state (theory_name "B")) outcome in
      check "newly discovered dependency guarded" (finished = Stale && (get changed "A").status = Pending);
      let complete, finished = Document_engine.finish state outcome in
      check "unchanged dependency permits publication" (finished = Installed);
      let changed = Document_engine.invalidate complete (theory_name "B") in
      check "checked descendant invalidated" ((get changed "A").status = Pending);
      let unrelated, finished = Document_engine.finish (Document_engine.invalidate state (theory_name "Other")) outcome in
      check "unrelated changes retain valid work" (finished = Installed);
      ignore (checked unrelated "A"));

  run "checking can run in another domain while the buffer changes" (fun () ->
      let state, job = Document_engine.start
          (initial "theory A where data bit = Off | On lemma truth: shows ⊤ by truth ") (theory_name "A") in
      let worker = Domain.spawn (fun () -> Document_engine.run job ~read:read_none) in
      let state = Document_engine.change state ~name:(theory_name "A") ~version:2
          [Replace_all "theory A where "] in
      let state, finished = Document_engine.finish state (Domain.join worker) in
      check "completed worker cannot replace the new buffer"
        (finished = Superseded && Source.version (get state "A").source = 2 && (get state "A").status = Pending));

  run "cancellation, closing and buffer limits" (fun () ->
      let state, job = Document_engine.start (initial "theory A where ") (theory_name "A") in
      let cancel = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancel)} in
      cancel := true;
      let outcome = Document_engine.run ~control job ~read:read_none in
      let resumed, finished = Document_engine.finish state outcome in
      check "a cancelled check is not a result to publish" (finished = Cancelled && (get resumed "A").status = Pending);
      let closed, finished = Document_engine.finish (Document_engine.close state (theory_name "A")) outcome in
      check "closed buffers cannot reappear" (finished = Superseded && Document_engine.documents closed = []);
      invalid_with "built-in base cannot be shadowed" "cannot invalidate the built-in theory" (fun () ->
          Document_engine.update state ~name:(theory_name "Foundation") (source "Foundation" 1 "theory Foundation where "));
      let limits = {Document_engine.default_limits with max_documents = 1} in
      let bounded = Document_engine.update (Document_engine.create ~limits base) ~name:(theory_name "A")
          (source "A" 1 "theory A where ") in
      invalid_with "buffer count enforced" "open document limit exceeded" (fun () ->
          Document_engine.update bounded ~name:(theory_name "B") (source "B" 1 "theory B where ")));
  finish ()
