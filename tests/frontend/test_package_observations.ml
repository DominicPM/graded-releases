(** Package proof observations retain an exact obligation, never a declaration rerun. *)
open Graded
open Graded_editor
open Check

let base = Foundation.create (Bootstrap.create ())
let id = Ident.of_string
let theory_name = Theory_name.of_string
let source ?(version = 0) text = Source.make ~uri:"file:///Example.grd" ~version text
let document source = Theory_syntax.parse source |> Result.map_error Theory_syntax.summary |> success
let initial = Theory.import ~name:(theory_name "Example") base []

let instance_text proof = {|theory Example where
class marked α where mark : α → prop satisfying stable: mark x ⇒ mark x
instance marked prop where
  def mark : prop → prop where mark p = ⊤
|} ^ proof ^ "\n"

let same_observations left right =
  List.length left = List.length right && List.for_all2 (fun (a : Proof_check.snapshot) (b : Proof_check.snapshot) ->
      a.range = b.range && a.proof = b.proof && a.phase = b.phase && a.focused = b.focused
      && List.length a.goals = List.length b.goals
      && List.for_all2 (fun (a : Tactics.goal) (b : Tactics.goal) -> Kernel.alpha_equal a.w b.w) a.goals b.goals) left right

let () =
  run "instance queries replay the exact private nominal obligation" (fun () ->
      let doc = document (source (instance_text "by iprover")) in
      let expected = ref None and signature = ref None and observed = ref 0 in
      let on_proved (request : Theory_document.proved_obligation) =
        incr observed;
        let proof = Proof_check.prove request.language request.goal request.source_proof |> success in
        check "the saved source obligation still proves exactly the checked certificate"
          (Judgement.equal request.certificate proof.theorem);
        expected := Some proof.snapshots;
        signature := Some (Theory.signature request.language) in
      let checked = Theory_document.check ~options:{Theory_document.default_check_options with observe = false; on_proved = Some on_proved} initial doc |> success in
      let result = List.nth checked.results 1 in
      check "the source instance is proved before its observations are requested"
        (result.theorem <> None && Theory_document.pending result.proof);
      let actual = Theory_document.snapshots result.proof in
      check "an observation query never reruns source publication or recording callbacks" (!observed = 1);
      check "replaying only the proof preserves every observation and source location"
        (same_observations (Option.get !expected) actual && actual <> []);
      check "all replay contexts keep the exact original private declaration signature"
        (List.for_all (fun (snapshot : Proof_check.snapshot) -> match snapshot.context with
             | None -> true | Some context -> Theory.signature context.language == Option.get !signature) actual);
      let published = List.hd (Theory.fact checked.theory (id "Example.marked_prop.mark.def")).theorems in
      let input = (List.hd checked.results).theory in
      let prepared = Theory_document.prepare input (List.nth doc.commands 1) |> success in
      let wrong = Proof_check.language (Theory_document.continuation prepared) in
      let fresh = List.hd (Theory.fact wrong (id "Example.marked_prop.mark.def")).theorems in
      check "reexecuting the package really would create incompatible fresh nominal fields"
        (not (Kernel.Signature.admits (Theory.signature checked.theory) fresh));
      check "the observations refer to the published field definition"
        (List.exists (fun (snapshot : Proof_check.snapshot) -> match snapshot.context with
             | None -> false
             | Some context -> List.hd (Theory.fact context.language (id "Example.marked_prop.mark.def")).theorems == published) actual));
  run "specification and interpretation observations are deferred after source checking" (fun () ->
      List.iter (fun text ->
          let expected = ref None in
          let doc = document (source text) in
          let checked = Theory_document.check ~options:{Theory_document.default_check_options with observe = false; on_proved = Some (fun request ->
              expected := Some (Proof_check.prove request.Theory_document.language request.goal request.source_proof |> success).snapshots)}
              initial doc |> success in
          let result = List.hd (List.rev checked.results) in
          check "the completed declaration retains a pending observation recipe" (Theory_document.pending result.proof);
          check "the query matches observation of the original actual obligation"
            (same_observations (Option.get !expected) (Theory_document.snapshots result.proof)))
        [{|theory Example where
specification chosen : prop where chosen = ⊤
by (unique; (witness (⊤) | intro); simp)
|}; {|theory Example where
locale Holds = fixes p : prop assumes premise: p where
end
interpretation True: Holds (⊤) by truth
|}]);
  run "failed package proofs keep private lexical context without publishing an instance" (fun () ->
      let src = source (instance_text "by truth") in
      let doc = document src in
      let failed observe =
        let prefix = ref None in
        let diagnostic = match Theory_document.check ~options:{Theory_document.default_check_options with observe; on_failure = Some (fun value -> prefix := Some value)} initial doc with
          | Error diagnostic -> diagnostic | Ok _ -> failwith "invalid instance proof succeeded" in
        diagnostic, Option.get !prefix in
      let expected, rich = failed true and actual, lean = failed false in
      check "headless failure preserves the full diagnostic" (expected = actual);
      check "failed source instance observations are deferred" (Theory_document.pending lean.failed_proof);
      let cursor = Queries.at_offset (Document_text.make src) actual.primary.start in
      let rich = Queries.snapshot (Queries.prefix rich) cursor and lean_snapshot = Queries.snapshot (Queries.prefix lean) cursor in
      check "the failed proof has a real private lexical state"
        (Option.is_some rich && Option.is_some lean_snapshot);
      let local = Queries.context (Queries.prefix lean) cursor in
      check "private field definitions remain available within the failed proof"
        (Option.is_some (Theory.find_fact local (id "Example.marked_prop.mark.def")));
      check "the failed instance and its fields never escape the failed command"
        (Theory.find_fact lean.theory (id "Example.marked_prop.mark.def") = None));
  run "relocating package recipes preserves nominal fields and releases old source generations" (fun () ->
      let text = instance_text "by iprover" and weak = Weak.create 20 in
      let rec revisions version previous =
        if version = 20 then previous else
          let src = source ~version (String.make version '\n' ^ text) in
          Weak.set weak version (Some src);
          let checked = Theory_document.check ~options:{Theory_document.default_check_options with observe = false; previous} initial (document src) |> success in
          revisions (version + 1) (Some checked) in
      let checked = Option.get (revisions 0 None) in
      Gc.full_major (); Gc.full_major ();
      for version = 0 to 18 do
        check (Printf.sprintf "retired package source generation %d is collectible" version) (not (Weak.check weak version))
      done;
      check "unchanged declarations are reused" (checked.reused = 2);
      let result = List.nth checked.results 1 in
      check "the current exact obligation is still deferred" (Theory_document.pending result.proof);
      let snapshots = Theory_document.snapshots result.proof in
      check "replayed package observations belong only to the current source snapshot"
        (snapshots <> [] && List.for_all (fun (snapshot : Proof_check.snapshot) -> snapshot.range.source == checked.document.source) snapshots);
      let field = List.hd (Theory.fact checked.theory (id "Example.marked_prop.mark.def")).theorems in
      check "relocation replay uses the reused field rather than a newly declared one"
        (List.exists (fun (snapshot : Proof_check.snapshot) -> match snapshot.context with
             | None -> false | Some context -> List.hd (Theory.fact context.language (id "Example.marked_prop.mark.def")).theorems == field) snapshots));
  run "faulted exact package obligations release replay ownership and remain retryable" (fun () ->
      List.iter (fun fault ->
          let text = instance_text "proof -\n  have kept: ⊤ by truth\n  show ?thesis by iprover\nqed" in
          let checked = Theory_document.check ~options:{Theory_document.default_check_options with observe = false} initial (document (source text)) |> success in
          let observation = (List.nth checked.results 1).proof and current = ref None in
          let control = Search_control.start {Search_control.default with cancelled = (fun () ->
              match !current with Some control when Search_control.used control > 0 -> raise fault | _ -> false)} in
          current := Some control;
          check "an actual package proof replay fault propagates unchanged"
            (match Theory_document.snapshots ~control observation with _ -> false | exception error -> error == fault);
          check "a failed replay never caches a partial observation" (Theory_document.pending observation);
          check "the exact same package obligation can be replayed after failure" (Theory_document.snapshots observation <> []))
        [Out_of_memory; Stack_overflow; Search_control.Cancelled]);
  run "pending package recipes retain no cold-check request callbacks" (fun () ->
      let doc = document (source (instance_text "by iprover")) and weak = Weak.create 1 in
      let cold () =
        let request = source ~version:93 (String.make 65536 'r') in
        Weak.set weak 0 (Some request);
        let control = Search_control.start {Search_control.default with cancelled = (fun () -> Source.version request < 0)} in
        Theory_document.check ~options:{Theory_document.default_check_options with observe = false; control = Some control; on_proved = Some (fun _ ->
            if Source.version request < 0 then failwith "unreachable request")} initial doc |> success in
      let checked = cold () in
      Gc.full_major (); Gc.full_major ();
      check "the live exact obligation releases the cold request-only source" (not (Weak.check weak 0));
      let result = List.nth checked.results 1 in
      let stopped = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !stopped)} in
      stopped := true;
      check "cancellation propagates before any deferred package proof"
        (match Theory_document.snapshots ~control result.proof with _ -> false | exception Search_control.Cancelled -> true);
      check "cancellation leaves the exact package obligation retryable" (Theory_document.pending result.proof);
      check "a later query succeeds without redeclaring anything" (Theory_document.snapshots result.proof <> []));
  run "headless package results retain the final obligation instead of editor graphs" (fun () ->
      let locals = List.init 120 (fun index -> Printf.sprintf "  have fact%d: ⊤ by truth" index) |> String.concat "\n" in
      let doc = document (source (instance_text ("proof -\n" ^ locals ^ "\n  show ?thesis by iprover\nqed"))) in
      let measure observe =
        Gc.full_major ();
        let before = (Gc.stat ()).live_words in
        let checked = Theory_document.check ~options:{Theory_document.default_check_options with observe} initial doc |> success in
        Gc.full_major ();
        let words = (Gc.stat ()).live_words - before in
        Sys.opaque_identity checked, words * (Sys.word_size / 8) in
      let rich, observed = measure true in
      let lean, deferred = measure false in
      check "the observed result really retains full proof observations"
        (Theory_document.snapshots (List.nth rich.results 1).proof <> []);
      check "the headless result retains only a pending exact obligation"
        (Theory_document.pending (List.nth lean.results 1).proof);
      check "omitting editor state materially reduces the retained package graph" (deferred < observed / 2);
      Printf.printf "package retained graph: observed=%d deferred=%d bytes\n%!" observed deferred);
  finish ()
