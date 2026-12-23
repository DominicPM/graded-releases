(** Declarations, facts and registrations belong to the context that owns them. *)
open Graded
open Kernel
open Check

let id = Ident.of_string
let theory_name = Theory_name.of_string

let () =
  run "older theory versions do not retain a later export snapshot" (fun () ->
      let base = Foundation.create (Bootstrap.create ()) in
      let initial = Theory.import ~name:(theory_name "ExportVersions") base [] in
      let sources = Weak.create 2 and versions = Weak.create 2 in
      let make index name =
        let source = Source.make ~uri:"memory:///export-versions" ~version:index (String.make 65536 'e') in
        Weak.set sources index (Some source);
        let theory = Theory.publish ~origin:(Source.whole source) initial (id name) [Logic.truth] in
        Weak.set versions index (Some theory);
        theory in
      let old = make 0 "ExportVersions.old" in
      let import theory = Theory.import ~name:(theory_name "Consumer") base [theory] in
      let exercise_current () =
        let current = make 1 "ExportVersions.current" in
        let imported = import current in
        check "the current snapshot exports its own fact" (Option.is_some (Theory.find_fact imported (id "ExportVersions.current")));
        Gc.full_major (); Gc.full_major ();
        check "an independently live version keeps its current source" (Weak.check sources 1 && Weak.check versions 1);
        check "cached exports remain usable while their exact version is live"
          (Option.is_some (Theory.find_fact (import current) (id "ExportVersions.current"))) in
      exercise_current ();
      Domain_cache.clear (); Gc.full_major (); Gc.full_major ();
      check "a live old sibling does not own the newer cached version" (not (Weak.check versions 1));
      check "the newer export's source graph is collectible" (not (Weak.check sources 1));
      check "the old snapshot still owns its original source" (Weak.check sources 0 && Weak.check versions 0);
      let consumer = import old in
      check "recomputing old exports preserves their exact visible facts"
        (Option.is_some (Theory.find_fact consumer (id "ExportVersions.old"))
         && Option.is_none (Theory.find_fact consumer (id "ExportVersions.current")));
      let workers = List.init 14 (fun _ -> Domain.spawn (fun () ->
          let consumer = import old in
          if Option.is_none (Theory.find_fact consumer (id "ExportVersions.old")) then
            failwith "concurrent import lost a checked old fact")) in
      List.iter Domain.join workers;
      ignore (Sys.opaque_identity old));

  run "declaration journals return only the fresh entities in order" (fun () ->
      let initial = Foundation.create (Bootstrap.create ()) in
      let entity name = {Documentation.kind = Constant; name = id name} in
      let first = entity "Example.first" and second = entity "Example.second" and third = entity "Example.third" in
      let before = Theory.record_entity initial first in
      let after = Theory.record_entity (Theory.record_entity before second) third in
      check "an unchanged snapshot has no fresh declarations" (Theory.declared_since before before = []);
      check "multiple fresh declarations retain their original order" (Theory.declared_since before after = [second; third]);
      check "the older history is retained when requested" (Theory.declared_since initial after = [first; second; third]);
      invalid_with "a reversed history is rejected" "Theory.declared_since: the later theory has declared less"
        (fun () -> Theory.declared_since after before));
  run "relocation preserves historical map sharing and kernel identities" (fun () ->
      let bootstrap = Bootstrap.create () in
      let initial = Foundation.create bootstrap in
      let measure count =
        let old = Source.make ~uri:"file:///Scaling.grd" ~version:1 (String.make count 'x') in
        let current = Source.make ~uri:"file:///Scaling.grd" ~version:2 ("\n" ^ Source.text old) in
        let rec snapshots index theory found =
          if index = count then List.rev found else
          let range = Source.range old index (index + 1) in
          let theory = Theory.publish ~origin:range theory (id ("Scaling.fact" ^ string_of_int index)) [Logic.truth] in
          snapshots (index + 1) theory (theory :: found) in
        let original = snapshots 0 initial [] in
        let visits = ref 0 in
        let relocate (range : Source.range) =
          incr visits;
          if range.source != old then range else Source.range current (range.start + 1) (range.stop + 1) in
        let allocated = Gc.allocated_bytes () in
        let map = Theory.map_origins relocate in
        let moved = List.map map original in
        let allocated = Gc.allocated_bytes () -. allocated in
        List.iteri (fun index theory ->
            let name = id ("Scaling.fact" ^ string_of_int index) in
            let fact = Theory.fact theory name in
            let published = Theory.fact (List.nth original index) name in
            check (Printf.sprintf "snapshot %d retains its kernel theorem" index)
              (List.hd fact.theorems == List.hd published.theorems);
            check (Printf.sprintf "snapshot %d has current provenance" index) (match fact.origins with
                | [range] -> range.source == current && range.start = index + 1
                | _ -> false);
            check (Printf.sprintf "declarations after snapshot %d remain absent from it" index) (Theory.find_fact theory (id ("Scaling.fact" ^ string_of_int (index + 1))) = None)) moved;
        check "the original provenance remains immutable" ((List.hd (Theory.fact (List.hd original) (id "Scaling.fact0")).origins).source == old);
        (* Retaining every mapped snapshot must not trigger a visit for every
           fact of every prefix. The old implementation visits n(n+1)/2. *)
        check "relocation visits shared nodes rather than complete maps" (!visits < count * 32);
        ignore (Sys.opaque_identity moved);
        allocated in
      let small = measure 256 and large = measure 512 in
      check "doubling the retained prefix stays below quadratic allocation" (large < 3.2 *. small));
  run "macro provenance includes nested fact transformations and modifiers" (fun () ->
      let bootstrap = Bootstrap.create () in
      let initial = Foundation.create bootstrap in
      let old = Source.make ~uri:"file:///Macro.grd" ~version:1
          "try (rule identity[OF known[simplified known]][of (⊤)][where p = (⊤)]) | repeat (simp only: known)" in
      let method_ = Proof_script.parse (Source.whole old) |> success in
      let theory = Theory.define_macro ~origin:(Source.whole old) initial (id "rich") method_ in
      let current = Source.make ~uri:(Source.uri old) ~version:2 ("\n" ^ Source.text old) in
      let relocated = Theory.map_origins (fun (range : Source.range) ->
          if range.source != old then range else Source.range current (range.start + 1) (range.stop + 1)) theory in
      let macro = Theory.find_macro relocated (id "Foundation.rich") |> Option.get in
      let rec reference (fact : Fact_expression.t) =
        let transformation = function
          | Fact_expression.With facts | Simplified facts -> List.concat_map reference facts
          | Of ranges -> ranges
          | Where bindings -> List.map snd bindings
          | Case_names _ | Symmetric -> [] in
        fact.range :: fact.site :: Option.to_list fact.literal @ fact.locations
        @ List.concat_map transformation fact.transformations in
      let rec ranges (method_ : Proof_script.t) =
        let argument = function
          | Proof_script.Name (_, range) | Term range | Bare_term range -> [range]
          | Fact fact -> reference fact
          | Modifier modifier -> modifier.range :: List.concat_map reference (fst modifier.facts :: snd modifier.facts) in
        method_.range :: (match method_.node with
            | Call (_, arguments) -> List.concat_map argument arguments
            | Then (left, right) | Or_else (left, right) -> ranges left @ ranges right
            | Try inner | Repeat inner -> ranges inner) in
      let original = ranges method_ and moved = ranges macro.macro_script in
      check "the source exercises nested reference and modifier locations" (List.length original >= 20);
      check "every nested location moves without changing its source spelling"
        (List.for_all2 (fun before after -> after.Source.source == current
            && after.start = before.Source.start + 1 && Source.slice before = Source.slice after) original moved);
      check "unaffected external definition contexts retain their exact identity" (macro.macro_definition == initial));
  run "theory branches isolate declarations and facts" (fun () ->
      let bootstrap = Bootstrap.create () in
      let base = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(theory_name "Demo") in
      let left, _ = Theory.execute base "def f : nat → nat where f x = x" in
      let right, _ = Theory.execute base "def f : nat → nat where f x = Zero" in
      let l = Theory.parse_term left "f" and r = Theory.parse_term right "f" in
      check "same name distinct constants" (not (term_equal l r));
      let equations = Theory.fact left (id "f.def") in
      check "generated fact name" (Ident.to_string equations.name = "Demo.f.def");
      check "fact checked in its theory" (List.for_all (Signature.admits (Theory.signature left)) equations.theorems);
      refused_with "foreign facts rejected" "fact foreign requires a different signature" (fun () -> Theory.publish right (id "foreign") equations.theorems);
      refused_with "parent has no child fact" "unknown fact f.def" (fun () -> Theory.fact base (id "f.def"));
      refused_with "duplicate facts rejected" "fact Demo.f.def is already declared" (fun () -> Theory.publish left equations.name equations.theorems);
      let member, _ = Theory.execute left
          "inductive reach (r:nat→nat→prop) : nat→nat→prop where r x y ⇒ reach x y" in
      check "relation parameters exported" (List.for_all (fun theorem ->
          let context, hypotheses, conclusion, _ = destruct_theorem theorem in
          List.is_empty context && List.is_empty hypotheses && List.is_empty (free_variables conclusion))
          (Theory.fact member (id "reach.intros")).theorems));

  run "failed theory extension leaves its input untouched" (fun () ->
      let theory = let bootstrap = Bootstrap.create () in Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(theory_name "Read") in
      let before = Theory.signature theory in
      fails_with "declaration aborted" "abort" (fun () -> Theory.run theory (fun environment ->
          ignore (Environment.declare environment (fun signature -> new_basic_definition signature (Syntax.make_equation (make_variable ("read_escape", prop_type), Syntax.truth_term))));
          failwith "abort"));
      check "input unchanged" (Signature.same_declarations before (Theory.signature theory));
      check "no declaration published" (not (List.mem_assoc "read_escape" (constants before))));
  run "proof completion checks erased dependencies" (fun () ->
      let base = Signature.initial in
      let _, definition = new_basic_definition base
          (Syntax.make_equation (make_variable ("HiddenProofDependency", prop_type), Syntax.truth_term)) in
      (* The proof's conclusion mentions nothing of the branch, but its certificate does. *)
      let proof = equality_modus_ponens (transitivity (Conversion.sym definition) definition) Logic.truth in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term in
      let pending = Proof_state.start base goal in
      let complete = Proof_state.apply (Tactics.accept_tac proof) pending in
      check "tactic has no remaining goals" (Proof_state.goals complete = []);
      check "foreign certificate still rejected"
        (match Proof_state.finish complete with
         | Error (Proof_state.Unjustified {origin = None; reason}) ->
             reason = "proof: theorem requires declarations outside the original signature"
         | Ok _ | Error _ -> false));
  run "declaration bundles import deterministically without activation" (fun () ->
      let bootstrap = Bootstrap.create () in
      let base = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(theory_name "Library") in
      let definition, _ = Theory.execute base "def origin : nat where origin = Zero" in
      let declaration = Command.Attributes {name = id "origin.def"; attributes = [Attribute.Simp]} in
      let bundled = Theory.define_bundle definition (id "Rules") [declaration] in
      let imported = Theory.import ~name:(theory_name "Client") base [bundled; bundled] in
      let active, _ = Theory.apply imported (Command.Include [id "Library.Rules"]) in
      check "including a bundle adds no logical declarations"
        (Signature.same_declarations (Theory.signature imported) (Theory.signature active));
      let conflicting = Theory.define_bundle definition (id "Rules") [Command.Attributes {name = id "origin.def"; attributes = [Attribute.Intro]}] in
      refused_with "conflicting bundles are rejected on import" "conflicting declaration bundle Library.Rules" (fun () -> Theory.import ~name:(theory_name "Client") base [bundled; conflicting]);
      refused_with "unknown inclusion is rejected" "unknown declaration bundle Missing" (fun () -> Theory.apply bundled (Command.Include [id "Missing"]));
      (* Inclusion is all or nothing: a known bundle named first does not
         let an unknown one through. *)
      refused_with "a partly unknown inclusion is rejected whole" "unknown declaration bundle Missing" (fun () ->
          Theory.apply bundled (Command.Include [id "Rules"; id "Missing"])));
  finish ()
