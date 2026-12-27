(** Library wiring diagnostics and physical source discovery. *)
open Graded
open Check
module Library_wiring = Graded_editor.Library_wiring

let document name body =
  name, success (parse_theory (Source.make ~uri:(name ^ ".grd") ~version:0
    ("theory " ^ name ^ " where\n" ^ body)))

let base = [document "Prelude.Prelude" ""; document "Standard" "import A.A public";
            document "A.A" "import A.Leaf public"; document "A.Leaf" ""]

let () =
  run "a manifest's namespaces own exactly the library's theories" (fun () ->
      let directory = temporary_directory "graded-library-namespaces" in
      let write name text = Out_channel.with_open_text (Filename.concat directory name) (fun out -> output_string out text) in
      List.iter (fun name -> Unix.mkdir (Filename.concat directory name) 0o700) ["A"; "B"];
      write Graded_editor.Library.manifest_file {|{"name": "sample", "namespaces": ["A", "Gone"]}|};
      write "A/Leaf.grd" "theory A.Leaf where\n";
      write "B/Other.grd" "theory B.Other where\n";
      let errors = (Library_wiring.audit directory).errors in
      let has fragment = List.exists (fun error -> contains error fragment) errors in
      check "an unowned theory" (has "B.Other: no namespace of library.json owns it");
      check "an empty namespace" (has "the namespace Gone owns no theory");
      check "an owned theory" (not (has "A.Leaf: no namespace")));
  run "library scans include published theories and exclude private workspace state" (fun () ->
      let directory = temporary_directory "graded-library-scan" in
      let directories = ["Algebra"; ".graded"; ".graded/research"; "Algebra/.private"] in
      let sources = ["Root.grd"; "Algebra/Basic.grd"; ".graded/research/Proposal.grd";
                     "Algebra/.private/Draft.grd"; "Algebra/.Draft.grd"; "README.md"] in
      let path = Filename.concat directory in
      let links = ["Linked", "Algebra"; "Linked.grd", "Root.grd"; "Dangling.grd", "Missing.grd"] in
      List.iter (fun name -> Unix.mkdir (path name) 0o700) directories;
      List.iter (fun name -> Out_channel.with_open_text (path name) (fun out -> output_string out "private draft")) sources;
      List.iter (fun (name, target) -> Unix.symlink target (path name)) links;
      check_eq "only physical public .grd sources are scanned"
        ~show:(String.concat ", ")
        (List.map path ["Algebra/Basic.grd"; "Root.grd"])
        (Library_validation.source_files directory));
  run "graph defects are reported before checking proofs" (fun () ->
      let errors documents = (Library_wiring.analyse documents).errors in
      let has fragment documents = List.exists (fun error -> contains error fragment) (errors documents) in
      check "complete owners include the implicit prelude" (errors base = []);
      check "the implicit prelude must exist" (has "missing implicit prelude" (List.tl base));
      check "orphan source is not silently omitted" (has "A.Orphan: unreachable" (document "A.Orphan" "" :: base));
      check "unknown import" (has "unknown import Missing" (document "A.Bad" "import Missing" :: base));
      check "cycle" (has "import cycle" (document "A.Bad" "import A.Bad" :: base));
      check "duplicate declared name" (has "duplicate theory A.Leaf" (("A.Other", snd (document "A.Leaf" "")) :: base));
      check "path must match header" (has "A.Other: declares theory A.Leaf" (("A.Other", snd (document "A.Leaf" "")) :: base));
      let private_owner = List.map (fun (name, source) ->
          if name = "A.A" then document name "import A.Leaf" else name, source) base in
      check "public visibility is checked separately from reachability" (has "private import A.Leaf" private_owner);
      let leaf_export = document "A.Other" "" :: List.map (fun (name, source) ->
          if name = "A.Leaf" then document name "import A.Other public"
          else if name = "A.A" then document name "import A.Leaf public\nimport A.Other public"
          else name, source) base in
      check "only directory owners re-export"
        (has "A.Leaf: public import outside a directory owner: A.Other" leaf_export));
  run "standalone topics gain companions without losing their original namespace" (fun () ->
      let documents = [document "Prelude.Prelude" ""; document "Standard" "import A.A public";
        document "A.A" "import A.Topic.Topic public"; document "A.Topic" "";
        document "A.Topic.Topic" "import A.Topic public\nimport A.Topic.More public";
        document "A.Topic.More" "import A.Topic"] in
      check "the owner exports the old leaf and all companions" ((Library_wiring.analyse documents).errors = []);
      let prelude_leaf = document "Prelude" "" :: List.map (fun (name, source) ->
          if name = "Prelude.Prelude" then document name "import Prelude public" else name, source) base in
      check "bootstrap membership follows the production namespace predicate"
        ((Library_wiring.analyse prelude_leaf).errors = []));
  run "the library's owner is the one theory its root holds" (fun () ->
      let errors documents = (Library_wiring.analyse documents).errors in
      let renamed = List.map (fun (name, source) ->
          if name = "Standard" then document "Library" "import A.A public" else name, source) base in
      check_eq "an owner of any name owns the root" ~show:(String.concat "; ") [] (errors renamed);
      check_eq "a second theory in the root leaves it without an owner, whose exports are then no owner's"
        ~show:(String.concat "; ")
        ["Standard: public import outside a directory owner: A.A";
         "library root: holds Other, Standard outside the prelude; it holds one theory, the library's owner"]
        (errors (document "Other" "" :: base));
      check_eq "a root without a theory has no owner" ~show:(String.concat "; ")
        ["library root: holds no theory outside the prelude; it holds one theory, the library's owner"]
        (errors (List.filter (fun (name, _) -> name <> "Standard") base)));
  run "a change is audited where it can break the library's structure" (fun () ->
      let root = temporary_directory "graded-library-wiring" in
      let write name body =
        let path = Filename.concat root (String.concat "/" (String.split_on_char '.' name) ^ ".grd") in
        ignore (List.fold_left (fun directory part ->
            let directory = Filename.concat directory part in
            (try Unix.mkdir directory 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ()); directory)
            root (List.rev (List.tl (List.rev (String.split_on_char '.' name)))));
        Out_channel.with_open_text path (fun out -> output_string out ("theory " ^ name ^ " where\n" ^ body)) in
      List.iter (fun (name, body) -> write name body)
        ["Prelude.Prelude", ""; "Standard", "import A.A public\n"; "A.A", "import A.Leaf public\n"; "A.Leaf", ""];
      let workspace = Graded_editor.Workspace.create root in
      check "a library is a root that supplies the prelude"
        (Library_wiring.is_library workspace
         && not (Library_wiring.is_library (Graded_editor.Workspace.create (Filename.concat root "A"))));
      let header name body = name, Some (snd (document name body)) in
      let audit changes names =
        Library_wiring.audit_change ~before:(Library_wiring.disk workspace) ~after:(Library_wiring.disk ~changes workspace) names in
      let lemma = "/// A fact.\nlemma fact: shows ⊤ by truth\n" in
      check_eq "an edit that keeps the structure is clean" ~show:(String.concat "; ") []
        (audit [header "A.Leaf" lemma] ["A.Leaf"]);
      check_eq "an edit of the library's owner that keeps its exports is clean" ~show:(String.concat "; ") []
        (audit [header "Standard" "import A.A public\n"] ["Standard"]);
      check_eq "a new theory its owner does not export" ~show:(String.concat "; ") ["A.A: missing public import A.Other"]
        (audit [header "A.Other" ""] ["A.Other"]);
      check_eq "a new directory, with neither its owner nor its parent's export" ~show:(String.concat "; ")
        ["A.A: missing public import A.B.B"; "A.B: missing directory owner A.B.B"]
        (audit [header "A.B.Deep" ""] ["A.B.Deep"]);
      check_eq "a new directory wired through owners at every level" ~show:(String.concat "; ") []
        (audit [header "A.B.Deep" ""; header "A.B.B" "import A.B.Deep public\n";
                header "A.A" "import A.B.B public\nimport A.Leaf public\n"] ["A.B.Deep"; "A.B.B"; "A.A"]);
      check_eq "a removed theory its owner still exports" ~show:(String.concat "; ") ["A.A: unexpected import A.Leaf"]
        (audit ["A.Leaf", None] ["A.Leaf"]);
      check_eq "a public import outside an owner, and an unknown one" ~show:(String.concat "; ")
        ["A.Leaf: public import outside a directory owner: A.Missing"; "A.Leaf: unknown import A.Missing"]
        (audit [header "A.Leaf" "import A.Missing public\n"] ["A.Leaf"]);
      check_eq "a theory beginning with a sibling's subject" ~show:(String.concat "; ")
        ["A: A.Leaf, A.LeafSemantics share the subject prefix Leaf; put them in a subject directory A.Leaf"]
        (audit [header "A.LeafSemantics" ""; header "A.A" "import A.Leaf public\nimport A.LeafSemantics public\n"]
           ["A.LeafSemantics"; "A.A"]);
      check_eq "a new directory holding one theory is reported, not refused"
        ~show:(fun (reported, refused) -> String.concat "; " reported ^ " | " ^ String.concat "; " refused)
        (["A.B: the directory holds the one theory A.B.Deep; a standalone theory needs no directory"], [])
        (let changes = [header "A.B.Deep" ""; header "A.B.B" "import A.B.Deep public\n";
                        header "A.A" "import A.B.B public\nimport A.Leaf public\n"]
         and names = ["A.B.Deep"; "A.B.B"; "A.A"] in
         (List.filter (String.starts_with ~prefix:"A.B:") (Library_wiring.conventions (Library_wiring.disk ~changes workspace) names),
          audit changes names));
      check_eq "an ordinary theory importing a directory's owner" ~show:(String.concat "; ")
        ["A.Leaf: imports the directory owner A.A rather than the theories that own what it uses"]
        (audit [header "A.Leaf" "import A.A\n"] ["A.Leaf"]
         |> List.filter (fun defect -> String.starts_with ~prefix:"A.Leaf: imports" defect));
      check_eq "new names abbreviating an operation or spelt the American way" ~show:(String.concat "; ")
        ["A.Leaf: mul_comm abbreviates multiply as mul"; "A.Leaf: normalized spells normalised the American way"]
        (audit [header "A.Leaf" "/// A.\nlemma mul_comm: shows ⊤ by truth\n/// B.\ndef normalized : prop where normalized = ⊤\n"]
           ["A.Leaf"]);
      let named = "import A.A\n/// A.\nlemma mul_comm: shows ⊤ by truth\n" in
      write "A.Leaf" named;
      check_eq "a name or import the theory already had is not the change's" ~show:(String.concat "; ") []
        (audit [header "A.Leaf" (named ^ lemma)] ["A.Leaf"]);
      check_eq "nor is it once the theory moves" ~show:(String.concat "; ") []
        (audit [header "A.Other" named; "A.Leaf", None;
                header "A.A" "import A.Other public\n"] ["A.Other"; "A.Leaf"; "A.A"]);
      check_eq "a family that gains a member is broken anew" ~show:(String.concat "; ")
        ["A: A.Leaf, A.LeafLaws, A.LeafSemantics share the subject prefix Leaf; put them in a subject directory A.Leaf"]
        (write "A.LeafSemantics" ""; write "A.A" "import A.Leaf public\nimport A.LeafSemantics public\n";
         let found = audit [header "A.LeafLaws" "";
                            header "A.A" "import A.Leaf public\nimport A.LeafLaws public\nimport A.LeafSemantics public\n"]
             ["A.LeafLaws"; "A.A"] in
         Sys.remove (Filename.concat root "A/LeafSemantics.grd"); write "A.A" "import A.Leaf public\n"; found);
      check "the conventions an unchanged theory breaks are reported for it"
        (List.mem "A.Leaf: mul_comm abbreviates multiply as mul" (Library_wiring.conventions (Library_wiring.disk workspace) ["A.Leaf"]));
      write "A.Leaf" "";
      (* A defect where the change does not act is not its own. *)
      write "Standard" "";
      check_eq "an edit inside a directory leaves an incomplete root alone" ~show:(String.concat "; ") []
        (audit [header "A.Leaf" lemma] ["A.Leaf"]));
  run "each library is audited at and below its namespaces, across its requirements" (fun () ->
      (* core supplies the prelude; model owns a subtree nested in core's
         Language; logic owns Language.Model, whose owner re-exports model's
         subtree. *)
      let shelf = temporary_directory "graded-library-shelf" in
      let write library name body =
        let root = Filename.concat shelf library in
        let path = Filename.concat root (String.concat "/" (String.split_on_char '.' name) ^ ".grd") in
        ignore (List.fold_left (fun directory part ->
            let directory = Filename.concat directory part in
            (try Unix.mkdir directory 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ()); directory)
            shelf (library :: List.rev (List.tl (List.rev (String.split_on_char '.' name)))));
        Out_channel.with_open_text path (fun out -> output_string out ("theory " ^ name ^ " where\n" ^ body)) in
      let manifest library text =
        Out_channel.with_open_text (Filename.concat (Filename.concat shelf library) Graded_editor.Library.manifest_file)
          (fun out -> output_string out text) in
      List.iter (fun (name, body) -> write "core" name body)
        ["Prelude.Prelude", ""; "Standard", "import Language.Language public\n";
         "Language.Language", "import Language.Basic public\n"; "Language.Basic", ""];
      List.iter (fun (name, body) -> write "model" name body)
        ["Language.Model.Spec.Spec", "import Language.Model.Spec.Basic public\n";
         "Language.Model.Spec.Basic", "import Language.Basic\n"];
      List.iter (fun (name, body) -> write "logic" name body)
        ["Language.Model.Model", "import Language.Model.Proof.Proof public\nimport Language.Model.Spec.Spec public\n";
         "Language.Model.Proof.Proof", "import Language.Model.Proof.Rules public\n";
         "Language.Model.Proof.Rules", "import Language.Model.Spec.Basic\n"];
      manifest "core" {|{"name": "core", "namespaces": ["Language", "Prelude", "Standard"]}|};
      manifest "model" {|{"name": "model", "requires": ["core"], "namespaces": ["Language.Model.Spec"]}|};
      manifest "logic" {|{"name": "logic", "requires": ["core", "model"], "namespaces": ["Language.Model"]}|};
      let errors library = (Library_wiring.audit ~search:[shelf] (Filename.concat shelf library)).errors in
      List.iter (fun library ->
          check_eq ("the library " ^ library ^ " is wired") ~show:(String.concat "; ") [] (errors library))
        ["core"; "model"; "logic"];
      check_eq "the logic's namespace is reached from its owner" ~show:string_of_int 3
        (Library_wiring.audit ~search:[shelf] (Filename.concat shelf "logic")).reachable;
      let owners library = match Graded_editor.Library.resolve ~search:[shelf] (Filename.concat shelf library) with
        | Ok resolved -> Library_wiring.owners resolved
        | Error message -> failwith message in
      check_eq "a library governing its root is reached from its owner" ~show:(String.concat ", ")
        ["Standard"] (owners "core");
      check_eq "another from its namespaces' owners" ~show:(String.concat ", ")
        ["Language.Model.Spec.Spec"] (owners "model");
      check_eq "and only from those of its own" ~show:(String.concat ", ") ["Language.Model.Model"] (owners "logic");
      write "logic" "Language.Model.Model" "import Language.Model.Proof.Proof public\n";
      check_eq "a namespace's owner re-exports the subtree a requirement owns" ~show:(String.concat "; ")
        ["Language.Model.Model: missing public import Language.Model.Spec.Spec"] (errors "logic");
      write "logic" "Language.Model.Model" "import Language.Model.Proof.Proof public\nimport Language.Model.Spec.Spec public\n";
      write "model" "Language.Model.Spec.Basic" "import Language.Model.Proof.Rules\n";
      check_eq "a library does not see the libraries built on it" ~show:(String.concat "; ")
        ["Language.Model.Spec.Basic: unknown import Language.Model.Proof.Rules"] (errors "model");
      write "model" "Language.Model.Spec.Basic" "import Language.Basic\n";
      write "logic" "Language.Model.Proof.Rules" "import Language.Basic\nimport Language.Model.Spec.Basic\n";
      manifest "logic" {|{"name": "logic", "requires": ["model"], "namespaces": ["Language.Model"]}|};
      check_eq "a library imports only from the libraries it requires, the prelude's included" ~show:(String.concat "; ")
        ["Language.Model.Proof.Rules: the theory Language.Model.Proof.Rules of the library logic cannot import \
          Language.Basic of the library core, which logic does not require; add \"core\" to the requirements in its library.json";
         "library root: the implicit prelude cannot be imported: the theory Language.Model.Model of the library logic \
          cannot import Prelude.Prelude of the library core, which logic does not require; add \"core\" to the \
          requirements in its library.json"]
        (errors "logic");
      manifest "logic" {|{"name": "logic", "requires": ["core", "model"], "namespaces": ["Language.Model"]}|};
      write "logic" "Language.Model.Proof.Rules" "import Language.Model.Spec.Basic\n";
      write "logic" "Language.Model.Proof.Stray" "";
      write "logic" "Language.Model.Spec.Extra" "";
      check_eq "an unexported theory, and one of another library's namespace" ~show:(String.concat "; ")
        ["Language.Model.Proof.Proof: missing public import Language.Model.Proof.Stray";
         "Language.Model.Proof.Stray: unreachable from the owners of the library's namespaces, Language.Model.Model";
         "Language.Model.Spec.Extra: the library model owns it, beneath its own root"]
        (errors "logic");
      Sys.remove (Filename.concat shelf "logic/Language/Model/Spec/Extra.grd");
      Sys.remove (Filename.concat shelf "logic/Language/Model/Proof/Stray.grd");
      let workspace = match Graded_editor.Library.resolve ~search:[shelf] (Filename.concat shelf "logic") with
        | Ok libraries -> Graded_editor.Library.workspace libraries
        | Error message -> failwith message in
      check "a resolved library is a library without the prelude" (Library_wiring.is_library workspace);
      let header name body = name, Some (snd (document name body)) in
      let audit changes names =
        Library_wiring.audit_change ~before:(Library_wiring.disk workspace) ~after:(Library_wiring.disk ~changes workspace) names in
      check_eq "a change to a namespace's owner keeps the required subtree" ~show:(String.concat "; ")
        ["Language.Model.Model: missing public import Language.Model.Spec.Spec"]
        (audit [header "Language.Model.Model" "import Language.Model.Proof.Proof public\n"] ["Language.Model.Model"]);
      check_eq "a new theory its owner does not export" ~show:(String.concat "; ")
        ["Language.Model.Proof.Proof: missing public import Language.Model.Proof.New"]
        (audit [header "Language.Model.Proof.New" ""] ["Language.Model.Proof.New"]));
  finish ()
