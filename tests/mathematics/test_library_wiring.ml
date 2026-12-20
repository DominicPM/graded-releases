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
      check "a library is a root that supplies the prelude"
        (Library_wiring.is_library root && not (Library_wiring.is_library (Filename.concat root "A")));
      let header name body = name, Some (snd (document name body)) in
      let audit changes names =
        Library_wiring.audit_change ~before:(Library_wiring.disk root) ~after:(Library_wiring.disk ~changes root) names in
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
         (List.filter (String.starts_with ~prefix:"A.B:") (Library_wiring.conventions (Library_wiring.disk ~changes root) names),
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
        (List.mem "A.Leaf: mul_comm abbreviates multiply as mul" (Library_wiring.conventions (Library_wiring.disk root) ["A.Leaf"]));
      write "A.Leaf" "";
      (* A defect where the change does not act is not its own. *)
      write "Standard" "";
      check_eq "an edit inside a directory leaves an incomplete root alone" ~show:(String.concat "; ") []
        (audit [header "A.Leaf" lemma] ["A.Leaf"]));
  finish ()
