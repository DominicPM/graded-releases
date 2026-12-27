(** Libraries resolve their requirements on a search path, own their
    namespaces by longest prefix, and admit imports only from themselves and
    the libraries they require directly. *)
open Graded
open Check

module Library = Graded_editor.Library

let name = Theory_name.of_string

let temporary = Filename.temp_dir "graded-libraries" ""

(* A library root beneath [parent] with this manifest and these theories. *)
let library ?(parent = temporary) directory manifest theories =
  let root = Filename.concat parent directory in
  Sys.mkdir root 0o700;
  Out_channel.with_open_bin (Filename.concat root Library.manifest_file) (fun channel -> output_string channel manifest);
  List.iter (fun (theory, text) ->
      let path = Filename.concat root (Graded_editor.Workspace.file (name theory)) in
      ignore (Sys.command (Printf.sprintf "mkdir -p %s" (Filename.quote (Filename.dirname path))));
      Out_channel.with_open_bin path (fun channel -> output_string channel text)) theories;
  root

let resolved ~search root = match Library.resolve ~search root with
  | Ok libraries -> libraries
  | Error message -> failwith message

let refused label expected outcome =
  check_eq label ~show:(function Ok _ -> "resolved" | Error message -> message) (Error expected) outcome
    ~equal:(fun expected outcome -> match outcome, expected with
        | Error message, Error expected -> Text.contains message expected
        | Ok _, _ | _, Ok _ -> false)

let () =
  let core = library "core" {|{"name": "core", "namespaces": ["Language", "Sets"]}|}
      ["Sets.Basic", "theory Sets.Basic where"] in
  let shelf = Filename.concat temporary "shelf" in
  Sys.mkdir shelf 0o700;
  ignore (library ~parent:shelf "sail" {|{"name": "sail", "requires": ["core"], "namespaces": ["Language.Sail"]}|}
            ["Language.Sail.Basic", "theory Language.Sail.Basic where\nimport Sets.Basic"]);
  let model = library "model" {|{"name": "model", "requires": ["sail", "core"], "namespaces": ["Language.Model"]}|}
      ["Language.Model.Spec", "theory Language.Model.Spec where"] in
  run "requirements resolve on the search path, requirements first" (fun () ->
      let libraries = resolved ~search:[core; shelf] model in
      check_eq "order" ~show:(String.concat " ") ["core"; "sail"; "model"]
        (List.map (fun (manifest : Library.manifest) -> manifest.name) (Library.libraries libraries));
      check_eq "current" ~show:Fun.id "model" (Library.current libraries).name);
  run "the longest owned prefix decides a theory's library" (fun () ->
      let libraries = resolved ~search:[core; shelf] model in
      let owner theory = Option.fold ~none:"none" ~some:(fun (manifest : Library.manifest) -> manifest.name)
          (Library.owner libraries (name theory)) in
      check_eq "nested namespace" ~show:Fun.id "sail" (owner "Language.Sail.Basic");
      check_eq "enclosing namespace" ~show:Fun.id "core" (owner "Language.Other");
      check_eq "unowned" ~show:Fun.id "none" (owner "Topology.Basic");
      check "a theory is read from its owner's root" (Result.is_ok (Library.read libraries (name "Language.Sail.Basic")));
      check "an unowned theory is not read" (Result.is_error (Library.read libraries (name "Topology.Basic"))));
  run "imports are admitted from the library itself and its direct requirements" (fun () ->
      let libraries = resolved ~search:[core; shelf] model in
      let admits importer imported = Library.admits libraries ~importer:(name importer) (name imported) in
      check "own library" (Result.is_ok (admits "Language.Model.Spec" "Language.Model.Other"));
      check "direct requirement" (Result.is_ok (admits "Language.Model.Spec" "Language.Sail.Basic"));
      refused "a library built on the importer" "which is built on sail" (admits "Language.Sail.Basic" "Language.Model.Spec");
      refused "a requirement only of a requirement"
        "of the library model, which is built on core" (admits "Sets.Basic" "Language.Model.Spec"));
  run "the loader admits imports as the libraries do" (fun () ->
      let side = library "side" {|{"name": "side", "requires": ["model"], "namespaces": ["Side"]}|}
          ["Side.Basic", "theory Side.Basic where\nimport Language.Sail.Basic"] in
      let base = Foundation.create (Bootstrap.create ()) in
      let load libraries theory =
        Theory_loader.load (Theory_loader.create ~admit:(Library.admits libraries) base) ~read:(Library.read libraries) (name theory) in
      let upward = resolved ~search:[core; shelf] model in
      check "an import of a requirement checks"
        (Result.is_ok (load upward "Language.Sail.Basic"));
      (* [side] reaches [sail] only through [model]. *)
      let indirect = resolved ~search:[core; shelf; model] side in
      check "an import of an indirect requirement is refused at the import"
        (match load indirect "Side.Basic" with
         | Error diagnostic -> Diagnostic.code_name diagnostic.code = "import.boundary"
         | Ok _ -> false);
      (* A theory that only imports is joined rather than discovered. *)
      let authority = Theory_loader.authority ~admit:(Library.admits indirect) base in
      check "a join refuses the import as discovery does"
        (match Theory_loader.shared_check_joining ~proposals:[] ~joins:[name "Side.Basic"] authority
                 ~read:(Library.read indirect) [name "Language.Sail.Basic"] with
         | Ok (_, [_, (Theory_loader.Join_failed diagnostic, _)]) -> Diagnostic.code_name diagnostic.code = "import.boundary"
         | Ok _ | Error _ -> false));
  run "a library's workspace names the files of every resolved root and writes only its own" (fun () ->
      let module Workspace = Graded_editor.Workspace in
      let libraries = resolved ~search:[core; shelf] model in
      let workspace = Library.workspace libraries in
      let sail = Library.root libraries "sail" in
      let uri root file = Workspace.uri_of_path (Filename.concat root file) in
      let named label expected uri =
        check_eq label ~show:Fun.id expected
          (match Workspace.name_of_uri workspace uri with
           | name -> Theory_name.to_string name
           | exception Invalid_argument message -> message) in
      let refused_uri label expected uri =
        match Workspace.name_of_uri workspace uri with
        | name -> check (label ^ ": named " ^ Theory_name.to_string name) false
        | exception Invalid_argument message -> check (label ^ ": " ^ message) (Text.contains message expected) in
      check_eq "the workspace is the current library's" ~show:(Option.value ~default:"none") (Some "model")
        (Workspace.library workspace);
      named "a file of the current library" "Language.Model.Spec" (uri model "Language/Model/Spec.grd");
      named "a file of a requirement" "Language.Sail.Basic" (uri sail "Language/Sail/Basic.grd");
      named "a file of an indirect requirement" "Sets.Basic" (uri core "Sets/Basic.grd");
      refused_uri "a file in the current root that another library owns" "belongs to the library core"
        (uri model "Sets/Basic.grd");
      refused_uri "a file in the current root that no library owns" "no library owns the theory Topology.Basic"
        (uri model "Topology/Basic.grd");
      refused_uri "a file beneath no resolved root" "outside the root of this library and of every library it requires"
        (uri temporary "Elsewhere.grd");
      check "a requirement's theory is read from its root"
        (match Workspace.read workspace (name "Language.Sail.Basic") with
         | Ok source -> Source.uri source = uri sail "Language/Sail/Basic.grd"
         | Error _ -> false);
      check "the current library's theories are writable" (Result.is_ok (Workspace.writable workspace (name "Language.Model.New")));
      refused "a requirement's theory is read-only" "belongs to the library sail, not model"
        (Workspace.writable workspace (name "Language.Sail.Basic"));
      check "no directory is made in a requirement's root"
        (match Workspace.create_parents workspace (Filename.concat sail "Language/Sail/New/Theory.grd") with
         | _ -> false
         | exception Refusal.Refused {reason; _} -> Text.contains reason "in the root of the library sail");
      check "a root without a manifest names its files as before"
        (Theory_name.to_string (Workspace.name_of_uri (Workspace.create model) (uri model "Sets/Basic.grd")) = "Sets.Basic"));
  run "requirements are not transitive" (fun () ->
      let top = library "top" {|{"name": "top", "requires": ["model"], "namespaces": ["Top"]}|} [] in
      let libraries = resolved ~search:[core; shelf; model] top in
      refused "an indirect requirement" "add \"core\" to the requirements"
        (Library.admits libraries ~importer:(name "Top.Basic") (name "Sets.Basic")));
  run "a malformed or inconsistent library set is refused" (fun () ->
      let bad = library "bad" {|{"name": "Bad"}|} [] in
      refused "name" "is not lower-case words joined by hyphens" (Library.resolve ~search:[] bad);
      let missing = library "missing" {|{"name": "missing", "requires": ["absent"]}|} [] in
      refused "missing requirement" "the library absent is not found" (Library.resolve ~search:[core] missing);
      let cycles = Filename.concat temporary "cycles" in
      Sys.mkdir cycles 0o700;
      let first = library ~parent:cycles "first" {|{"name": "first", "requires": ["second"]}|} [] in
      ignore (library ~parent:cycles "second" {|{"name": "second", "requires": ["first"]}|} []);
      refused "cycle" "form a cycle: first requires second requires first" (Library.resolve ~search:[cycles] first);
      let rival = library "rival" {|{"name": "rival", "requires": ["core"], "namespaces": ["Sets"]}|} [] in
      refused "shared namespace" "the namespace Sets is owned by more than one library" (Library.resolve ~search:[core] rival);
      let twins = Filename.concat temporary "twins" in
      Sys.mkdir twins 0o700;
      ignore (library ~parent:twins "one" {|{"name": "twin"}|} []);
      ignore (library ~parent:twins "two" {|{"name": "twin"}|} []);
      let user = library "user" {|{"name": "user", "requires": ["twin"]}|} [] in
      refused "ambiguous" "the library twin is ambiguous" (Library.resolve ~search:[twins] user));
  run "a collection reads every library of a search path, none of them current" (fun () ->
      let collection = match Library.Collection.gather ~search:[core; shelf; model] with
        | Ok collection -> collection
        | Error message -> failwith message in
      check_eq "every library, each after its requirements" ~show:(String.concat " ") ["core"; "sail"; "model"]
        (List.map (fun (manifest : Library.manifest) -> manifest.name) (Library.Collection.libraries collection));
      check "a theory is read from its owner's root across libraries"
        (Result.is_ok (Library.Collection.read collection (name "Language.Sail.Basic"))
         && Result.is_ok (Library.Collection.read collection (name "Language.Model.Spec")));
      check_eq "the root of a nested namespace's owner" ~show:(Option.value ~default:"none")
        (Some (Filename.concat shelf "sail")) (Library.Collection.root collection (name "Language.Sail.Basic"));
      check_eq "a gathered library's root is found by its name" ~show:(Option.value ~default:"none")
        (Some (Filename.concat shelf "sail")) (Library.Collection.library_root collection "sail");
      check "a name not gathered has no root" (Library.Collection.library_root collection "absent" = None);
      check "an unowned theory is not read" (Result.is_error (Library.Collection.read collection (name "Topology.Basic")));
      let unrelated = library "unrelated" {|{"name": "unrelated", "namespaces": ["Sets"]}|} [] in
      refused "a namespace owned by two unrelated libraries" "the namespace Sets is owned by more than one library"
        (Library.Collection.gather ~search:[core; unrelated]));
  run "a span reads every library on the path and writes those named, which a manifest may create" (fun () ->
      let module Workspace = Graded_editor.Workspace in
      let repository = Filename.concat temporary "repository" in
      Sys.mkdir repository 0o700;
      let math = library ~parent:repository "math" {|{"name": "math", "namespaces": ["Language"]}|}
          ["Language.Sail.Basic", "theory Language.Sail.Basic where"; "Language.Other", "theory Language.Other where"] in
      ignore (library ~parent:repository "tools" {|{"name": "tools", "requires": ["math"], "namespaces": ["Tools"]}|} []);
      refused "a writable name that is no library name" "is not a library name" (Library.span ~search:[repository] ~writable:["Sail"] math);
      let libraries = match Library.span ~search:[repository] ~writable:["sail"] math with
        | Ok libraries -> libraries | Error message -> failwith message in
      check_eq "every library on the path is read" ~show:(String.concat " ") ["math"; "tools"]
        (List.map (fun (manifest : Library.manifest) -> manifest.name) (Library.libraries libraries));
      check_eq "the libraries written" ~show:(String.concat " ") ["math"; "sail"] (Library.writable libraries);
      let sail = Filename.concat repository "sail" in
      let manifest = {|{"name": "sail", "requires": ["math"], "namespaces": ["Language.Sail"]}|} in
      refused "a new library not named writable" "tools"
        (Library.propose libraries [Filename.concat repository "tools", {|{"name": "tools", "namespaces": ["Tools", "Other"]}|}]);
      refused "a new library outside the library path" "library path"
        (Library.propose libraries [Filename.concat temporary "sail", manifest]);
      refused "a new library whose namespace another owns" "owned by more than one library"
        (Library.propose libraries [sail, {|{"name": "sail", "requires": ["math"], "namespaces": ["Language"]}|}]);
      let proposed = match Library.propose libraries [sail, manifest] with
        | Ok proposed -> proposed | Error message -> failwith message in
      let owner libraries theory = Option.fold ~none:"none" ~some:(fun (manifest : Library.manifest) -> manifest.name)
          (Library.owner libraries (name theory)) in
      check_eq "the proposed library owns its namespace" ~show:Fun.id "sail" (owner proposed "Language.Sail.Basic");
      check_eq "a proposal leaves the session's libraries unchanged" ~show:Fun.id "math" (owner libraries "Language.Sail.Basic");
      check "a proposal's workspace names a theory in the root it creates"
        (Workspace.path (Library.workspace proposed) (name "Language.Sail.Basic") = Ok (Filename.concat sail "Language/Sail/Basic.grd"));
      check "a proposal's workspace makes directories in the root it creates"
        (match Workspace.create_parents (Library.workspace proposed) (Filename.concat sail "Language/Sail/Basic.grd") with
         | _ -> Sys.file_exists (Filename.concat sail "Language/Sail")
         | exception Refusal.Refused _ -> false);
      Library.adopt libraries proposed;
      check_eq "an adopted proposal is the session's" ~show:Fun.id "sail" (owner libraries "Language.Sail.Basic");
      check "the session's workspace names the new root"
        (Workspace.path (Library.workspace libraries) (name "Language.Sail.Basic") = Ok (Filename.concat sail "Language/Sail/Basic.grd"));
      check "a refresh reads the libraries again from disk" (Library.refresh libraries = Ok ());
      check_eq "without the manifest on disk, the namespace returns to its enclosing owner" ~show:Fun.id "math"
        (owner libraries "Language.Sail.Basic");
      Out_channel.with_open_bin (Filename.concat sail Library.manifest_file) (fun channel -> output_string channel manifest);
      check "a refresh finds a library written since" (Library.refresh libraries = Ok ());
      check_eq "once written, the new library owns its namespace" ~show:Fun.id "sail" (owner libraries "Language.Sail.Basic"));
  run "a library pinned to a release resolves only with a prover of that release" (fun () ->
      let pins = Filename.concat temporary "pins" in
      Sys.mkdir pins 0o700;
      let pinned release = Printf.sprintf {|{"name": "user", "requires": ["core"], "namespaces": ["User"], "prover": %S}|} release in
      let manifest text = match Library.parse_manifest ~path:"library.json" text with
        | Ok manifest -> manifest | Error message -> failwith message in
      let pin = manifest (pinned "2026-12-27") and unpinned = manifest {|{"name": "user"}|} in
      check "a prover of the pinned release satisfies the pin" (Library.check_pin ~prover:"2026-12-27" pin = Ok ());
      refused "a prover of another release does not, naming both"
        "the library user requires Graded release 2026-12-27, but this prover is release 2026-12-27-2: use release 2026-12-27"
        (Library.check_pin ~prover:"2026-12-27-2" pin);
      refused "nor does a development build of the pinned release"
        "but this prover is the development build 2026-12-27-dev, which satisfies no pin: use release 2026-12-27"
        (Library.check_pin ~prover:"2026-12-27-dev" pin);
      check "a library that pins nothing is checked by any prover"
        (List.for_all (fun prover -> Library.check_pin ~prover unpinned = Ok ()) ["2026-12-27"; "2026-12-27-dev"]);
      refused "a pin naming a development version is malformed"
        "pins the prover to \"2026-12-27-dev\", a development version, which no prover satisfies: pin a release, such as 2026-12-27"
        (Library.parse_manifest ~path:"library.json" (pinned "2026-12-27-dev"));
      (* This prover resolves a library pinned to its version exactly when it is a released build. *)
      let current = library ~parent:pins "current"
          (pinned (Option.value (Release.development Release.version) ~default:Release.version)) [] in
      check "a pin naming this prover's release resolves, unless the prover is a development build"
        (Result.is_ok (Library.resolve ~search:[core] current) = Option.is_none (Release.development Release.version));
      let other = if Release.version = "2000-01-01" then "2000-01-02" else "2000-01-01" in
      let older = library ~parent:pins "older" (pinned other) [] in
      refused "a pin naming another release is refused, naming both"
        (Printf.sprintf "the library user requires Graded release %s, but this prover is " other)
        (Library.resolve ~search:[core] older);
      (* A requirement's pin binds its dependants' resolutions too. *)
      let shelf = Filename.concat pins "shelf" in
      Sys.mkdir shelf 0o700;
      ignore (library ~parent:shelf "base" (Printf.sprintf {|{"name": "base", "namespaces": ["Base"], "prover": %S}|} other) []);
      let dependant = library ~parent:pins "dependant" {|{"name": "dependant", "requires": ["base"], "namespaces": ["Dependant"]}|} [] in
      refused "a requirement pinned to another release" "the library base requires Graded release"
        (Library.resolve ~search:[shelf] dependant);
      refused "a pin that is no release identifier" "which is not a release identifier"
        (Library.parse_manifest ~path:"library.json" {|{"name": "user", "prover": "latest"}|});
      check_eq "a manifest without a pin pins nothing" ~show:(Option.value ~default:"none") None
        (match Library.parse_manifest ~path:"library.json" {|{"name": "user"}|} with
         | Ok manifest -> manifest.prover | Error message -> Some message));
  run "a manifest may give the address of the library's documentation" (fun () ->
      check_eq "the address is read" ~show:(Option.value ~default:"none") (Some "https://example.org/knots/")
        (match Library.parse_manifest ~path:"library.json" {|{"name": "knots", "documentation": "https://example.org/knots/"}|} with
         | Ok manifest -> manifest.documentation | Error message -> Some message);
      refused "an empty address is refused" "gives an empty documentation address"
        (Library.parse_manifest ~path:"library.json" {|{"name": "knots", "documentation": ""}|}));
  run "a lock records the prover and every requirement's sources, and differs when they do" (fun () ->
      let module Lock = Graded_editor.Library_lock in
      let locks = Filename.concat temporary "locks" in
      Sys.mkdir locks 0o700;
      let base = library ~parent:locks "base" {|{"name": "base", "namespaces": ["Base"]}|}
          ["Base.Fact", "theory Base.Fact where"; "Base.Deep.Fact", "theory Base.Deep.Fact where"] in
      let user = library ~parent:locks "user" {|{"name": "user", "requires": ["base"], "namespaces": ["User"]}|}
          ["User.Top", "theory User.Top where\nimport Base.Fact"] in
      let prover = {Lock.release = Release.version; kernel = Trusted_identity.digest; build = "build"} in
      let lock () = Lock.of_libraries ~prover (resolved ~search:[locks] user) in
      let first = lock () in
      check_eq "the current library and its requirements" ~show:(String.concat " ") ["user"; "base"]
        (first.current :: List.map (fun (entry : Lock.library) -> entry.name) first.libraries);
      check_eq "a requirement's root is relative to the current library's" ~show:(String.concat " ") ["../base"]
        (List.map (fun (entry : Lock.library) -> entry.root) first.libraries);
      check_eq "no commit outside a Git checkout" ~show:(String.concat " ") []
        (List.filter_map (fun (entry : Lock.library) -> entry.commit) first.libraries);
      check_eq "the same libraries give the same bytes" ~show:Fun.id (Lock.render first) (Lock.render (lock ()));
      check "the text reads back as the lock" (Lock.parse ~path:"library.lock" (Lock.render first) = Ok first);
      check "a lock agrees with itself" (Lock.difference ~locked:first (lock ()) = None);
      refused "a malformed lock" "the lock file library.lock is malformed" (Lock.parse ~path:"library.lock" {|{"library": 1}|});
      (* The current library's own sources are what is built, not recorded. *)
      Out_channel.with_open_bin (Filename.concat user "User/Top.grd") (fun channel -> output_string channel "theory User.Top where");
      check "an edit of the current library leaves the lock" (Lock.difference ~locked:first (lock ()) = None);
      (* Research state beneath a root is no source. *)
      Sys.mkdir (Filename.concat base ".graded") 0o700;
      Out_channel.with_open_bin (Filename.concat base ".graded/Base.grd") (fun channel -> output_string channel "state");
      check "hidden entries are no sources" (Lock.difference ~locked:first (lock ()) = None);
      Out_channel.with_open_bin (Filename.concat base "Base/Deep/Fact.grd") (fun channel -> output_string channel "theory Base.Deep.Fact where\n");
      let edited = lock () in
      check "an edit of a requirement's theory changes its digest"
        (match Lock.difference ~locked:first edited with
         | Some difference -> Text.contains difference "the digest of the library base"
         | None -> false);
      check "another kernel differs, naming both identities"
        (match Lock.difference ~locked:first {first with prover = {prover with kernel = "other"}} with
         | Some difference -> Text.contains difference "the prover's kernel is other, but the lock records"
         | None -> false);
      check "another build differs" (Lock.difference ~locked:first {first with prover = {prover with build = "other"}} <> None);
      check "a library no longer required differs"
        (match Lock.difference ~locked:first {first with libraries = []} with
         | Some difference -> Text.contains difference "the lock records the library base, which is no longer required"
         | None -> false);
      check "a library newly required differs"
        (match Lock.difference ~locked:{first with libraries = []} first with
         | Some difference -> Text.contains difference "the lock records no such library"
         | None -> false));
  run "a library store gives a library's sources only as their digests name them" (fun () ->
      let module Lock = Graded_editor.Library_lock in
      let module Store = Graded_editor.Library_store in
      let stores = Filename.concat temporary "stores" in
      Sys.mkdir stores 0o700;
      let base = library ~parent:stores "base" {|{"name": "base", "namespaces": ["Base"]}|} ["Base.Fact", "theory Base.Fact where"] in
      let directory = Filename.concat stores "store" in
      let digest = match Store.publish ~root:base ~version:"2026-12-27" directory with
        | Ok publication -> publication.digest
        | Error message -> failwith message in
      check_eq "the published digest is the lock's" ~show:Fun.id (Lock.digest base) digest;
      let store = match Store.open_store directory with Ok store -> store | Error message -> failwith message in
      check "the release names the sources" (Store.release store ~name:"base" ~version:"2026-12-27" = Ok (Some digest));
      refused "a release is never republished with other sources" "is never published again with other sources"
        (Out_channel.with_open_bin (Filename.concat base "Base/Fact.grd") (fun channel -> output_string channel "theory Base.Fact where\n");
         Store.publish ~root:base ~version:"2026-12-27" directory);
      (* A listing naming a path beyond the root is refused, even under the
         digest of its own text. *)
      let escaping = Lock.listing [Library.manifest_file, List.assoc Library.manifest_file (Lock.sources base);
                                   "../Escape.grd", String.make 64 '0'] in
      let forged = Lock.digest_of_listing escaping in
      Out_channel.with_open_bin (Filename.concat directory ("libraries/base/" ^ forged ^ ".sources"))
        (fun channel -> output_string channel escaping);
      refused "a path beyond the root" "names the path \"../Escape.grd\""
        (Store.entry store ~name:"base" ~digest:forged);
      (* A fetch's temporary directory beside the libraries is no library. *)
      let fetched = Filename.concat stores "fetched" in
      Sys.mkdir fetched 0o700;
      ignore (library ~parent:fetched ".base.1.tmp" {|{"name": "base", "namespaces": ["Base"]}|} []);
      check_eq "hidden directories are not offered" ~show:(String.concat " ") [] (Library.offered fetched));
  ignore (Sys.command (Printf.sprintf "rm -rf %s" (Filename.quote temporary)));
  finish ()
