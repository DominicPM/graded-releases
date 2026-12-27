(** A private research context is checked over the prelude, as the loader
    checks every source theory outside it ({!Graded.Namespace.needs_prelude}).
    A theory exports none of its private imports, the prelude among them, so
    a context assembled from imports alone gets nothing from them: without
    the rule, the prelude's notation, tuple patterns and facts are absent
    from a context whose imports all have them. The foundation alone keeps
    none of it until a declaration imports something. *)
open Graded
open Graded_research
open Check

module J = Graded_wire.Json

let base = Foundation.create (Bootstrap.create ())
let environment = Research_environment.create ~jobs:4 ~before_install:ignore ~build:"test"
    ~workspace:(Graded_editor.Workspace.create "../src/mathematics") base

(* The [let] binding is [Function.Basic]'s own notation, and the tuple
   pattern its bound position accepts is the prelude's [Prelude.Product]
   syntax; [Function.Basic] imports the prelude privately and nothing else. *)
let pattern = "lemma swap_pattern: shows (let (a, b) = p in (b, a)) = (snd p, fst p)"

let goal_count context declaration =
  J.field "goalCount" J.as_integer
    (Research_branches.receipt "branch" (Research_branches.formulate context declaration))

let rejected context declaration =
  match Research_branches.formulate context declaration with
  | _ -> None
  | exception Diagnostic.Rejected diagnostic -> Some (Diagnostic.code_name diagnostic.code)

let () =
  run "a context combining imports parses a prelude tuple pattern" (fun () ->
      let context = Research_branches.open_context environment ~imports:["Function.Basic"] () in
      check_eq "the declaration opens its obligation" ~show:string_of_int 1 (goal_count context pattern);
      check_eq "the prelude is not among the theories the context opened" ~show:(String.concat ",")
        ["Function.Basic"] context.imports);

  run "naming the prelude among the imports neither duplicates nor conflicts" (fun () ->
      let context = Research_branches.open_context environment
          ~imports:["Prelude.Prelude"; "Function.Basic"] () in
      check_eq "the declaration opens its obligation" ~show:string_of_int 1 (goal_count context pattern);
      check_eq "both are opened as the agent asked" ~show:(String.concat ",")
        ["Prelude.Prelude"; "Function.Basic"] context.imports);

  run "a pinned theory of the workspace parses it the same way" (fun () ->
      let context = Research_branches.open_context environment ~theory:"Function.Basic" () in
      check_eq "the declaration opens its obligation" ~show:string_of_int 1 (goal_count context pattern));

  run "an import among a context's declarations brings the prelude with it" (fun () ->
      let context = Research_branches.open_context environment
          ~declarations:"open import Function.Basic" () in
      check_eq "the declaration opens its obligation" ~show:string_of_int 1 (goal_count context pattern));

  run "the foundation alone is the foundation" (fun () ->
      let context = Research_branches.open_context environment () in
      check_eq "no source is loaded for it" ~show:string_of_int 0 (List.length context.sources);
      check_eq "a prelude tuple is unparsable until something is imported" ~show:(Option.value ~default:"parsed")
        (Some "parse.expected") (rejected context pattern));

  (* A checkpoint restores its context as it was opened, whatever the number
     of its imports: a combination of none is over the prelude, as the
     foundation is not, and a combination of one is not the theory pinned. *)
  let kind = function
    | Research_branches.Foundation -> "foundation" | Pinned name -> "pinned " ^ name
    | Combined -> "combined" | Captured -> "captured" in
  (* A statement of the prelude's alone: its pair and projection. *)
  let pair = "lemma pair_first: shows fst (a, b) = a" in
  let restored ?(declaration = pattern) context =
    let recipe = Research_branches.checkpoint (Research_branches.formulate context declaration) in
    (Research_branches.restore environment recipe).context.kind in
  run "a checkpoint records how its context was opened" (fun () ->
      check_eq "a combination of no imports" ~show:kind Research_branches.Combined
        (restored ~declaration:pair (Research_branches.open_context environment ~imports:[] ()));
      check_eq "a combination of one import" ~show:kind Research_branches.Combined
        (restored (Research_branches.open_context environment ~imports:["Function.Basic"] ()));
      check_eq "a pinned theory" ~show:kind (Research_branches.Pinned "Function.Basic")
        (restored (Research_branches.open_context environment ~theory:"Function.Basic" ())));

  run "a checkpoint without a kind is read by the number of its imports" (fun () ->
      let legacy ?(declaration = pattern) context =
        match Research_branches.checkpoint (Research_branches.formulate context declaration) with
        | J.Object fields -> J.Object (List.filter (fun (name, _) -> name <> "kind" && name <> "theory") fields)
        | _ -> assert false in
      let recipe = legacy (Research_branches.open_context environment ~imports:["Function.Basic"] ()) in
      check_eq "one import is the theory pinned" ~show:kind (Research_branches.Pinned "Function.Basic")
        (Research_branches.restore environment recipe).context.kind;
      (* So a combination of none was restored at the foundation, where the
         prelude's pair does not parse. *)
      let recipe = legacy ~declaration:pair (Research_branches.open_context environment ~imports:[] ()) in
      check_eq "no imports are the foundation" ~show:(Option.value ~default:"restored") (Some "parse.expected")
        (match Research_branches.restore environment recipe with
         | _ -> None
         | exception Diagnostic.Rejected diagnostic -> Some (Diagnostic.code_name diagnostic.code)));

  run "an image-backed EOF capture preserves the final nominal theory" (fun () ->
      let root = temporary_directory "graded-image-capture-" in
      let text = "theory Owned where\ndef beacon : prop where beacon = ⊤\ndef later : prop where later = beacon\n" in
      let path = Filename.concat root "Owned.grd" in
      Out_channel.with_open_text path (fun channel -> output_string channel text);
      Out_channel.with_open_text (Filename.concat root "Upper.grd") (fun channel ->
          output_string channel "theory Upper where\nimport Owned\n");
      let directory = Filename.concat root "images" and secret = String.make 32 'c' in
      let with_environment action =
        let images = Theory_image.create ~secret ~directory () in
        Fun.protect ~finally:(fun () -> Theory_image.close images) (fun () ->
            let authority = Theory_loader.authority ~verifier:(Theory_image.verifier images) base in
            let environment = Research_environment.create ~jobs:1 ~authority ~before_install:ignore ~build:"test" ~workspace:(Graded_editor.Workspace.create root) base in
            let upper = Research_branches.open_context environment ~theory:"Upper" () in
            Theory_image.drain images;
            action images environment upper) in
      with_environment (fun _ _ _ -> ());
      with_environment (fun images environment upper ->
          check "the import was actually installed from its whole image" ((Theory_image.usage images).installed = 1);
          let read, _ = Research_environment.captured_read environment in
          let load name = snd (Theory_loader.shared_load ~jobs:1 environment.authority ~read (Theory_name.of_string name) |> success) in
          let warm_upper = load "Upper" in
          let entry = load "Owned" in
          let later theory = List.hd (Theory.fact theory (Ident.of_string "Owned.later.def")).theorems in
          (* Asked about its commands, the import is checked again from its
             source; importers observe no change, so it keeps the theory and
             identity they hold, and they stay warm. *)
          check "a source check of the import keeps the nominal theory its importers hold"
            (Kernel.Signature.admits (Theory.signature upper.theory) (later entry.theory)
             && (load "Upper").identity == warm_upper.identity);
          let uri = "file://" ^ path in
          let version, captured, branch = Research_branches.capture_live environment ~version:0 ~uri ~line:3 ~character:0 () in
          check "a closed file is at version 0, whether or not it is asked for" (version = 0);
          check "EOF uses the exact checked nominal signature"
            (Theory.signature captured.theory == Theory.signature entry.theory && branch = None);
          check "EOF retains the theory's declarations"
            ((Theory.fact captured.theory (Ident.of_string "Owned.later.def")).theorems <> []);
          let _, interior, _ = Research_branches.capture_live environment ~uri ~line:2 ~character:0 () in
          let declares name = match Theory.fact interior.theory (Ident.of_string name) with
            | fact -> fact.theorems <> [] | exception Refusal.Refused _ -> false in
          check "an interior capture is of the scope at its position, not the final one"
            (declares "Owned.beacon.def" && not (declares "Owned.later.def"));
          let mismatched = match Research_branches.capture_live environment ~version:1 ~uri ~line:3 ~character:0 () with
            | _ -> false
            | exception Tool_failure.Failed failure -> failure.code = Source_version in
          check "any version other than the current one refuses the capture" mismatched));

  finish ()
