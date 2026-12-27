(** The theories of an ancestry that no import makes visible, and what
    support and the diagnostics read of them.

    An importer keeps each theory of its ancestry as the readers of a
    hidden theory read it, not whole, and tells a visible theory by a weak
    pointer to its exported declarations. Whatever it keeps, a theory
    reached only through a private import is hidden, one any import exports
    is not, support finds the hidden theory's facts, every theorem of each
    in the order of their names, as the theory itself states them, and no
    answer depends on whether a collection has run. *)
open Graded
open Check

let id = Ident.of_string

let checked ?(imports = []) base text = (success (check_document ~imports base text)).Theory_document.theory

let hidden_names theory = List.map (fun (name, _) -> Theory_name.to_string name) (Theory.hidden theory)

let lower_text = String.concat "\n" [
    "theory Lower where";
    "locale Base = fixes p : prop assumes h : p where";
    "  lemma first: shows p by exact h";
    "end";
    "def value : prop where value = ⊤";
    "lemma own: shows value by (simp add: value.def)";
    "lemma both: shows value ∧ value by (simp add: value.def)"]

(* Lower, Middle importing it privately, and Umbrella re-exporting it. *)
let tower base =
  let lower = checked base lower_text in
  let middle = checked ~imports:[lower] base "theory Middle where\nimport Lower\ndef middle : prop where middle = ⊤" in
  let umbrella = checked ~imports:[lower] base "theory Umbrella where\nimport Lower public" in
  lower, middle, umbrella

let import base name imports = Theory.import ~name:(Theory_name.of_string name) base imports

(* The theorems support finds beyond the theory's visible facts. *)
let hidden_theorems theory =
  let _, theorems = Theory.support theory in
  let visible = List.length (List.concat_map (fun (fact : Theory.fact) -> fact.theorems) (Theory.facts theory)) in
  List.filteri (fun index _ -> index >= visible) (List.of_seq theorems)

(* Everything a reader of the hidden theories answers for [theory]. *)
let observe theory =
  hidden_names theory,
  List.map (fun (fact, owner) -> Ident.to_string fact, Theory_name.to_string owner) (Theory.hidden_facts theory (id "own")),
  List.map (fun (constant, owner) -> Ident.to_string constant, Theory_name.to_string owner) (Theory.hidden_constants theory "value"),
  hidden_theorems theory

let same_observation (names, facts, constants, theorems) (names', facts', constants', theorems') =
  names = names' && facts = facts' && constants = constants' && List.equal ( == ) theorems theorems'

(* Drop every recomputable cache and collect, compacting, several times. *)
let collect () =
  for _ = 1 to 3 do Domain_cache.clear (); Gc.full_major (); Gc.compact () done

let () =
  run "support reads a hidden theory's facts as the theory states them" (fun () ->
      let base = Numeral_prelude.fresh () in
      let lower, middle, umbrella = tower base in
      let top = import base "Top" [middle] and both = import base "Both" [middle; lower]
      and through = import base "Through" [umbrella] in
      check_eq "a theory reached only through a private import is hidden" ~show:(String.concat ", ")
        ["Lower"] (hidden_names top);
      check "a theory also imported directly is not hidden" (hidden_names both = []);
      check "a theory an import re-exports publicly is not hidden" (hidden_names through = []);
      (* The hidden theory's facts, as Lower itself states them: each fact
         Lower declares, by name, with all its theorems. *)
      let declared = List.filter_map (fun (entity : Documentation.entity) ->
          if entity.kind = Fact then Some (Ident.to_string entity.name) else None) (Theory.newly_held lower)
        |> List.sort String.compare in
      check "the hidden theory declares the facts asked about"
        (List.mem "Lower.own" declared && List.mem "Lower.both" declared);
      let expected = List.concat_map (fun name -> (Theory.fact lower (id name)).theorems) declared in
      let found = hidden_theorems top in
      check_eq "support finds every hidden theorem, in order, after the visible ones" ~show:string_of_int
        (List.length expected) (List.length found);
      check "support's hidden theorems are the very theorems the theory states" (List.equal ( == ) expected found);
      check "a hidden fact is named with its theory"
        (List.exists (fun (fact, owner) -> fact = "Lower.own" && owner = "Lower")
           (let _, facts, _, _ = observe top in facts));
      check "a hidden constant is named with its theory"
        (List.exists (fun (constant, owner) -> constant = "Lower.value" && owner = "Lower")
           (let _, _, constants, _ = observe top in constants)));

  (* Support reads the hidden theories in the order of their names, as the
     algebra laws do, however far the imports reach them; a diagnostic
     names them nearest first. *)
  run "support reads the hidden theories by name, diagnostics nearest first" (fun () ->
      let base = Numeral_prelude.fresh () in
      let theory name imports text =
        checked ~imports base (String.concat "\n" (("theory " ^ name ^ " where") :: List.map (fun (imported : Theory.t) ->
            "import " ^ Theory_name.to_string (Theory.name imported)) imports @ [text])) in
      let far = theory "Aardvark" [] "def far_value : prop where far_value = ⊤\nlemma far: shows far_value by (simp add: far_value.def)" in
      let inner = theory "Inner" [far] "def inner_value : prop where inner_value = ⊤\nlemma inner: shows inner_value by (simp add: inner_value.def)" in
      let outer = theory "Outer" [inner] "def outer : prop where outer = ⊤" in
      let zebra = theory "Zebra" [] "def near_value : prop where near_value = ⊤\nlemma near: shows near_value by (simp add: near_value.def)" in
      let holder = theory "Holder" [zebra] "def holder : prop where holder = ⊤" in
      let top = import base "Top" [outer; holder] in
      check_eq "a diagnostic lists the hidden theories nearest first" ~show:(String.concat ", ")
        ["Inner"; "Zebra"; "Aardvark"] (hidden_names top);
      (* Each theory's facts by name, every theorem of each. *)
      let theorems owner = List.filter_map (fun (entity : Documentation.entity) ->
          if entity.kind = Fact then Some (Ident.to_string entity.name) else None) (Theory.newly_held owner)
        |> List.sort String.compare |> List.concat_map (fun name -> (Theory.fact owner (id name)).theorems) in
      check "support finds the hidden theorems by their theories' names"
        (List.equal ( == ) (List.concat_map theorems [far; inner; zebra]) (hidden_theorems top)));

  (* A search for theorems concluding [d u] reads them by the term they
     apply: the theorems of support's sequence whose conclusion, beneath
     quantifiers and premises, applies [d], the same theorems in the same
     order, the visible facts' first and then each hidden theory's. *)
  run "support finds the theorems concluding a term by an index, in its order" (fun () ->
      let base = Numeral_prelude.fresh () in
      let theory name imports text =
        checked ~imports base (String.concat "\n" (("theory " ^ name ^ " where") :: List.map (fun (imported : Theory.t) ->
            "import " ^ Theory_name.to_string (Theory.name imported)) imports @ [text])) in
      let lower = theory "Lower" [] (String.concat "\n" [
          "def marked : prop \u{2192} prop where marked p = p";
          "def other : prop \u{2192} prop where other p = p";
          "lemma marked_true: shows marked \u{22A4} by (simp add: marked.def)"]) in
      let side name = checked ~imports:[lower] base (String.concat "\n" [
          "theory " ^ name ^ " where"; "open import Lower";
          "lemma " ^ String.lowercase_ascii name ^ "_kept: shows marked p \u{21D2} marked p by (intro; assumption)";
          "lemma " ^ String.lowercase_ascii name ^ "_both: shows marked \u{22A4} \u{2227} other \u{22A4} \
             by (simp add: marked.def other.def)";
          "lemma " ^ String.lowercase_ascii name ^ "_other: shows other (marked \u{22A4}) by (simp add: marked.def other.def)"]) in
      let far = side "Aardvark" and near = side "Zebra" in
      let top = import base "Top" [import base "Left" [far]; import base "Right" [near]; lower] in
      let applied d theorem =
        let _, body = Syntax.strip_forall (Kernel.conclusion theorem) in
        match snd (Syntax.strip_implications body) with
        | Kernel.Application (head, _, _) -> Kernel.alpha_equal head d
        | Kernel.Variable _ | Constant _ | Abstraction _ -> false in
      let _, theorems = Theory.support top and _, concluding = Theory.support_concluding top in
      (* [(∧) (marked ⊤)], an application, as the conjunctions apply it. *)
      let conjunction = match Kernel.conclusion (List.hd (Theory.fact far (id "Aardvark.aardvark_both")).theorems) with
        | Kernel.Application (head, _, _) -> head
        | (Kernel.Variable _ | Constant _ | Abstraction _) as conclusion -> conclusion in
      List.iter (fun (what, d) ->
          let expected = List.filter (applied d) (List.of_seq theorems) and found = List.of_seq (concluding d) in
          check (what ^ ": theorems concluding it are found") (List.length expected >= 2);
          check (what ^ ": the same theorems in the same order") (List.equal ( == ) expected found);
          check (what ^ ": and the same again") (List.equal ( == ) found (List.of_seq (concluding d))))
        ["a constant", Theory.parse_term lower "marked"; "another constant", Theory.parse_term lower "other";
         "an application", conjunction];
      check "no theorem concludes a term nothing applies" (Seq.is_empty (concluding (Theory.parse_term lower "other \u{22A5}"))));

  (* Two hidden theories, at different distances and in the other order
     by name, declare a constant, a fact, a type and a notation word of the
     same names: every diagnostic names both, the nearer first, and the
     warnings a statement draws name them so. *)
  run "diagnostics find the hidden theories by symbol, nearest first" (fun () ->
      let base = Numeral_prelude.fresh () in
      let theory name imports text =
        checked ~imports base (String.concat "\n" (("theory " ^ name ^ " where") :: List.map (fun (imported : Theory.t) ->
            "import " ^ Theory_name.to_string (Theory.name imported)) imports @ [text])) in
      let declarations which = String.concat "\n" [
          "/// A value declared on the " ^ which ^ " side.";
          "def shared_value : prop \u{2192} prop where shared_value p = p";
          "lemma shared_fact: shows shared_value \u{22A4} by (simp add: shared_value.def)";
          "data gadget = " ^ String.capitalize_ascii which ^ "_gadget";
          "notation flop_" ^ which ^ " : \"flop\" at 1001 = shared_value \u{22A4}"] in
      let far = theory "Aardvark" [] (declarations "far") in
      let inner = theory "Inner" [far] "def inner_value : prop where inner_value = \u{22A4}" in
      let outer = theory "Outer" [inner] "def outer : prop where outer = \u{22A4}" in
      let near = theory "Zebra" [] (declarations "near") in
      let holder = theory "Holder" [near] "def holder : prop where holder = \u{22A4}" in
      let top = import base "Top" [outer; holder] in
      let owners found = List.map (fun (name, owner) -> Ident.to_string name ^ " in " ^ Theory_name.to_string owner) found in
      let observe () =
        owners (Theory.hidden_constants top "shared_value"), owners (Theory.hidden_facts top (id "shared_fact")),
        Theory.hidden_note top (id "shared_fact") in
      let constants, facts, note = observe () in
      let show = String.concat "; " in
      check_eq "a hidden constant of two theories, the nearer first" ~show
        ["Zebra.shared_value in Zebra"; "Aardvark.shared_value in Aardvark"] constants;
      check_eq "a hidden fact of two theories, the nearer first" ~show
        ["Zebra.shared_fact in Zebra"; "Aardvark.shared_fact in Aardvark"] facts;
      check_eq "a qualified name reaches only its own theory's fact" ~show ["Aardvark.shared_fact in Aardvark"]
        (owners (Theory.hidden_facts top (id "Aardvark.shared_fact")));
      check_eq "the note on a missing fact names both" ~show:Fun.id
        "; Zebra.shared_fact is declared in Zebra, Aardvark.shared_fact is declared in Aardvark, which is not \
         imported here: import it directly, or a theory that re-exports it publicly" note;
      let entity name : Documentation.entity = {kind = Constant; name = id name} in
      check "a hidden constant's documentation is its declaring theory's"
        (Option.is_some (Theory.hidden_documentation top (entity "Aardvark.shared_value"))
         && Theory.hidden_documentation top (entity "Aardvark.shared_value")
            = Theory.documentation far (entity "Aardvark.shared_value"));
      check "a visible theory's constant is no hidden documentation"
        (Theory.hidden_documentation top (entity "Outer.outer") = None);
      let warnings body =
        List.concat_map (fun (result : Theory_document.result) -> result.warnings)
          (success (check_document ~imports:[outer; holder] base
                      ("theory Root where\nimport Outer\nimport Holder\n" ^ body))).results
        |> List.map (fun (warning : Diagnostic.t) -> warning.message) in
      check_eq "a statement's variable names both constants, the nearer first" ~show
        ["\u{201C}shared_value\u{201D} is bound as a variable here; Zebra declares a constant \u{201C}shared_value\u{201D}, \
          and Aardvark declares a constant \u{201C}shared_value\u{201D}: import one of them to use the constant"]
        (warnings "lemma uses: shows shared_value \u{22A4} = shared_value \u{22A4} by auto");
      check_eq "a type variable names the nearer theory declaring the type" ~show
        ["\u{201C}gadget\u{201D} is bound as a type variable here; Zebra declares a type \u{201C}gadget\u{201D}: \
          import it to use the type"]
        (warnings "lemma typed: fixes x : gadget shows x = x by refl");
      check_eq "a word only the hidden notations read names both" ~show
        ["\u{201C}flop\u{201D} is bound as a variable here; Zebra declares the notation \u{201C}flop_near\u{201D} \
          that reads it, and Aardvark declares the notation \u{201C}flop_far\u{201D} that reads it: import one of \
          them to use the notation"]
        (warnings "lemma word: shows flop = flop by (intro; refl)");
      collect ();
      check "the same answers after collections" ((constants, facts, note) = observe ()));

  (* Visibility compares the contribution a weak pointer holds with those
     the asking theory imports. A contribution visible to the theory is
     reachable from it, so its pointer is never cleared while the theory is
     asked about; a cleared pointer can only be one to a contribution no
     import of the theory holds, which is hidden either way. Here every
     answer is taken while Lower and its exports are alive, and again after
     the only theories that held its exports are gone and collections have
     cleared every recomputable cache. *)
  run "no answer about hidden theories depends on a collection" (fun () ->
      let base = Numeral_prelude.fresh () in
      let top, both, through, before =
        let lower, middle, umbrella = tower base in
        let top = import base "Top" [middle] and both = import base "Both" [middle; lower]
        and through = import base "Through" [umbrella] in
        top, observe both, observe through, observe top in
      collect ();
      let after = observe top in
      check "a theory's hidden theories and their facts are the same after collections" (same_observation before after);
      collect ();
      check "and the same again" (same_observation before (observe top));
      let lower, middle, umbrella = tower base in
      collect ();
      check "a theory importing the contribution sees it after collections"
        (same_observation both (observe (import base "Both" [middle; lower])));
      check "a theory importing it through a public re-export sees it after collections"
        (same_observation through (observe (import base "Through" [umbrella]))));
  finish ()
