(** Complete theory documents reconstruct every lemma before publication. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let base = Library_fixture.load (Foundation.create bootstrap) "Data.Boolean.Basic"

let parse text = parse_theory (Source.make ~uri:"file:///Example.grd" ~version:3 text) |> success

let check_document text = check_document ~uri:"file:///Example.grd" ~version:3 base text

(* A theory opening what string tests need, and a definition testing a
   string against [arms] literals in turn: the shape of a generated
   dispatcher on implementation-defined queries, in which each test spells
   its literal, character by character, afresh. *)
let string_chain arms =
  let foundation = Foundation.create bootstrap in
  let imports = ["Arithmetic.Natural.Addition"; "Data.Boolean.Basic"; "Data.Char.Equality";
                 "Data.List.Equality"; "Data.String.Basic"; "Foundations.DecidableEquality"] in
  let text = String.concat "\n" (["theory Example where"] @ List.map (fun name -> "open import " ^ name) imports
    @ ["def recognise : string → bool where"; "  recognise x ="; "    if x == \"the first query\" then"; "      False"]
    @ List.init arms (fun i -> Printf.sprintf "    else if x == \"implemented query number %d of the chain\" then\n      True" i)
    @ ["    else"; "      False"; ""]) in
  let document = parse text in
  let initial = Theory.import ~name:document.name foundation (Library_fixture.load_all foundation imports) in
  match List.rev document.commands with
  | definition :: opening ->
      let opened = List.fold_left (fun theory command ->
          (success (Theory_document.execute theory command)).Theory_document.theory) initial (List.rev opening) in
      opened, definition
  | [] -> invalid_arg "string_chain: no definition"

let () =
  run "documentation projection drops executable command state" (fun () ->
      let projected, intermediate =
        let checked = success (check_document {|theory Example where
/// The first checked fact.
lemma first: shows ⊤ by truth

/// A choice whose first constructor has a source-classification pragma.
data choice =
    #[allow(missing_documentation)]
    Left
  | Right

/// The second checked fact cites the first.
lemma second: shows ⊤ using first by assumption
|}) in
        let intermediate = Weak.create 1 in
        Weak.set intermediate 0 (Some (List.hd checked.results).theory);
        let projected = Theory_document.presentation_of_checked checked in
        check "the projection keeps the exact parsed document and final theory"
          (projected.document == checked.document && projected.theory == checked.theory);
        check "the projection keeps one presentation result per command"
          (List.length projected.results = List.length checked.results);
        List.iter2 (fun (shown : Theory_document.Presentation.result) (result : Theory_document.result) ->
            check "the projection keeps checked display metadata physically"
              (shown.theorem == result.theorem && shown.occurrences == result.occurrences
               && shown.declared == result.declared && shown.documented == result.documented
               && shown.allowed == result.allowed && shown.locales == result.locales)) projected.results checked.results;
        check "the projection keeps source-classification pragmas"
          (List.exists (fun (shown : Theory_document.Presentation.result) -> shown.allowed <> []) projected.results);
        let editor = Graded_editor.Queries.document checked in
        let classify = Graded_editor.Queries.classify_presentation projected in
        check "the projection reproduces every source token classification"
          (Array.for_all (fun token ->
               Graded_editor.Queries.classify editor checked.document.source token = classify token)
             (Array.map fst (Graded_editor.Source_features.classified ~classify:(fun _ -> None)
                  (Graded_editor.Document_text.make checked.document.source))));
        projected, intermediate in
      Gc.full_major ();
      check "the projected final theory remains available"
        (Theory_name.to_string (Theory.name projected.theory) = "Example");
      check "the projection does not retain an intermediate command theory"
        (Weak.get intermediate 0 = None));

  run "certificate observers preserve source metadata and lazy observations" (fun () ->
      let document = parse {|theory Example where
/// A checked local fact.
lemma helper: shows ⊤ by truth

/// A premise deliberately unused by its source proof.
lemma spare:
  assumes first: P
    shows x = x
by refl

/// A source citation whose link must survive certificate verification.
lemma referenced: shows ⊤ using helper by assumption
|} in
      let initial = Theory.import ~name:document.name base [] in
      let cold = success (Theory_document.check ~options:{Theory_document.default_check_options with observe = false} initial document) in
      let seen = ref [] in
      let on_proved (proved : Theory_document.proved_obligation) =
        check "every source obligation is reported as checked from its source" proved.source_checked;
        ignore (Proof_state.certify (Theory.signature proved.language) proved.goal
            ~operation:"certificate observer" proved.certificate);
        seen := proved :: !seen in
      let observed = success (Theory_document.check ~options:{Theory_document.default_check_options with observe = false; on_proved = Some on_proved} initial document) in
      check "every source obligation is reported in command order"
        (List.rev_map (fun (proved : Theory_document.proved_obligation) -> proved.ordinal) !seen = [0; 0; 0]);
      check "a verifier sees the lexical theory before its declaration"
        (match List.rev !seen with
         | first :: _ -> Option.is_none (Theory.find_fact first.language (Ident.of_string "Example.helper"))
         | [] -> false);
      let metadata (checked : Theory_document.checked) = List.map (fun (result : Theory_document.result) ->
          result.declared,
          List.map (fun (warning : Diagnostic.t) -> warning.code, warning.message, warning.primary.start, warning.primary.stop) result.warnings,
          List.map (fun (entities, documentation) -> entities, Documentation.text (Documentation.source documentation)) result.documented,
          List.map (fun (entity, pragma) -> entity, pragma.Pragma.range.start, pragma.range.stop) result.allowed) checked.results in
      check "source declarations, occurrences, warnings, documentation and pragmas are unchanged"
        (metadata cold = metadata observed && List.equal (fun (left : Theory_document.result) (right : Theory_document.result) ->
             List.equal equal_occurrence left.occurrences right.occurrences) cold.results observed.results);
      check "unused-premise information remains present"
        (List.exists (fun (result : Theory_document.result) -> List.exists (fun (warning : Diagnostic.t) ->
             warning.code = Diagnostic.Statement_unused_premise) result.warnings) observed.results);
      check "proof fact references remain present"
        (List.exists (fun (result : Theory_document.result) -> List.exists (fun occurrence ->
             occurrence.Parser.kind = Fact "Example.helper") result.occurrences) observed.results);
      List.iter (fun (result : Theory_document.result) ->
          check "proof observations remain deferred" (Theory_document.pending result.proof)) observed.results;
      ignore (Theory_document.snapshots (List.hd observed.results).proof);
      check "querying a deferred proof does not reverify its certificate" (List.length !seen = 3));

  run "forked proofs check a theory exactly as an ordered check does" (fun () ->
      (* Independent lemmas, an unused premise, a lemma citing an earlier
         one, a rule registered between, and an expensive first proof that
         gives helpers time to run the later ones. *)
      let lemmas = List.init 12 (fun index -> Printf.sprintf "/// An independent fact.\nlemma fact%d: fixes p q : prop shows p \u{21D2} q \u{21D2} q \u{2227} p by iprover\n" index) in
      let text = String.concat "\n" (["theory Example where\n";
          "/// A slower first proof.\nlemma first: fixes a b c d : prop shows (a \u{2227} b \u{2227} c \u{2227} d) \u{21D2} (d \u{2227} c \u{2227} b \u{2227} a) by iprover\n"]
          @ lemmas
          @ ["/// An unused premise.\nlemma unused: fixes p q : prop assumes extra: p shows q \u{21D2} q by iprover\n";
             "/// A citation of an earlier lemma.\nlemma cited: fixes p q : prop shows p \u{21D2} q \u{21D2} q \u{2227} p by (rule fact3)\n";
             "/// A registered rule.\nlemma registered [simp]: fixes p : prop shows (p \u{2227} \u{22A4}) = p by auto\n";
             "/// A proof after the rule.\nlemma after: fixes p : prop shows p \u{2227} \u{22A4} \u{21D2} p by simp\n"]) in
      let document = parse text in
      let initial = Theory.import ~name:document.name base [] in
      (* A check of the theory as the one task of a load of [jobs], forking
         its proofs onto the load's other places. *)
      let in_load ~jobs document =
        let places = Theory_scheduler.places ~jobs and outcome = ref None in
        Theory_scheduler.run_with_steps ~places ~steps:(fun _ -> Search_control.default.max_steps) ~ready:(fun _ -> None)
          ~priority:(fun _ -> 0) ~independent:false ~control:(Search_control.start Search_control.default)
          ~dependencies:[|[]|] ~successful:(fun _ -> true) ~complete:(fun _ _ -> ())
          ~publish:(fun _ checked -> outcome := Some checked)
          ~prepare:(fun _ local -> Theory_document.check ~options:{Theory_document.default_check_options with
                                                                   observe = false; control = Some local;
                                                                   places = if jobs > 1 then Some places else None}
                                     initial document);
        Option.get !outcome in
      let checked jobs = success (in_load ~jobs document) in
      let ordered = checked 1 in
      let summary (checked : Theory_document.checked) = List.map (fun (result : Theory_document.result) ->
          List.map (fun (warning : Diagnostic.t) -> warning.code, warning.message, warning.primary.start, warning.primary.stop) result.warnings,
          result.declared, result.provenance, result.source_checked,
          Option.map (fun (timing : Theory_document.timing) -> timing.methods) result.timing) checked.results in
      let digest checked = Theory_interface.digest ~imported:(fun _ -> None) checked in
      check "the ordered check has an interface digest" (Option.is_some (digest ordered));
      check "the ordered check warns of the unused premise"
        (List.exists (fun (result : Theory_document.result) -> List.exists (fun (warning : Diagnostic.t) ->
             warning.code = Diagnostic.Statement_unused_premise) result.warnings) ordered.results);
      let forked = ref 0 in
      for _ = 1 to 3 do
        let parallel = checked 4 in
        forked := !forked + parallel.forked;
        check "every command has the ordered check's warnings, declarations, provenance, source checking, methods and engines"
          (summary parallel = summary ordered);
        check "every command proves a theorem recorded alike to the ordered check's"
          (List.for_all2 (fun (left : Theory_document.result) (right : Theory_document.result) ->
               match left.theorem, right.theorem with
               | Some left, Some right -> Kernel.Image.recorded_alike left right
               | None, None -> true
               | _ -> false) ordered.results parallel.results);
        check "every command reads the same occurrences"
          (List.equal (fun (left : Theory_document.result) (right : Theory_document.result) ->
               List.equal equal_occurrence left.occurrences right.occurrences) ordered.results parallel.results);
        check "the interface digest is the ordered check's" (digest parallel = digest ordered)
      done;
      Check.measure "forked proofs adopted in three checks of %d commands: %d" (List.length ordered.results) !forked;
      check "an ordered check forks nothing" (ordered.forked = 0);
      (* A failure the helpers meet first is the ordered check's failure. *)
      let failing = parse (String.concat "\n" (["theory Example where\n"] @ lemmas
          @ ["/// Unprovable.\nlemma false_claim: fixes p q : prop shows p \u{21D2} q by iprover\n"] @ lemmas)) in
      let failure jobs = match in_load ~jobs failing with
        | Ok _ -> failwith "the unprovable lemma was accepted"
        | Error (diagnostic : Diagnostic.t) -> diagnostic.code, diagnostic.message, diagnostic.primary.start, diagnostic.exhausted in
      check "a forked check fails where, and as, the ordered check does" (failure 4 = failure 1));

  run "replayed proof observations are kept only for the proofs asked about most recently" (fun () ->
      let count = Theory_document.retained_replays + 1 in
      let document = parse ("theory Example where\n" ^ String.concat ""
          (List.init count (fun index -> Printf.sprintf "lemma l%d: shows ⊤ by truth\n" index))) in
      let initial = Theory.import ~name:document.name (Foundation.create bootstrap) [] in
      let checked = success (Theory_document.check ~options:{Theory_document.default_check_options with observe = false} initial document) in
      let proofs = List.map (fun (result : Theory_document.result) -> result.proof) checked.results in
      check "every proof's observations are deferred" (List.for_all Theory_document.pending proofs);
      List.iter (fun proof -> check "each replay observes its proof" (Theory_document.snapshots proof <> [])) proofs;
      check "the proof asked about longest ago is replayed again when next asked" (Theory_document.pending (List.hd proofs));
      check "while the others keep their replays" (List.for_all (fun proof -> not (Theory_document.pending proof)) (List.tl proofs));
      ignore (Theory_document.snapshots (List.nth proofs 1));
      ignore (Theory_document.snapshots (List.hd proofs));
      check "a proof asked about again is kept, and the least recently asked dropped instead"
        (not (Theory_document.pending (List.nth proofs 1)) && Theory_document.pending (List.nth proofs 2)));

  run "commands share the kinds of the occurrences they retain" (fun () ->
      let kinds (checked : Theory_document.checked) =
        List.concat_map (fun (result : Theory_document.result) ->
            List.map (fun (occurrence : Parser.occurrence) -> occurrence.kind) result.occurrences) checked.results in
      let source = {|theory Example where
def same : bool → bool where same b = b
lemma first: shows same c = c by (simp add: same.def)
lemma second: shows same c = c by (simp add: same.def)
|} in
      let one = kinds (success (check_document source)) and other = kinds (success (check_document source)) in
      let named = function Parser.Constant _ | Fact _ | Type_constructor _ | Notation _ -> true | _ -> false in
      let shared kind = List.for_all (fun kind' -> kind' <> kind || kind' == kind) (one @ other) in
      check "names are read" (List.exists named one);
      check "equal kinds made of names are one value, within and across documents"
        (List.for_all shared (List.filter named one));
      check "equal plain variables are one value" (List.for_all shared (List.filter (function
          | Parser.Variable {inferred = None; _} -> true | _ -> false) one)));
  run "comma-separated fields retain documentation and permit a trailing comma" (fun () ->
      let checked = success (check_document {|theory Example where
/// A chain of labelled observations.
codata chain α where
  /// The current label.
  label : α,
  /// The continuing chain.
  tail : chain α,

/// Two named coordinates.
structure coordinates α =
  /// The first coordinate.
  first : α,
  /// The second coordinate.
  second : α,
|}) in
      List.iter (fun (name,expected) ->
        let documentation = Theory.documentation checked.theory
            {Documentation.kind=Constant;name=Ident.of_string ("Example." ^ name)} in
        check_eq ("comma-separated member documentation: " ^ name)
            ~show:(Option.value ~default:"(none)") (Some expected)
            (Option.map (fun item -> Documentation.text (Documentation.source item)) documentation))
        ["tail","The continuing chain.";"second","The second coordinate."]);
  run "finite-layer copatterns reconstruct constructor and case equations" (fun () ->
      let checked = success (check_document {|theory Example where
codata lazy_list α = Done | Next α (lazy_list α)
cofun repeat : α → lazy_list α where lazy_list.view (repeat x) = lazy_list.layer.Next x (repeat x)
cofun prepend : α → lazy_list α → lazy_list α where lazy_list.view (prepend x s) = lazy_list.layer.Next x s
cofun clone : lazy_list α → lazy_list α where lazy_list.view (clone s) = lazy_list.view s
cofun map : (α → β) → lazy_list α → lazy_list β where
  lazy_list.view (map f s) = case lazy_list.view s of
    lazy_list.layer.Done ⇒ lazy_list.layer.Done | lazy_list.layer.Next x t ⇒ lazy_list.layer.Next (f x) (map f t)
cofun guarded : Data.Boolean.Basic.bool → α → lazy_list α where
  lazy_list.view (guarded p x) when p = lazy_list.layer.Next x (guarded p x) |
  lazy_list.view (guarded p x) = lazy_list.layer.Done
lemma done_view: shows lazy_list.view (Done : lazy_list α) = lazy_list.layer.Done by simp
lemma repeat_view: shows lazy_list.view (repeat x) = lazy_list.layer.Next x (repeat x) by simp
lemma prepend_view: shows lazy_list.view (prepend x s) = lazy_list.layer.Next x s by simp
lemma clone_view: shows lazy_list.view (clone s) = lazy_list.view s by simp
lemma map_done: shows lazy_list.view (map f Done) = lazy_list.layer.Done by simp
lemma map_prepend:
  shows lazy_list.view (map f (prepend x s)) = lazy_list.layer.Next (f x) (map f s)
by simp
lemma guard_true:
  shows lazy_list.view (guarded Data.Boolean.Basic.True x) = lazy_list.layer.Next x (guarded Data.Boolean.Basic.True x)
by simp
lemma guard_false: shows lazy_list.view (guarded Data.Boolean.Basic.False x) = lazy_list.layer.Done by simp
|}) in
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact checked.theory (Ident.of_string ("Example." ^ name))).theorems in
          check (name ^ ": layer computation laws reconstruct closed constructive proofs")
            (Kernel.hypotheses theorem = [] && Kernel.context theorem = []
             && Kernel.grade theorem = World.intuitionistic))
        ["done_view"; "repeat_view"; "prepend_view"; "clone_view"; "map_done"; "map_prepend";
         "guard_true"; "guard_false"]);
  run "copattern argument patterns dispatch their observation" (fun () ->
      check_ok "the observations are checked" (check_document {|theory Example where
codata stream α where head : α, tail : stream α
cofun countdown : nat → stream nat → stream nat where
  head (countdown n s) = n |
  tail (countdown Zero s) = s |
  tail (countdown (Suc n) s) = countdown n s
lemma countdown_zero: shows tail (countdown Zero s) = s by simp
lemma countdown_step: shows tail (countdown (Suc n) s) = countdown n s by simp
|}));
  run "copattern input aliases and Boolean guards retain sequential coverage" (fun () ->
      check_ok "the guarded observations are checked" (check_document {|theory Example where
codata stream α where head : α, tail : stream α
pattern Small n : nat = (Zero | Suc Zero) as n
cofun marked : nat → stream nat where
  head (marked (Small n)) = n |
  head (marked (Suc (Suc n))) = n |
  tail (marked n) = marked (Suc n)
lemma small: shows head (marked (Suc Zero)) = Suc Zero by simp
lemma large: shows head (marked (Suc (Suc (Suc Zero)))) = Suc Zero by simp
cofun guarded : (nat → Data.Boolean.Basic.bool) → nat → stream nat where
  head (guarded P (Small n)) when P n = n |
  head (guarded P n) = Zero |
  tail (guarded P n) = guarded P (Suc n)
lemma fallback:
  shows head (guarded (λn. Data.Boolean.Basic.False) (Suc Zero)) = Zero
by simp
|}));
  run "omitted proof bounds are constructive" (fun () ->
      let checked = success (check_document
          "theory Example where lemma identity: shows p ⇒ p by auto ") in
      let theorem = List.hd (Theory.fact checked.theory (Ident.of_string "Example.identity")).theorems in
      check "the default admits a constructive proof" (Kernel.grade theorem = World.intuitionistic);
      List.iter (fun (body, message) ->
          rejected ("the default rejects stronger worlds: " ^ body) ~code:"proof.failed" ~message
            (check_document ("theory Example where " ^ body ^ " ")))
        ["lemma classical: shows p ∨ ¬p by blast", "blast: grade C exceeds the goal's grade I"];
      ignore (success (check_document
          "theory Example where lemma (at grade C) classical: shows p ∨ ¬p by blast ")));

  run "a finishing method cannot hide an unsolved branch" (fun () ->
      rejected "a finishing method cannot hide an unsolved branch" ~code:"proof.incomplete" ~message:"proof: unsolved goals" (check_document
          "theory Example where lemma bad: shows ⊤ ∧ ⊥ by (split) auto "));

  run "headings preserve scope, proof boundaries and source locations" (fun () ->
      let document = parse {|theory Example where
section Values and /// documentation
namespace Nested where
subsection Laws
lemma first: shows ⊤ by truth
subsubsection A "quoted" title; lemma end /* // ML {
lemma second: shows ⊤ by exact first
end
section More laws
lemma last: shows ⊤ by truth
|} in
      let headings = List.filter_map (fun command -> match command.Theory_syntax.node with
          | Heading (level, title) -> Some (level, title, Source.slice command.range)
          | _ -> None) document.commands in
      check "all heading levels retain literal titles and source ranges"
        (headings = [Section, "Values and /// documentation", "section Values and /// documentation";
                     Subsection, "Laws", "subsection Laws";
                     Subsubsection, {|A "quoted" title; lemma end /* // ML {|},
                       {|subsubsection A "quoted" title; lemma end /* // ML {|};
                     Section, "More laws", "section More laws"]);
      let initial = Theory.import ~name:document.name base [] in
      let checked = success (Theory_document.check initial document) in
      let _ = List.fold_left2 (fun theory command (result : Theory_document.result) ->
          (match command.Theory_syntax.node with
           | Heading _ -> check "headings preserve the exact theory snapshot" (result.theory == theory)
           | _ -> ());
          result.theory) initial document.commands checked.results in
      List.iter (fun name -> check (name ^ ": headings do not qualify theorem names")
          ((Theory.fact checked.theory (Ident.of_string name)).theorems <> []))
        ["Example.Nested.first"; "Example.Nested.second"; "Example.last"];
      List.iter (fun heading ->
          let source = Source.make ~uri:"Bad.grd" ~version:1
              ("theory Bad where\nsection Checked\n" ^ heading) in
          let prefix = ref None in
          check ("an empty title has a precise diagnostic in " ^ String.escaped heading) (match
              parse_theory ~on_failure:(fun document -> prefix := Some document) source with
              | Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "theory.syntax"
                  && String.starts_with ~prefix:"expected a heading title on the same line, found " diagnostic.message
              | Ok _ -> false);
          check ("an empty heading is excluded from the parsed prefix in " ^ String.escaped heading) (match !prefix with
              | Some {commands = [{node = Heading (Section, "Checked"); _}]; _} -> true | _ -> false))
        ["section"; "subsection  \r\nend"; "subsubsection\nA title on the wrong line\nend"]);

  run "lemma headers retain grade, attributes and exact statement ranges" (fun () ->
      List.iter (fun world ->
          let label = World_name.name world in
          let document = parse ("theory Example where\nlemma (at grade " ^ label
              ^ ") truth [simp]:\n  shows ⊤\nby truth\n") in
          check (label ^ " is accepted in the header") (match document.commands with
              | [{node = Theory_syntax.Lemma lemma; _}] ->
                  Option.map (fun (bound : Theory_syntax.grade_bound) -> bound.world) lemma.bound = Some world
                  && Option.map (fun (bound : Theory_syntax.grade_bound) -> Source.slice bound.site) lemma.bound
                     = Some ("(at grade " ^ label ^ ")")
                  && lemma.attributes = [Attribute.Simp]
                  && Source.slice lemma.statement = "shows ⊤"
              | _ -> false)) World.all;
      let document = parse "theory Example where lemma truth: shows ⊤ by truth " in
      check "omitted grade preserves the default allowance" (match document.commands with
          | [{node = Theory_syntax.Lemma {bound = None; _}; _}] -> true | _ -> false);
      List.iter (fun (header, message) ->
          check ("malformed header " ^ header ^ " has a precise parsing diagnostic") (match parse_theory
              (Source.make ~uri:"Bad.grd" ~version:1 ("theory Bad where " ^ header ^ " ")) with
              | Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "theory.syntax" && diagnostic.message = message
              | Ok _ -> false)) [
        "lemma old: ⊤ by truth", "expected “fixes”, “assumes”, “shows” or “obtains”, found “⊤”";
        "lemma old: shows ⊤ grade I by truth", "place the grade bound after “lemma”: lemma (at grade I) name: shows …";
        "lemma (grade I) bad: shows ⊤ by truth", "expected “at”, found “grade”";
        "lemma (at grade ) bad: shows ⊤ by truth", "expected a grade world";
        "lemma (at grade Unknown) bad: shows ⊤ by truth", "unknown grade world Unknown";
        "lemma (at grade I bad: shows ⊤ by truth", "expected “)” after the grade world, found “:”";
      ]);

  run "theory facts cited by name are recorded where they are written" (fun () ->
      let checked = success (check_document {|theory Example where
lemma one: shows ⊤ by truth
lemma two: shows ⊤ ∧ ⊤
proof -
  have ⊤
    using one
    by auto
  have ⊤
    by (rule one)
  have one: ⊤
    by truth
  show ⊤ ∧ ⊤
    using one ‹⊤›
    by auto
qed
lemmas again = one
|}) in
      let cited = List.concat_map (fun (result : Theory_document.result) ->
          List.filter_map (fun (occurrence : Parser.occurrence) -> match occurrence.kind with
              | Fact name -> Some ((Source.position occurrence.range.source occurrence.range.start).line,
                                   Source.slice occurrence.range, name)
              | _ -> None) result.occurrences) checked.results in
      check_eq "global citations, once each; a local fact and a literal are not recorded"
        ~show:(fun cited -> String.concat "; " (List.map (fun (line, text, name) ->
            Printf.sprintf "%d %s %s" line text name) cited))
        [5, "one", "Example.one"; 8, "one", "Example.one"; 15, "one", "Example.one"] cited);

  run "a namespace block may be that of a declared type" (fun () ->
      let checked = success (check_document {|theory Example where

/// Binary shapes.
data shape = Leaf | Fork shape shape

namespace shape where

/// The shape with one fork.
def pair : shape where
  pair = Fork Leaf Leaf

end

/// The fork is named in its type's namespace.
lemma pair_fork:
  shows shape.pair = Fork Leaf Leaf
by (simp add: shape.pair.def)
|}) in
      check "declared in the type's namespace"
        (Option.is_some (Theory.find_fact checked.theory (Ident.of_string "Example.shape.pair.def")));
      rejected "a lowercase namespace names a type" ~code:"declaration.failed"
        ~message:"namespace forest: a lowercase namespace is a type's, and no type Example.forest is declared"
        (check_document "theory Example where\nnamespace forest where\nend\n"));
  run "theory syntax errors name their cause and location" (fun () ->
      let rejected text = match parse_theory (Source.make ~uri:"file:///Bad.grd" ~version:1 text) with
        | Error diagnostic -> diagnostic
        | Ok _ -> failwith ("accepted: " ^ text) in
      let at text diagnostic = Source.slice diagnostic.Diagnostic.primary = text in
      let pinned name text message location =
        let diagnostic = rejected text in
        check_eq name ~show:Fun.id message diagnostic.message;
        check (name ^ ": location " ^ Source.slice diagnostic.primary) (location diagnostic) in
      pinned "a pending lexical error is not hidden by the command it truncates"
        "theory Bad where ML Broken \"unterminated " "unterminated string literal"
        (fun diagnostic -> (Diagnostic.code_name diagnostic.code) = "lex.unterminated");
      pinned "an earlier syntax error still precedes a later lexical one"
        "theory Bad where lemma : shows ⊤ by truth \"unterminated " "expected an identifier, found “:”" (at ":");
      pinned "an unclosed namespace is named at its declaration"
        "theory Bad where namespace Inner where lemma x: shows ⊤ by truth "
        "namespace Inner is not closed; expected end before the end of the theory" (at "Inner");
      pinned "an unclosed context is named as well"
        "theory Bad where locale Base = fixes p : prop context Base where "
        "context Base is not closed; expected end before the end of the theory" (at "Base");
      let nested = "theory Bad where\nlemma outer: shows ⊤\nproof -\n  have inner : ⊤\n  proof -\n    show ⊤ by truth\n  show ⊤ by exact inner\nqed\n\ndeclare outer [simp]\nlemma later: shows ⊤ by truth\n" in
      let diagnostic = rejected nested in
      check_eq "a missing nested qed blames the open proof" ~show:Fun.id
        "this proof is not closed by qed before the next command" diagnostic.message;
      check_eq "the proof whose qed is missing by the layout" ~show:string_of_int
        (String.length "theory Bad where\nlemma outer: shows ⊤\nproof -\n  have inner : ⊤\n  ")
        diagnostic.primary.start;
      check "the later top-level declaration is not absorbed"
        (List.exists (fun (related : Diagnostic.related) -> Source.slice related.range = "declare") diagnostic.related);
      let final = "theory Bad where\nlemma outer: shows ⊤\nproof -\n  have inner : ⊤ proof - show ⊤ by truth qed\n  show ⊤ by exact inner\n\ninclude Anything\n" in
      check_eq "a missing final qed blames the outer proof" ~show:string_of_int
        (String.length "theory Bad where\nlemma outer: shows ⊤\n") (rejected final).primary.start;
      check "a closed proof keeps its local declarations"
        (match parse "theory Good where lemma x: shows ⊤ proof - declare truth [simp] show ⊤ by truth qed " with
         | {commands = [{node = Theory_syntax.Lemma _; _}]; _} -> true | _ -> false);
      pinned "an interpretation needs its proof before the next command"
        "theory Bad where locale Base = fixes p : prop interpretation Here: Base (⊤) lemma x: shows ⊤ by truth "
        "an interpretation requires by or proof" (at "interpretation Here: Base (⊤)");
      pinned "so does a sublocale"
        "theory Bad where locale Base = fixes p : prop sublocale Here: Base (⊤) lemma x: shows ⊤ by truth "
        "a sublocale requires by or proof" (at "sublocale Here: Base (⊤)");
      pinned "a lowercase locale name states the rule it breaks"
        "theory Bad where locale lower = fixes p : prop "
        "locale lower names a namespace, so lower must start with an uppercase letter" (at "lower");
      pinned "so does a lowercase namespace component enclosing another"
        "theory Bad where namespace outer.Inner where end "
        "namespace outer names a namespace, so outer must start with an uppercase letter" (at "outer.Inner");
      pinned "using is reserved, and a statement cut short by it says so"
        "theory Bad where lemma x: fixes using : prop shows using ⇒ using by iprover "
        "expected “shows” or “obtains” before “using”, a reserved word that ends the statement" (at "using");
      check "using is a reserved word" (List.mem "using" Keywords.reserved);
      pinned "a command word labelling an assumption is blamed, not the lemma"
        "theory Bad where lemma x:\n  assumes inductive: ⊤\n    shows ⊤\n  by truth\n"
        "“inductive” is a reserved word and cannot be used as a name or label" (at "inductive");
      pinned "so is one labelling a later assumption"
        "theory Bad where lemma x:\n  assumes first: ⊤\n      and lemma: ⊤\n    shows ⊤\n  by truth\n"
        "“lemma” is a reserved word and cannot be used as a name or label" (at "lemma");
      pinned "so is one naming a fixed variable"
        "theory Bad where lemma x:\n  fixes def : prop\n  shows def\n  by truth\n"
        "“def” is a reserved word and cannot be used as a name or label" (at "def");
      pinned "so is one labelling a step inside a proof"
        "theory Bad where lemma x: shows ⊤\nproof -\n  have class: ⊤ by truth\n  show ⊤ by exact class\nqed\n"
        "“class” is a reserved word and cannot be used as a name or label" (at "class");
      check "constant, quotient and structure still label assumptions"
        (match parse "theory Good where lemma x:\n  assumes constant: ⊤\n      and quotient: ⊤\n      and structure: ⊤\n    shows ⊤\n  by truth\n" with
         | {commands = [{node = Theory_syntax.Lemma _; _}]; _} -> true | _ -> false);
      refused_reporting "a reserved word cannot name a fixed variable" "“if” is a reserved word and cannot name a fixed variable"
        (fun () -> Parser.parse_lemma (Theory.syntax base) "fixes if : prop shows if");
      (* A reserved word names no lemma, label or case, wherever the name
         stands. The command words the splitter ends a command at are diagnosed there;
         every other reserved word is diagnosed where the grammar reads the
         name. The three contextual command words are free to be names. *)
      let reserved = List.filter Keywords.reserved_label Keywords.reserved in
      let grammar = List.filter (fun word -> not (List.mem word Keywords.commands)
                                             && not (List.mem word ["by"; "proof"; "using"; "grade"])) reserved in
      check "the words checked at the grammar's positions are the proof steps and clause words"
        (List.for_all (fun word -> List.mem word grammar) ["also"; "and"; "assumes"; "at"; "case"; "fixes"; "if"; "next"; "then"; "where"]);
      List.iter (fun word ->
          refused_reporting (word ^ " cannot label an assumption")
            (Printf.sprintf "“%s” is a reserved word and cannot label an assumption" word)
            (fun () -> Parser.parse_lemma (Theory.syntax base) (Printf.sprintf "assumes %s: ⊤ shows ⊤" word));
          refused_reporting (word ^ " cannot label a later assumption")
            (Printf.sprintf "“%s” is a reserved word and cannot label an assumption" word)
            (fun () -> Parser.parse_lemma (Theory.syntax base) (Printf.sprintf "assumes first: ⊤ and %s: ⊤ shows ⊤" word));
          refused_reporting (word ^ " cannot name an obtains case")
            (Printf.sprintf "“%s” is a reserved word and cannot name an obtains case" word)
            (fun () -> Parser.parse_lemma (Theory.syntax base) (Printf.sprintf "obtains (%s) x where ⊤" word)))
        grammar;
      List.iter (fun word ->
          pinned (word ^ " cannot name a lemma")
            (Printf.sprintf "theory Bad where\nlemma %s: shows ⊤ by truth\n" word)
            (Printf.sprintf "“%s” is a reserved word and cannot name a lemma" word) (at word);
          pinned (word ^ " cannot name a collection of facts")
            (Printf.sprintf "theory Bad where\nlemma x: shows ⊤ by truth\nlemmas %s = x\n" word)
            (Printf.sprintf "“%s” is a reserved word and cannot name a collection of facts" word) (at word))
        ["next"; "also"; "lemma"; "def"; "at"];
      List.iter (fun word ->
          check (word ^ " is a command word only in its declaration form") (List.mem word Keywords.contextual);
          check (word ^ " names a lemma, labels an assumption, a step and a case")
            (match check_document (Printf.sprintf "theory Good where\nlemma %s:\n  assumes %s: ⊤\n    shows ⊤\nusing %s by truth\n\nlemma step: shows ⊤\nproof -\n  have %s: ⊤ by truth\n  show ⊤ by exact %s\nqed\n\nlemma use: shows ⊤ by (rule %s)\n" word word word word word word) with
             | Ok _ -> true
             | Error diagnostic -> prerr_endline (Diagnostic.to_string diagnostic); false))
        Keywords.contextual);

  run "concurrent readers share a parse without retaining abandoned sources" (fun () ->
      let weak = Weak.create 1 in
      let read () =
        let source = Source.make ~uri:"file:///Shared.grd" ~version:1 "theory Shared where\n" in
        Weak.set weak 0 (Some source);
        let first = success (Result.map_error Theory_syntax.summary (Theory_syntax.parse source)) in
        let readers = List.init 14 (fun _ -> Domain.spawn (fun () -> success (Result.map_error Theory_syntax.summary (Theory_syntax.parse source)))) in
        List.iter (fun reader -> check "the exact immutable parse is shared" (Domain.join reader == first)) readers in
      read ();
      Gc.full_major (); Gc.full_major ();
      check "the weak parse cache releases its source" (not (Weak.check weak 0));
      (* A theory keeps its source, in the provenance of what it declares,
         long after every reader has released the parse. *)
      let source = Source.make ~uri:"file:///Kept.grd" ~version:1 "theory Kept where\n" in
      let parsed = Weak.create 1 in
      let read () =
        Weak.set parsed 0 (Some (success (Result.map_error Theory_syntax.summary (Theory_syntax.parse source)))) in
      read ();
      Gc.full_major (); Gc.full_major ();
      check "a parse no reader holds is released although its source lives" (not (Weak.check parsed 0));
      check "and the source reads again"
        ((success (Result.map_error Theory_syntax.summary (Theory_syntax.parse source))).source == source));

  run "long spaced theory names preserve their components with bounded allocation" (fun () ->
      let components = List.init 4000 (fun index -> "N" ^ string_of_int index) in
      let source = Source.make ~uri:"file:///Long.grd" ~version:1
          ("theory " ^ String.concat " . " components ^ " where\n") in
      let before = Gc.allocated_bytes () in
      let parsed = Theory_syntax.parse source in
      let allocated = Gc.allocated_bytes () -. before in
      check "a long qualified name parses without quadratic allocation" (allocated < 80000000.);
      let polls = ref 0 in
      let interrupted = try
          ignore (Theory_syntax.parse ~cancelled:(fun () -> incr polls; !polls = 2)
            (Source.make ~uri:(Source.uri source) ~version:1 (Source.text source))); false
        with Control_exception.Cancelled -> true in
      check "name assembly observes cancellation after lexing" (interrupted && !polls = 2);
      (match parsed with
       | Ok document -> check "every component is retained in order" (Theory_name.components document.name = components)
       | Error _ -> check "the qualified name is accepted" false);
      let mixed = Source.make ~uri:"file:///Mixed.grd" ~version:1 "theory Outer.Inner . Leaf.Deep where\n" in
      check "joined and spaced components remain in order"
        (match Theory_syntax.parse mixed with
         | Ok document -> Theory_name.components document.name = ["Outer"; "Inner"; "Leaf"; "Deep"]
         | Error _ -> false));

  run "a theory's header read alone is the header a whole reading gives" (fun () ->
      (* Every theory of a library directory, and sources whose header ends
         past the first prefixes read, or at their end, or never. *)
      let rec files directory =
        Sys.readdir directory |> Array.to_list |> List.sort compare |> List.concat_map (fun name ->
            let path = Filename.concat directory name in
            if Sys.is_directory path then files path else if Filename.check_suffix name ".grd" then [path] else []) in
      let library = List.map (fun path -> path, In_channel.with_open_bin path In_channel.input_all)
          (files "../src/mathematics/Algebra/Group") in
      let long_documentation = String.concat "" (List.init 600 (fun index -> Printf.sprintf "/// Line %d of the theory's documentation.\n" index)) in
      let constructed = [
        "Long.grd", long_documentation ^ "theory Long where\nimport Data.Boolean.Basic\nopen import Data.Boolean.Decision as B\n/// A definition.\ndef x : prop where x = ⊤\n";
        "Only.grd", "/// Imports alone.\ntheory Only where\nimport Data.Boolean.Basic public\n";
        "Bare.grd", "theory Bare where\n";
        "Linked.grd", "/// See [`theory@Data.Boolean.Basic`].\ntheory Linked where\nimport Data.Boolean.Basic\n";
        "Broken.grd", "theory Broken where\nimport Data.Boolean.Basic\nimport Data.Boolean.Basic\n" ] in
      let header_of (document : Theory_syntax.t) =
        document.name, List.map (fun (import : Theory_syntax.import) -> import.path, import.site.start, import.site.stop, import.public) document.imports,
        Option.map (fun block -> let span = Documentation.span block in span.Source.start, span.stop) document.documentation, document.theory_links,
        List.map (fun (pragma : Pragma.t) -> pragma.range.start, pragma.range.stop) document.pragmas in
      let agreeing = ref 0 in
      List.iter (fun (path, text) ->
          let source = Source.make ~uri:("file:///" ^ path) ~version:1 text in
          match Theory_syntax.parse source, Theory_syntax.parse_header source with
          | Ok whole, Some header ->
              let prefix = List.filteri (fun index _ -> index < List.length header.commands) whole.commands in
              check (path ^ ": the header agrees with the whole reading")
                (header_of header = header_of whole && header.source == source
                 && List.map (fun (command : Theory_syntax.command) -> command.range.start, command.range.stop) header.commands
                    = List.map (fun (command : Theory_syntax.command) -> command.range.start, command.range.stop) prefix
                 && List.for_all (fun (command : Theory_syntax.command) -> match command.node with
                     | Theory_syntax.Import _ -> true | _ -> false) header.commands
                 && (match List.nth_opt whole.commands (List.length header.commands) with
                     | Some {node = Theory_syntax.Import _; _} -> false
                     | Some _ | None -> true));
              incr agreeing
          | Ok _, None -> check (path ^ ": a header that reads is read alone") false
          | Error _, header -> check (path ^ ": a header that fails is not read alone") (Option.is_none header)) (library @ constructed);
      check "every header that reads is read alone, the library's among them"
        (!agreeing = List.length library + 4 && List.length library > 100));

  run "imports belong in the header" (fun () ->
      let read text = Theory_syntax.parse (Source.make ~uri:"file:///Late.grd" ~version:1 text) in
      let refused name text =
        match read text with
        | Error (diagnostic, []) ->
            check_eq name ~show:Fun.id
              "import of Other after the theory's first command; imports belong in its header, before any other command"
              diagnostic.message;
            check (name ^ ": at the imported name") (Source.slice diagnostic.primary = "Other")
        | Error _ -> check (name ^ ": one error") false
        | Ok _ -> check (name ^ ": accepted") false in
      refused "an import after a declaration is out of place" "theory Late where data flag = Off | On\nimport Other\n";
      refused "so is one after a heading" "theory Late where\nsection Start\nopen import Other\n";
      check "imports before the first command are the header"
        (Result.is_ok (read "theory Late where import Other open import Another as A\ndata flag = Off | On\n"));
      check "a namespace of the theory's own may be opened later"
        (Result.is_ok (read "theory Late where namespace Inner where end open import Late.Inner\n")));

  run "large import headers keep order and detect duplicate imports" (fun () ->
      let count = 8000 in
      let header = "theory Many where\n" ^ String.concat "" (List.init count (fun index ->
          "import Theory" ^ string_of_int index ^ "\n")) in
      let read text = Theory_syntax.parse (Source.make ~uri:"file:///Many.grd" ~version:1 text) in
      (match read header with
       | Ok document ->
           check "all imports stay in source order"
             (List.mapi (fun index (import : Theory_syntax.import) ->
                  Theory_name.to_string import.path = "Theory" ^ string_of_int index) document.imports
              |> List.for_all Fun.id && List.length document.imports = count)
       | Error _ -> check "the valid import header is accepted" false);
      (match read (header ^ "import Theory17\n") with
       | Error (diagnostic, []) ->
           check "a repeated import is located at its second occurrence"
             (diagnostic.Diagnostic.message = "duplicate import Theory17" && Source.slice diagnostic.primary = "Theory17")
       | _ -> check "the repeated import is rejected once" false));

  run "every independent syntax error is reported where it is" (fun () ->
      let text = "theory Bad where\nlemma : shows ⊤ by truth\ndata flag = Off | On\nlocale lower = fixes p : prop\nlemma fine: shows ⊤ by truth\nlemma x: fixes using : prop shows using ⇒ using by iprover\n" in
      let prefix = ref None in
      match Theory_syntax.parse ~on_failure:(fun document -> prefix := Some document)
              (Source.make ~uri:"file:///Bad.grd" ~version:1 text) with
      | Ok _ -> check "accepted" false
      | Error (first, further) ->
          check_eq "the three errors, in source order" ~show:(String.concat " | ")
            ["expected an identifier, found “:”";
             "locale lower names a namespace, so lower must start with an uppercase letter";
             "expected “shows” or “obtains” before “using”, a reserved word that ends the statement"]
            (List.map (fun (diagnostic : Diagnostic.t) -> diagnostic.message) (first :: further));
          check_eq "each at its place" ~show:(String.concat " | ") [":"; "lower"; "using"]
            (List.map (fun (diagnostic : Diagnostic.t) -> Source.slice diagnostic.primary) (first :: further));
          check "the commands between them still read, but the prefix stops at the first"
            (match !prefix with Some {commands = []; _} -> true | _ -> false);
          check "one diagnostic names the others as related places"
            (List.map (fun (related : Diagnostic.related) -> Source.slice related.range)
               (Theory_syntax.summary (first, further)).related = ["lower"; "using"]));

  run "many independent theory syntax errors retain source order" (fun () ->
      let count = 5000 in
      let text = "theory Bad where\n" ^ String.concat "" (List.init count (fun _ -> "lemma : shows ⊤ by truth\n")) in
      let source = Source.make ~uri:"file:///Many.grd" ~version:1 text in
      let before = Gc.allocated_bytes () in
      let parsed = Theory_syntax.parse source in
      let allocated = Gc.allocated_bytes () -. before in
      check "diagnostic deduplication uses bounded allocation" (allocated < 80_000_000.);
      match parsed with
      | Ok _ -> check "the invalid declarations are rejected" false
      | Error (first, further) ->
          let errors = first :: further in
          let rec ordered previous = function
            | [] -> true
            | (diagnostic : Diagnostic.t) :: rest ->
                diagnostic.primary.start > previous && Source.slice diagnostic.primary = ":"
                && ordered diagnostic.primary.start rest in
          check "all errors are retained in source order" (List.length errors = count && ordered (-1) errors));

  run "documentation lines and data declarations retain source identity" (fun () ->
      let document = parse "/// An⠂optional value.\r\n/// A second line.\r\ntheory Example where\r\n/// A flag.\r\ndata flag = Off | On\r\n" in
      check "the theory's documentation joins its lines"
        (Option.map Documentation.text document.documentation = Some "An⠂optional value.\nA second line.");
      check "documentation belongs to the command after it" (match document.commands with
          | [{node = Theory_syntax.Declaration (Data, range); documentation = Some block; _} as command] ->
              range.source == document.source && Source.slice range = "data flag = Off | On"
              && Documentation.text block = "A flag."
              && Source.slice (Theory_syntax.extent command) = "/// A flag.\r\ndata flag = Off | On"
          | _ -> false);
      let refusal text = match parse_theory (Source.make ~uri:"file:///Example.grd" ~version:1 text) with
        | Error diagnostic -> Some (diagnostic.message, Source.slice diagnostic.primary)
        | Ok _ -> None in
      check "documentation before the theory's end documents nothing"
        (refusal "theory Example where\ndata flag = Off | On\n/// Trailing.\n"
         = Some ("This documentation comment documents nothing; it precedes the end of the theory.", "/// Trailing."));
      check "documentation within a bundle's body documents nothing"
        (Option.map snd (refusal "theory Example where\nbundle B where\n/// Inner.\ndeclare x [simp]\nend\n")
         = Some "/// Inner.");
      check "documentation within a proof documents nothing"
        (Option.map fst (refusal "theory Example where\nlemma l: shows ⊤\nproof\n  /// Inner.\n  show ⊤ by truth\nqed\n")
         = Some "This documentation comment documents nothing; write // for commentary.");
      let extents text = match parse_theory (Source.make ~uri:"file:///Example.grd" ~version:1 text) with
        | Ok document -> Some (List.map (fun command -> Source.slice command.Theory_syntax.range) document.commands)
        | Error _ -> None in
      check "documentation before a bracket inside a command opens it once"
        (extents "theory Example where\nclass c α where\n  /// Doc.\n  (op) : α\n  /// Doc.\n  (other) : α\ndata flag = Off | On\n"
         = Some ["class c α where\n  /// Doc.\n  (op) : α\n  /// Doc.\n  (other) : α"; "data flag = Off | On"]);
      check "documentation before a proof inside a command opens it once"
        (Option.map fst (refusal "theory Example where\nlemma l: shows ⊤\n  /// Doc.\n  proof\n  show ⊤ by\nqed\ndeclare l [simp]\n")
         = Some "expected proof content");
      check_ok "data creates constructors" (check_document
          "theory Example where data flag = Off | On lemma (at grade I) off: shows Off = Off by refl ");
      rejected "type no longer silently declares constructors" ~code:"parse.expected" ~message:"expected “{”, found “Off”" (check_document
          "theory Example where type flag = Off | On "));

  run "command results retain theorem objects" (fun () ->
      let document = parse {|
theory Example where import Foundation

lemma (at grade I) identity: shows p ⇒ p by (intro; assumption)
|} in
      let initial = Theory.import ~name:document.name base [] in
      let checked = success (Theory_document.check initial document) in
      let theory = checked.theory and results = checked.results in
      let theorem = List.hd (Theory.fact theory (Ident.of_string "Example.identity")).theorems in
      check "command results retain theorem objects" (List.exists (fun result ->
          Option.equal (fun left right -> Syntax.compare_thm left right = 0) result.Theory_document.theorem (Some theorem)) results));

  run "failed lemmas do not enter the theory" (fun () ->
      (* The theory checked before the failure, which is what a failure
         leaves published. *)
      let prefix text =
        let document = parse text in
        let at_failure = ref None in
        match Theory_document.check ~options:{Theory_document.default_check_options with
                                              on_failure = Some (fun prefix -> at_failure := Some prefix.theory)}
                (Theory.import ~name:document.name base []) document with
        | Ok _ -> None
        | Error _ -> !at_failure in
      let declared theory name = Option.is_some (Theory.find_fact theory (Ident.of_string name)) in
      List.iter (fun (label, failing) ->
          match prefix ("theory Example where lemma before: shows ⊤ by truth " ^ failing ^ " lemma after: shows ⊤ by truth ") with
          | None -> check (label ^ " fails with the theory before it") false
          | Some theory ->
              check (label ^ ": the lemmas before it remain") (declared theory "Example.before");
              check (label ^ ": it is not published") (not (declared theory "Example.failed"));
              check (label ^ ": nor anything after it") (not (declared theory "Example.after")))
        ["an unsolved goal", "lemma failed: shows ⊥ by try assumption";
         "a proof beyond the lemma's grade", "lemma (at grade I) failed: shows p ∨ ¬p by blast"]);

  run "removed quoting and comment syntax are rejected" (fun () ->
      rejected "cartouches are not mathematical syntax" ~code:"parse.expected" ~message:"expected a numeral, an identifier, “!”, “(”, “-”, “...”, “0” or one of 16 other symbols, found “‹”" (check_document
          "theory Bad where lemma identity: shows ‹p ⇒ p› by iprover ");
      rejected "SML comments are not theory comments" ~code:"theory.syntax" ~message:"expected “theory”, found “(”" (parse_theory
          (Source.make ~uri:"file:///Bad.grd" ~version:1 "(* comment *) theory Bad where ")));

  run "OCaml blocks preserve original source fragments" (fun () ->
      let document = parse "theory Code where ML Local : { val x : int } = { let x = 1 } " in
      check "named module interface" (match document.commands with
          | [{node = Theory_syntax.ML block; _}] ->
              Ident.to_string block.name = "Local" && Source.slice block.interface = " val x : int "
          | _ -> false));

  run "unchanged command prefixes retain proofs and relocate origins" (fun () ->
      let text tail = "theory Example where\ndata flag = Off | On\n"
          ^ "lemma (at grade I) first: shows Off = Off by refl\n" ^ tail ^ "\n" in
      let old = parse (text "lemma last: shows ⊤ by truth") in
      let initial = Theory.import ~name:old.name base [] in
      let progress = ref [] in
      let previous = success (Theory_document.check ~options:{Theory_document.default_check_options with on_progress = Some (fun event -> progress := event.Theory_document.checked :: !progress)} initial old) in
      check "progress counts each new command" (List.rev !progress = [0; 1; 2; 3]);
      let original = Theory.fact previous.theory (Ident.of_string "Example.first") in
      let source = Source.make ~uri:"file:///Example.grd" ~version:4
          ("/// Updated overview.\n\n" ^ text "lemma last: shows Off = Off by refl") in
      let document = parse_theory source |> success in
      progress := [];
      let current = success (Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous; on_progress = Some (fun event -> progress := event.Theory_document.checked :: !progress)} initial document) in
      check "progress starts at the reused prefix and counts its suffix" (List.rev !progress = [2; 3]);
      let reused = Theory.fact current.theory original.name in
      check "only the unchanged prefix is reused" (current.reused = 2);
      check "actual theorem object retained" (List.hd reused.theorems == List.hd original.theorems);
      check "origin is the new snapshot at the moved command" (match reused.origins with
          | [range] -> range.source == source && Source.slice range = "lemma (at grade I) first: shows Off = Off by refl"
          | _ -> false);
      check "old snapshot provenance stays immutable" ((List.hd original.origins).source == old.source);
      let changed = parse "theory Example where data flag = Off | On | Unknown lemma first: shows Off = Off by refl " in
      let rebuilt = success (Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous} initial changed) in
      check "edited declaration invalidates the suffix" (rebuilt.reused = 0);
      check "old nominal declaration cannot enter the new branch"
        (not (Kernel.Signature.admits (Theory.signature rebuilt.theory) (List.hd original.theorems)));
      let other_initial = Theory.import ~name:old.name base [] in
      let rebuilt = success (Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous} other_initial document) in
      check "different initial contexts never reuse commands" (rebuilt.reused = 0));

  run "a lemma edited only in its proof keeps the results of the commands after it" (fun () ->
      let source version first second = Source.make ~uri:"file:///Example.grd" ~version
          ("theory Example where\ndata flag = Off | On\n" ^ first ^ "\ndata other = Left | Right\n" ^ second ^ "\n") in
      let document version first second = parse_theory (source version first second) |> success in
      let second = "lemma second: shows Off = Off using first by assumption" in
      let old = document 1 "lemma first: shows Off = Off by refl" second in
      let initial = Theory.import ~name:old.name base [] in
      let options = {Theory_document.default_check_options with observe = false} in
      let previous = success (Theory_document.check ~options initial old) in
      let fact (checked : Theory_document.checked) name = Theory.fact checked.theory (Ident.of_string ("Example." ^ name)) in
      let original = List.hd (fact previous "second").theorems in
      let origin (checked : Theory_document.checked) name = match (fact checked name).origins with
        | [range] when range.source == checked.document.source -> Source.slice range
        | _ -> "" in
      let edited = document 2 "lemma first: shows Off = Off\n  by  refl" second in
      let current = success (Theory_document.check ~options:{options with previous = Some previous} initial edited) in
      check_eq "the command before the edit is reused" ~show:string_of_int 1 current.reused;
      check_eq "the commands after the edit are reused" ~show:string_of_int 2 current.reused_suffix;
      check "a later theorem object is retained" (List.hd (fact current "second").theorems == original);
      check "the edited lemma ran and the commands around it were kept"
        (List.map (fun (result : Theory_document.result) -> result.provenance) current.results
         = Theory_document.[Kept; Ran; Kept; Kept]);
      check_eq "the edited lemma's fact has its current origin" ~show:Fun.id "lemma first: shows Off = Off\n  by  refl"
        (origin current "first");
      check_eq "a later fact moves with its command" ~show:Fun.id second (origin current "second");
      let observations = Theory_document.snapshots (List.nth current.results 3).proof in
      check "a kept proof replays at the current source" (observations <> [] && List.for_all (fun (snapshot : Proof_check.snapshot) ->
          snapshot.range.source == current.document.source) observations);
      (* A restated lemma changes what the lemma citing it reads, so that
         lemma is checked again, and fails. *)
      let failed = ref "" in
      let restated = document 3 "lemma first: shows On = On by refl" second in
      check "a restated lemma rechecks the commands after it"
        (Result.is_error (Theory_document.check ~options:{options with previous = Some current;
                                                                   on_failure = Some (fun prefix -> failed := Source.slice prefix.failed_command)}
                            initial restated));
      check_eq "the citing lemma fails" ~show:Fun.id second !failed);

  run "the lemmas after restated lemmas keep the proofs that read none of their names" (fun () ->
      let lines ?(other = "data other = Left | Right") first inserted = String.concat "\n"
          (["theory Example where"; "data flag = Off | On"; first] @ inserted
           @ ["lemma second: shows On = On by refl"; other; "lemma third: shows Left = Left by refl";
              "lemma fourth: shows Off = Off using first by assumption"; ""]) in
      let document ?other version first inserted =
        parse_theory (Source.make ~uri:"file:///Example.grd" ~version (lines ?other first inserted)) |> success in
      let old = document 1 "lemma first: shows Off = Off by refl" [] in
      let initial = Theory.import ~name:old.name base [] in
      let previous = success (Theory_document.check initial old) in
      let result (checked : Theory_document.checked) name =
        let index = Option.get (List.find_index (fun (command : Theory_syntax.command) ->
            String.starts_with ~prefix:("lemma " ^ name ^ ":") (Source.slice command.range)) checked.document.commands) in
        List.nth checked.results index in
      let seconds checked name = Option.map (fun (timing : Theory_document.timing) -> timing.seconds) (result checked name).timing in
      let theorem checked name = Option.get (result checked name).theorem in
      let current = success (Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous}
                               initial (document 2 "lemma first: shows (Off = Off) by refl" [])) in
      check_eq "only the lemma reading neither the restated name nor a new declaration keeps its proof" ~show:string_of_int 1
        current.reused_suffix;
      check "the kept proof keeps the timing of the check that ran it" (seconds current "second" = seconds previous "second");
      check "the kept proof counts as checked from source" (result current "second").source_checked;
      check "the kept proof's theorem is marked kept" ((result current "second").provenance = Theory_document.Theorem_kept);
      check "the lemmas checked again are marked as run"
        ((result current "third").provenance = Theory_document.Ran && (result current "fourth").provenance = Theory_document.Ran);
      check "the kept proof replays when observed" (Theory_document.snapshots (result current "second").proof <> []);
      check "a theorem about a declaration made afresh is refused by the current signature"
        (not (Kernel.Signature.admits (Theory.signature current.theory) (theorem previous "third")));
      let inserted = success (Theory_document.check ~options:{Theory_document.default_check_options with previous = Some current}
                                initial (document 3 "lemma first: shows (Off = Off) by refl" ["lemma inserted: shows On = On by refl"])) in
      check_eq "an inserted lemma leaves the lemma citing another its proof" ~show:string_of_int 2 inserted.reused_suffix;
      check "the citing lemma keeps its timing" (seconds inserted "fourth" = seconds current "fourth");
      (* A restated lemma that a later lemma cites makes that one fail, as a
         fresh check would, after the lemma that does not cite it. *)
      let failed = ref None in
      check "a restated cited lemma rechecks its citation"
        (Result.is_error (Theory_document.check ~options:{Theory_document.default_check_options with
                                                          previous = Some inserted; on_failure = Some (fun prefix -> failed := Some prefix)}
                            initial (document 4 "lemma first: shows On = On by refl" ["lemma inserted: shows On = On by refl"])));
      check "the citing lemma fails" (match !failed with
          | Some prefix -> String.starts_with ~prefix:"lemma fourth:" (Source.slice prefix.failed_command)
          | None -> false);
      let registered = success (Theory_document.check initial (document 5 "lemma first [intro]: shows Off = Off by refl" [])) in
      let restated = success (Theory_document.check ~options:{Theory_document.default_check_options with previous = Some registered}
                                initial (document 6 "lemma first [intro]: shows (Off = Off) by refl" [])) in
      check_eq "a restated rule may change any later proof" ~show:string_of_int 0 restated.reused_suffix;
      let redeclared = success (Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous}
                                  initial (document ~other:"data other = Left | Middle | Right" 7 "lemma first: shows Off = Off by refl" [])) in
      check_eq "an edited declaration may change the goals of every later lemma" ~show:string_of_int 0 redeclared.reused_suffix;
      check "the lemma whose goal changed is checked again" (seconds redeclared "third" <> seconds previous "third");
      let traced = Search_control.start {Search_control.default with trace = Some ignore} in
      let retraced = success (Theory_document.check ~options:{Theory_document.default_check_options with
                                                              previous = Some previous; control = Some traced}
                                initial (document 8 "lemma first: shows (Off = Off) by refl" [])) in
      check_eq "a traced check keeps no later proof" ~show:string_of_int 0 retraced.reused_suffix);

  run "a restated lemma of a locale leaves no later proof in a locale its theorem" (fun () ->
      let lines again later = String.concat "\n"
          ["theory Example where"; "locale Holding = fixes p : prop assumes holds: p where"; again;
           "  lemma other: shows ⊤ by truth"; "end"; later; ""] in
      let document version again later =
        parse_theory (Source.make ~uri:"file:///Example.grd" ~version (lines again later)) |> success in
      let old = document 1 "  lemma again: shows p by (exact holds)" "lemma outside: shows ⊤ by truth" in
      let initial = Theory.import ~name:old.name base [] in
      let previous = success (Theory_document.check initial old) in
      let current = success (Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous}
                               initial (document 2 "  lemma again: shows (p) by (exact holds)" "lemma outside: shows ⊤ by truth")) in
      check_eq "only the lemma outside the locale keeps its proof" ~show:string_of_int 1 current.reused_suffix;
      check "the lemma in the locale ran and the one outside kept its theorem"
        (List.map (fun (result : Theory_document.result) -> result.provenance) current.results
         = Theory_document.[Kept; Ran; Ran; Ran; Theorem_kept]));

  run "a restated lemma leaves no later proof its theorem where a method may find the lemma unnamed" (fun () ->
      let lines first = String.concat "\n"
          ["theory Example where"; "data flag = Off | On"; first; "method closing = refl";
           "lemma split: fixes x : flag shows x = x by (cases x; refl)"; "lemma scripted: shows On = On by closing";
           "lemma plain: shows Off = Off by refl"; ""] in
      let document version first = parse_theory (Source.make ~uri:"file:///Example.grd" ~version (lines first)) |> success in
      let initial = Theory.import ~name:(Theory_name.of_string "Example") base [] in
      let restate previous version first =
        success (Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous}
                   initial (document version first)) in
      let provenances (checked : Theory_document.checked) =
        List.map (fun (result : Theory_document.result) -> result.provenance) checked.results in
      let previous = success (Theory_document.check initial (document 1 "lemma first: shows Off = Off by refl")) in
      let current = restate previous 2 "lemma first: shows (Off = Off) by refl" in
      check_eq "only the lemma that neither splits cases nor calls a script keeps its proof" ~show:string_of_int 1
        current.reused_suffix;
      check "the lemmas splitting cases or calling a script ran"
        (provenances current = Theory_document.[Kept; Ran; Ran; Ran; Ran; Theorem_kept]);
      (* [compute] reads [c.spec] and [induct] reads [t.induct] by the
         names they build, which no proof need write. *)
      let previous = success (Theory_document.check initial (document 3 "lemma flag.extra: shows Off = Off by refl")) in
      let current = restate previous 4 "lemma flag.extra: shows (Off = Off) by refl" in
      check_eq "a restated lemma named under a type keeps no later proof" ~show:string_of_int 0 current.reused_suffix);

  run "relocation refuses a range with no place in the current source" (fun () ->
      let previous = Source.make ~uri:"file:///Example.grd" ~version:1 "lemma a: shows ⊤ by truth\nlemma b: shows ⊤ by truth\n" in
      let current = Source.make ~uri:"file:///Example.grd" ~version:2 "lemma a: shows ⊤\n  by (truth)\nlemma b: shows ⊤ by truth\n" in
      let range source start stop = Source.range source start stop in
      let first_stop = String.index (Source.text previous) '\n' in
      let statement_stop = String.length "lemma a: shows ⊤" in
      let current_stop = statement_stop + String.length "\n  by (truth)" in
      let moves = [Command_relocation.around ~was:(range previous 0 first_stop) ~now:(range current 0 current_stop)
                     ~edited:(range previous statement_stop first_stop);
                   Command_relocation.moved ~was:(range previous (first_stop + 1) (Source.text previous |> String.length |> pred))
                     ~now:(range current (current_stop + 1) (Source.text current |> String.length |> pred))] in
      let relocate = Command_relocation.relocation previous moves in
      let refused start stop = match relocate (range previous start stop) with
        | _ -> false
        | exception Invalid_argument _ -> true in
      check_eq "the whole edited command moves to its current text" ~show:Fun.id "lemma a: shows ⊤\n  by (truth)"
        (Source.slice (relocate (range previous 0 first_stop)));
      check_eq "its statement keeps its place" ~show:Fun.id "shows ⊤" (Source.slice (relocate (range previous 9 statement_stop)));
      check "a range starting in the old proof is refused" (refused (statement_stop + 4) first_stop);
      check "a range ending in the old proof is refused" (refused 0 (statement_stop + 4));
      check "a range escaping its command is refused" (refused (first_stop - 2) (first_stop + 3));
      check_eq "a later command moves whole" ~show:Fun.id "lemma b"
        (Source.slice (relocate (range previous (first_stop + 1) (first_stop + 8)))));

  run "deferred prefix reuse releases old documents and replays current locations" (fun () ->
      let initial = Theory.import ~name:(Theory_name.of_string "Example") base [] in
      let document version = parse_theory (Source.make ~uri:"file:///Example.grd" ~version
          (String.make version '\n' ^ "theory Example where\nlemma first: shows ⊤ by truth\n")) |> success in
      let weak = Weak.create 1 in
      let rec revisions version previous =
        if version = 40 then previous else (
          if version = 1 then Weak.set weak 0 (Some previous);
          let current = Theory_document.check ~options:{Theory_document.default_check_options with observe = false; previous = Some previous} initial (document version) |> success in
          revisions (version + 1) current) in
      let current = revisions 1 (Theory_document.check ~options:{Theory_document.default_check_options with observe = false} initial (document 0) |> success) in
      Gc.full_major ();
      check "old checked document is collectible" (not (Weak.check weak 0));
      let observations = Theory_document.snapshots (List.hd current.results).proof in
      check "deferred proof remains observable" (observations <> []);
      check "replay belongs to the latest source" (List.for_all (fun (snapshot : Proof_check.snapshot) ->
          snapshot.range.source == current.document.source) observations));

  run "reused nested macros keep current provenance and their original scope" (fun () ->
      let text = "theory Example where\nlemma known: shows ⊤ by truth\n\
                  method inner = exact known\nmethod outer = inner\n" in
      let old = parse text in
      let initial = Theory.import ~name:old.name base [] in
      let previous = Theory_document.check initial old |> success in
      let original = List.hd (Theory.fact previous.theory (Ident.of_string "Example.known")).theorems in
      (* Force the old export cache before moving the document. *)
      ignore (Theory.import ~name:(Theory_name.of_string "Before") base [previous.theory]);
      let source = Source.make ~uri:(Source.uri old.source) ~version:4
          ("\n\n" ^ text ^ "lemma works: assumes known: ⊥ shows ⊤ by outer\n\
                            lemma fails: shows ⊥ by outer\n") in
      let document = parse_theory source |> success in
      let failed = ref None and reused = ref None in
      let outcome = Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous; on_progress = Some (fun progress -> if !reused = None then reused := Some progress.Theory_document.checked); on_failure = Some (fun prefix -> failed := Some prefix)} initial document in
      check "the old commands were reused" (!reused = Some (List.length old.commands));
      (match outcome with
       | Ok _ -> check "the failing invocation is rejected" false
       | Error diagnostic ->
           check "nested macro failures retain their causes" (diagnostic.causes <> []);
           let rec ranges (diagnostic : Diagnostic.t) =
             diagnostic.primary :: List.map (fun (item : Diagnostic.related) -> item.range) diagnostic.related
             @ List.concat_map ranges diagnostic.causes in
           check "every nested diagnostic points into the edited snapshot"
             (List.for_all (fun range -> range.Source.source == source) (ranges diagnostic)));
      let prefix = Option.get !failed in
      check "a caller's label cannot replace the captured theory fact"
        (Option.is_some (Theory.find_fact prefix.theory (Ident.of_string "Example.works")));
      let outer = Theory.find_macro prefix.theory (Ident.of_string "Example.outer") |> Option.get in
      let inner = Theory.find_macro outer.macro_definition (Ident.of_string "Example.inner") |> Option.get in
      List.iter (fun (macro : Theory.macro) ->
          let named = Ident.to_string macro.macro_name ^ ": " in
          check (named ^ "macro navigation and its complete script use the current version")
            ((Option.get macro.macro_origin).source == source && macro.macro_script.range.source == source);
          let captured = Theory.fact macro.macro_definition (Ident.of_string "Example.known") in
          check (named ^ "captured context provenance is current")
            (List.for_all (fun range -> range.Source.source == source) captured.origins);
          check (named ^ "captured theorem identity is retained") (List.hd captured.theorems == original);
          check (named ^ "the captured context still excludes later commands")
            (Theory.find_fact macro.macro_definition (Ident.of_string "Example.works") = None)) [outer; inner];
      check "a macro's captured context still excludes itself"
        (Theory.find_macro inner.macro_definition (Ident.of_string "Example.inner") = None);
      let imported = Theory.import ~name:(Theory_name.of_string "After") base [prefix.theory] in
      let fact = Theory.fact imported (Ident.of_string "Example.known") in
      check "an importer receives relocated exports after the old cache was forced"
        (List.for_all (fun range -> range.Source.source == source) fact.origins);
      let indirect = Theory.import ~name:(Theory_name.of_string "Indirect") base [imported] in
      let hidden = Theory.hidden indirect |> List.find_map (fun (name, theory) ->
          if Theory_name.to_string name = "Example" then Some theory else None) |> Option.get in
      check "hidden-ancestor queries receive current provenance"
        (List.for_all (fun range -> range.Source.source == source)
           (Theory.fact hidden (Ident.of_string "Example.known")).origins);
      let old_macro = Theory.find_macro previous.theory (Ident.of_string "Example.outer") |> Option.get in
      check "the previous macro snapshot remains immutable" (old_macro.macro_script.range.source == old.source));

  (* The snapshots of a theory share the laws its arithmetic methods have
     established. Here the old check establishes laws at ℕ through the
     instances below; editing the import above them, as aliasing it does,
     declares those instances afresh, and arith must not recall laws resting
     on the instances they replace. *)
  run "a resumed check recalls no law resting on replaced declarations" (fun () ->
      let foundation = Foundation.create bootstrap in
      let imports = ["Algebra.Monoid"; "Algebra.OrderedSemiring"; "Algebra.Semiring"; "Arithmetic.Natural.Addition";
                     "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Bounds"; "Arithmetic.Natural.Comparison"] in
      let text bounds = {|theory Example where
open import Algebra.Monoid
open import Algebra.OrderedSemiring
open import Algebra.Semiring
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
|} ^ bounds ^ {|
open import Arithmetic.Natural.Comparison
instance additive_monoid ℕ where by (auto simp: add_assoc)
instance additive_comm_monoid ℕ where by (auto simp: add_comm)
instance additive_cancel_comm_monoid ℕ where
proof -
  have k + m = k + n ⇔ m = n for k m n : ℕ
    by (induct k) (auto simp: add_zero add_suc suc_inj_eq)
  then show ?thesis
    by auto
qed
instance multiplicative_monoid ℕ where by (auto simp: mul_assoc)
instance semiring ℕ where by (auto simp: mul_add add_mul)
instance multiplicative_comm_monoid ℕ where by (auto simp: mul_comm)
instance comm_semiring ℕ where by (auto simp: mul_comm)
instance nontrivial_semiring ℕ where by simp
instance ordered_additive_comm_monoid ℕ where by auto
instance ordered_additive_cancel_comm_monoid ℕ where by auto
instance ordered_comm_semiring ℕ where
by (auto simp: ordered_additive_comm_monoid_nat.unfoldings intro: mul_le_mono_left)
instance linear_ordered_comm_semiring ℕ where
by (auto simp: ordered_comm_semiring_nat.unfoldings linear_order_nat.unfoldings)
lemma positive:
  fixes b : ℕ
  assumes base: Suc Zero < b
  shows b ≠ Zero
using base
by arith
|} in
      let old = parse (text "open import Arithmetic.Natural.Bounds") in
      let initial = Theory.import ~name:old.name foundation (Library_fixture.load_all foundation imports) in
      let previous = success (Theory_document.check initial old) in
      let aliased = parse (text "open import Arithmetic.Natural.Bounds as Bounds") in
      let current = success (Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous} initial aliased) in
      check_eq "the imports before the edited one are reused" ~show:string_of_int 4 current.reused);

  run "stateful extension executions are not skipped by prefix reuse" (fun () ->
      let document = parse "theory Example where lemma native: shows ⊤ by native " in
      let initial = Theory.import ~name:document.name base [] in
      let calls = ref 0 in
      let extensions = [Ident.of_string "Example.native", fun _ _ ->
          incr calls;
          [], fun _ -> Logic.truth] in
      let previous = success (Theory_document.check ~options:{Theory_document.default_check_options with extensions} initial document) in
      let current = success (Theory_document.check ~options:{Theory_document.default_check_options with extensions; previous = Some previous} initial document) in
      check "extension runs for both checks" (!calls = 2 && current.reused = 0);
      check "extension checkpoints are explicitly not reusable" (not previous.reusable));
  run "comprehension declarations preserve empty types and parameter order" (fun () ->
      let checked = check_document {|theory Example where

type empty = {p : prop | ⊥} via represent

lemma (at grade I) injectivity: shows represent a = represent b ⇒ a = b
  by (intro; rule empty.injective; assumption)

type binary β α = {f : β → α | ⊤} via underlying

|} |> success in
      check "an empty comprehension declares a type"
        (Kernel.type_arity (Theory.signature checked.theory) "Example.empty" = 0);
      let instance = Theory.parse_term checked.theory "(underlying : binary prop Prelude.Unit.unit → prop → Prelude.Unit.unit)" in
      check "header order determines argument positions"
        (Kernel.type_equal (Kernel.type_of instance)
           (Parser.parse_type (Theory.syntax checked.theory) ~scope:(Theory.scope checked.theory)
              "binary prop Prelude.Unit.unit → prop → Prelude.Unit.unit"));
      List.iter (fun (declaration, message) ->
          rejected ("invalid comprehension rejected: " ^ declaration) ~code:"declaration.failed" ~message
            (check_document ("theory Bad where " ^ declaration ^ " "))) [
        "type captured = {p : prop | q} via represent", "subtype: the predicate has the free variable q";
        "type omitted = {x : α | ⊤} via represent", "subtype: parameters must name every free type variable of the predicate";
        "type duplicate α α = {x : α | ⊤} via represent", "subtype: the type parameters must be distinct";
      ]);
  run "phantom comprehension, datatype and structure indices preserve empty types" (fun () ->
      let checked = check_document {|theory Example where

type empty = {p : prop | ⊥} via empty_rep
type phantom β α = {p : prop | ⊤} via represent
data token α = Token prop
structure view α = payload : prop

fun unwrap : token α → prop where
  unwrap (Token p) = p

lemma (at grade I) empty_index_token:
  shows ∃value : token empty. ⊤
by (witness (Token ⊤ : token empty)) auto

lemma (at grade I) token_payload:
  shows unwrap (Token ⊤ : token empty) = ⊤
by simp

lemma (at grade I) empty_index_view:
  shows payload (mk_view ⊤ : view empty) = ⊤
by simp

lemma (at grade I) view_reconstruction:
  fixes value : view empty
  shows mk_view (payload value) = value
by (rule view.eta)

|} |> success in
      check "all declared phantom arguments remain in their type constructors"
        (List.for_all (fun (name, arity) -> Kernel.type_arity (Theory.signature checked.theory) name = arity)
           ["Example.phantom", 2; "Example.token", 1; "Example.view", 1]);
      let representation = Theory.parse_term checked.theory "(represent : phantom prop empty → prop)" in
      check "the explicitly declared phantom parameter order is retained"
        (Kernel.type_equal (Kernel.type_of representation) (Parser.parse_type (Theory.syntax checked.theory)
           ~scope:(Theory.scope checked.theory) "phantom prop empty → prop"));
      check "empty-index source proofs reconstruct without extra assumptions"
        (List.for_all (fun name -> List.for_all closed_constructive
             (Theory.fact checked.theory (Ident.of_string ("Example." ^ name))).theorems)
           ["empty_index_token"; "token_payload"; "empty_index_view"; "view_reconstruction"]));
  run "quotient declarations read, check, and print laws that read back" (fun () ->
      let text = {|theory Example where

def quotient : α → α → α where
  quotient a b = a

lemma first: shows quotient a b = a
  by (simp add: quotient.def)

quotient parity = Data.Boolean.Basic.bool / (λa b. a = b) via class_of
  by auto

lemma (at grade I) classes: shows class_of a = class_of b ⇒ a = b
  by (simp add: parity.eq_iff)

|} in
      let document = parse text in
      let quotients = List.filter_map (fun command -> match command.Theory_syntax.node with
          | Quotient quotient -> Some (Source.slice quotient.declaration)
          | _ -> None) document.commands in
      check "quotient is a command where its declaration form follows, and a name elsewhere"
        (quotients = ["quotient parity = Data.Boolean.Basic.bool / (λa b. a = b) via class_of"]
         && List.length document.commands = 4);
      let checked = check_document text |> success in
      check "the quotient is a new nullary type"
        (Kernel.type_arity (Theory.signature checked.theory) "Example.parity" = 0);
      check "an ordinary constant may still be called quotient"
        ((Theory.fact checked.theory (Ident.of_string "Example.first")).theorems <> []);
      check "every published quotient law survives being printed and read back"
        (List.for_all (fun law ->
             List.for_all (fun theorem ->
                 let text = Printer.string_of_term (Printer.options (Theory.syntax checked.theory)) (Kernel.conclusion theorem) in
                 try Kernel.alpha_equal (Theory.parse_term checked.theory text) (Kernel.conclusion theorem) with _ -> false)
               (Theory.fact checked.theory (Ident.of_string ("Example.parity." ^ law))).theorems)
           ["eq_iff"; "represented"; "cases"; "induct"; "lift"]);
      rejected "a quotient needs a proof of its obligation" ~code:"theory.syntax" ~message:"a quotient requires by or proof"
        (check_document "theory Bad where quotient q = Data.Boolean.Basic.bool / (λa b. a = b) via c "));
  run "structure declarations coexist with contextual proof fact labels" (fun () ->
      let checked = success (check_document {|theory Example where
lemma local_label: shows ⊤
proof -
  have structure: ⊤ by truth
  note copied = structure
  from structure copied show ⊤ by assumption
qed
structure point α = x : α, y : nat
lemma statement_label: assumes structure: p shows p
  using structure by assumption
lemma note_label: shows ⊤
proof -
  have h: ⊤ by truth
  note structure = h
  show ⊤ by (exact structure)
qed
lemma conditional_label: shows p ⇒ p
proof -
  have h: p if structure: p using structure by assumption
  show ?thesis by (exact h)
qed
lemma case_label: shows ⊤
proof -
  consider (structure) ⊤ by auto
  then show ?thesis
  proof cases
    case structure
    then show ?case by assumption
  qed
qed
lemma selector: shows x (mk_point a b) = a by simp
|}) in
      check "the real structure declaration still starts a command"
        (Kernel.type_arity (Theory.signature checked.theory) "Example.point" = 1);
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact checked.theory (Ident.of_string ("Example." ^ name))).theorems in
          check (name ^ ": contextual fact labels reconstruct closed constructive proofs")
            (Kernel.hypotheses theorem = [] && Kernel.context theorem = []
             && Kernel.grade theorem = World.intuitionistic))
        ["local_label"; "statement_label"; "note_label"; "conditional_label"; "case_label"; "selector"];
      rejected "structure stays reserved for local bound variables"
        ~code:"proof.syntax" ~message:"“structure” is a reserved word and cannot be a local name"
        (check_document {|theory Example where
lemma bad: shows ⊤ proof - fix structure : nat show ⊤ by truth qed
|}));
  run "malformed structure declarations are refused" (fun () ->
      List.iter (fun (declaration, code, message) ->
          let checked = check_document ("theory Bad where " ^ declaration ^ " ") in
          rejected ("invalid structure rejected: " ^ declaration) ~code ~message checked;
          (* A rule of structures is refused at the declaration, not the whole input. *)
          if code = "declaration.failed" then
            Result.iter_error (fun (diagnostic : Diagnostic.t) ->
                check ("refused at the declaration: " ^ Source.slice diagnostic.primary)
                  (String.starts_with ~prefix:"structure" (Source.slice diagnostic.primary))) checked) [
        "structure duplicate α α = x : α", "declaration.failed", "structure: the type parameters must be distinct";
        "structure omitted α = x : β", "declaration.failed", "structure: the type of field x mentions β, which is neither a declared type nor a parameter of omitted";
        (* An undeclared type name is read as a type variable, and is reported
           as possibly either. *)
        "structure entry = valid : prop, record : tlb_record", "declaration.failed",
        "structure: the type of field record mentions tlb_record, which is neither a declared type nor a parameter of entry";
        (* Two fields of one name would declare one selector twice. *)
        "structure repeated α = x : α, x : α", "declaration.failed", "structure: the field names must be distinct";
        (* Structures are not recursive: the name is never in scope for its own
           fields, so this is an unknown type constructor. *)
        "structure tree α = here : α, below : tree α", "elaboration.type", "unknown type constructor tree";
      ]);
  run "a unique specification checks its proof before declaring a constant" (fun () ->
      rejected "no witness can be assumed for an arbitrary type" ~code:"proof.incomplete" ~message:"proof: unsolved goals" (check_document
          "theory Bad where specification arbitrary : α where arbitrary = arbitrary grade I by (unique; try (witness arbitrary); try simp) "));

  (* The implicit parameters are quantified in the order of the specified
     constant's arguments, not of their first occurrence, so that the
     obligation has the shape of the unique-choice lemmas, ∃!f. ∀x y. R x y (f x y). *)
  run "specification parameters follow the constant's arguments" (fun () ->
      let checked = check_document {|theory Example where

specification first : α → α → α where y = y ⇒ first x y = x grade I
  by (unique; (witness (λx y : α. x) | intro); repeat (intro | ext); simp)
|} |> success in
      let theorem = List.hd (Theory.fact checked.theory (Ident.of_string "Example.first.spec")).theorems in
      let names = List.map (fun v -> fst (Syntax.destruct_variable v)) (fst (Syntax.strip_forall (Kernel.conclusion theorem))) in
      check_eq "the arguments are quantified in order" ~show:(String.concat " ") ["x"; "y"] names);


  run "structured specification rejects mere existence without changing the signature" (fun () ->
      let environment = Environment.create (Theory.environment base) in
      let variable = Kernel.make_variable ("p", Kernel.prop_type) in
      let property = Syntax.make_equation (variable, Syntax.truth_term) in
      let spec = Specification_spec.{name = Ident.of_string "chosen"; context = []; predicate = Kernel.make_abstraction (variable, property)} in
      let existence = Logic.exists (Syntax.make_exists (variable, property)) Syntax.truth_term (Conversion.reflexive Syntax.truth_term) in
      let before = Environment.signature environment in
      refused_with "ordinary existence is insufficient" "specification: the theorem does not prove the goal" (fun () -> Specification.define environment spec existence);
      check "failed declaration is atomic" (Kernel.Signature.same_declarations before (Environment.signature environment));
      let unique = Logic.uexists_intro existence
          (Tactics.prove ~bound:World.intuitionistic
             (Parser.parse_prop (Environment.syntax environment) "∀p q:prop. p = ⊤ ∧ q = ⊤ ⇒ p = q")
             (Reasoner.force [])) in
      let invalid = {spec with context = [Ident.of_string "Missing.class"]} in
      refused_with "unknown dictionary metadata is rejected" "specification: unknown class Missing.class" (fun () -> Specification.define environment invalid unique);
      check "metadata failure is atomic" (Kernel.Signature.same_declarations before (Environment.signature environment)));
  (* The two definition commands differ in exactly one respect, and it is this
     one: a function's equations compute, so they rewrite wherever they apply,
     while a definition's fix a meaning and wait to be named. A theory that
     wants a definition to rewrite anyway says so once, and thereafter it does. *)
  (* A datatype has a distinctness rule for each ordered pair of its
     constructors. The simplifier holds none of them: a procedure proves
     the one an equation needs, and the fact is proved where it is cited. *)
  run "a datatype's distinctness is a procedure and a fact proved when cited" (fun () ->
      let source body = {|theory Example where

data shape α = Point | Line α | Arc α α | Ring nat | Pair α nat | Box (shape α) | Fan α (shape α) | Spot

|} ^ body ^ "\n" in
      let checked = success (check_document (source "")) in
      let shape = Datatype_registry.datatype (Environment.datatypes (Environment.create (Theory.environment checked.theory)))
          (Ident.of_string "Example.shape") in
      check "its declaration proves no distinctness rule" (match shape.shape with
          | Indexed { distinct; _ } -> Option.is_none (Deferred.peek distinct)
          | Enumeration _ | General _ -> false);
      check_ok "the simplifier decides an equation of two constructions"
        (check_document (source "lemma (at grade I) apart: shows ¬(Arc x y = Fan z s) by simp"));
      check_ok "at an instance of the type, either way round"
        (check_document (source "lemma (at grade I) instances: shows ¬(Spot = Ring (Suc n)) ∧ ¬(Line Zero = Spot) by simp"));
      check_ok "a proof cites the rules by the fact's name"
        (check_document (source "lemma (at grade I) cited: shows ¬(Arc x y = Fan z s) by (simp only: shape.distinct)"));
      check_ok "or one of them by its place"
        (check_document (source "lemma (at grade I) one: shows ¬(Point = Box s) by (simp only: shape.distinct(5))"));
      let theorems = (Theory.fact checked.theory (Ident.of_string "Example.shape.distinct")).theorems in
      let show theorem = Printer.string_of_thm (Printer.options (Theory.syntax checked.theory)) theorem in
      check_eq "a rule for each ordered pair" ~show:string_of_int 56 (List.length theorems);
      check_eq "stated as the construction states it" ~show:Fun.id
        "; ⊢ ∀x1 x2 x'1 t'1. Example.Arc x1 x2 = Example.Fan x'1 t'1 ⇔ ⊥ @ I" (show (List.nth theorems 19));
      check_eq "and in the other order" ~show:Fun.id
        "; ⊢ ∀x1 t1 x'1 x'2. Example.Fan x1 t1 = Example.Arc x'1 x'2 ⇔ ⊥ @ I" (show (List.nth theorems 44)));
  run "a function's equations rewrite on their own and a definition's wait" (fun () ->
      let example body = {|theory Example where

data flag = Off | On

fun flip : flag → flag where flip Off = On | flip On = Off

def twice : flag → flag where twice x = flip (flip x)

|} ^ body ^ {|

|} in
      let checks body = check_document (example body) in
      check_ok "a function unfolds without being asked" (checks "lemma (at grade I) computes: shows flip Off = On by simp");
      rejected "a definition does not" ~code:"proof.failed" ~message:"simp: nothing to simplify" (checks "lemma (at grade I) waits: shows twice Off = Off by simp");
      check_ok "naming its equation unfolds it there" (checks "lemma (at grade I) named: shows twice Off = Off by (simp add: twice.def)");
      check_ok "and declaring it unfolds it from then on" (checks "declare twice.def [simp]\n\nlemma (at grade I) declared: shows twice Off = Off by simp");
      let checked = checks "lemma (at grade I) named: shows twice Off = Off by (simp add: twice.def)" |> success in
      check "a definition is published under def, not simps"
        ((Theory.fact checked.theory (Ident.of_string "Example.twice.def")).theorems <> []
         && Option.is_none (Theory.find_fact checked.theory (Ident.of_string "Example.twice.simps")));
      check_ok "a section supplies the same equation" (checks "lemma (at grade I) added: shows twice Off = Off by (simp add: twice.def)");
      (* [only:] empties the simpset down to its congruences and procedures,
         which drops the basic rewrites too, so the reflexivity left at the end
         is the caller's. *)
      check_ok "only: restricts the simpset to what it names" (checks "lemma (at grade I) restricted: shows twice Off = Off by (simp only: twice.def flip.simps; refl)");
      rejected "only: leaves out what it does not name" ~code:"proof.failed" ~message:"simp: nothing to simplify" (checks "lemma (at grade I) narrow: shows flip Off = On by (simp only: twice.def)");
      rejected "del: takes a declared rewrite back out" ~code:"proof.failed" ~message:"simp: nothing to simplify" (checks ("declare twice.def [simp]\n\n"
                       ^ "lemma (at grade I) withheld: shows twice Off = Off by (simp del: twice.def)"));
      check_ok "del: still leaves the other rewrites in place" (checks ("declare twice.def [simp]\n\n"
                       ^ "lemma (at grade I) partial: shows flip Off = On by (simp del: twice.def)"));
      rejected "del: naming an unregistered fact is an error, not a silent no-op" ~code:"proof.argument" ~message:"del: removed no rule; twice.def is not registered here" (checks "lemma (at grade I) absent: shows flip Off = On by (simp del: twice.def)"));

  run "rule sections send each fact to the bucket that was named" (fun () ->
      let example body = {|theory Example where

data flag = Off | On

def lit : flag → prop where lit x = (x = On)

lemma (at grade I) lit_intro: shows x = On ⇒ lit x by (simp add: lit.def)

|} ^ body ^ {|

|} in
      let checks body = check_document (example body) in
      rejected "the rule is needed at all" ~code:"proof.incomplete" ~message:"proof: unsolved goals" (checks "lemma (at grade I) bare: shows y = On ⇒ lit y by auto");
      check_ok "intro: supplies it to the classical ladder" (checks "lemma (at grade I) reasoned: shows y = On ⇒ lit y by (auto intro: lit_intro)");
      (* The tableau denies the goal, which is [C], so the bound must allow it. *)
      check_ok "intro: supplies it to the tableau search" (checks "lemma (at grade C) tableau: shows y = On ⇒ lit y by (blast intro: lit_intro)");
      check_ok "intro: supplies it to the intuitionistic search" (checks "lemma (at grade I) sequent: shows y = On ⇒ lit y by (iprover intro: lit_intro)");
      check_ok "simp: unfolds where intro: would not" (checks "lemma (at grade I) unfolded: shows y = On ⇒ lit y by (auto simp: lit.def)");
      check_ok "a safe rule is still applied" (checks "lemma (at grade I) safely: shows y = On ⇒ lit y by (auto intro!: lit_intro)");
      rejected "a bang on a rewrite bucket is refused" ~code:"proof.argument" ~message:"simp!: only a rule the reasoner applies can be declared safe" (checks "lemma (at grade I) wrong: shows lit On by (simp simp!: lit.def)");
      List.iter (fun (method_, section) ->
          check_ok (method_ ^ " " ^ section ^ ": the rest of the ladder reaches the surface") (checks ("lemma (at grade I) rung: shows y = On ⇒ lit y by ("
                           ^ method_ ^ " " ^ section ^ ": lit_intro)")))
        (* The steps that cannot lose a proof take only the rules declared
           safe, so those two are asked for a safe one. *)
        ["safe", "intro!"; "clarify", "intro!"; "clarsimp", "intro!"; "fastforce", "intro"];
      rejected "a safe step will not apply a rule that was not declared safe" ~code:"proof.incomplete" ~message:"proof: unsolved goals" (checks "lemma (at grade I) unsafe: shows y = On ⇒ lit y by (safe intro: lit_intro)");
      check_ok "a destruction rule can be applied by name" (checks ("lemma (at grade I) forwards: shows lit x ⇒ x = On by (simp add: lit.def)\n\n"
                       ^ "lemma (at grade I) destructed: shows lit y ⇒ y = On \
                          by (intro; drule forwards; assumption)"));
      check_ok "a tuning word may precede the sections" (checks "lemma (at grade I) tuned: shows y = On ⇒ lit y by (auto (depth 6) intro: lit_intro)");
      rejected "an unknown tuning word is refused" ~code:"proof.argument" ~message:"auto accepts (depth n), (steps n); this option is not supported" (checks "lemma (at grade I) wrong: shows lit On by (auto (widdershins) intro: lit_intro)");
      rejected "a bound that is not a number is refused" ~code:"proof.argument" ~message:"deep is not a bound" (checks "lemma (at grade I) wrong: shows lit On by (auto (depth deep) intro: lit_intro)");
      (* [no_asm] leaves the assumptions out, so the equation that would have
         rewritten the goal is not available to it. *)
      rejected "no_asm keeps the assumptions out of the simplification" ~code:"proof.incomplete" ~message:"proof: unsolved goals" (checks "lemma (at grade I) kept: shows y = On ⇒ lit y ∨ lit x by (intro; simp (no_asm) add: lit.def)");
      check_ok "and the default form uses them" (checks "lemma (at grade I) used: shows y = On ⇒ lit y by (intro; simp add: lit.def)");
      (* [flip:] rewrites with the reverse of an equation and takes the
         equation itself out, so the two cannot undo each other. *)
      let marked body = checks ("def mark : flag where mark = On\n\n\
                                 lemma (at grade I) mark_on [simp]: shows mark = On by (simp add: mark.def)\n\n" ^ body) in
      check_ok "flip: rewrites with the reverse of an equation"
        (marked "lemma (at grade I) back: shows lit On ⇒ lit mark by (simp flip: mark_on)");
      check_ok "and does so under the methods that also search"
        (marked "lemma (at grade I) searched: shows lit On ⇒ lit mark by (auto simp flip: mark_on)");
      rejected "and removes the equation as it was registered" ~code:"proof.failed" ~message:"simp: nothing to simplify"
        (marked "lemma (at grade I) kept: shows lit mark by (simp flip: mark_on)");
      rejected "a fact that is not an equation has no reverse" ~code:"proof.argument"
        ~message:"flip: the fact is not an equation, so it has no reverse"
        (checks "lemma (at grade I) wrong: shows y = On ⇒ lit y by (simp flip: lit_intro)");
      rejected "only rewrites can be flipped" ~code:"proof.argument" ~message:"intro flip: only rewrites can be flipped"
        (checks "lemma (at grade I) wrong: shows y = On ⇒ lit y by (auto intro flip: lit_intro)");
      rejected "and a method without rewrites has none to flip" ~code:"proof.argument"
        ~message:"flip: this method has no rewrites to flip"
        (checks "lemma (at grade C) wrong: shows y = On ⇒ lit y by (blast flip: lit_intro)"));

  run "attributes register checked laws for subsequent proofs" (fun () ->
      let checked = check_document {|theory Example where

data flag = Off | On

fun flip : flag → flag where flip Off = On | flip On = Off

specification chosen [simp] : prop where chosen = ⊤
  by (unique; (witness (⊤) | intro); simp)

lemma chosen_is_true: shows chosen by simp

lemma fixed: shows flip Off = On by simp

declare fixed [intro]

|} |> success in
      check "registered specification property used by simp"
        ((Theory.fact checked.theory (Ident.of_string "Example.chosen_is_true")).theorems <> []);
      let fixed = List.hd (Theory.fact checked.theory (Ident.of_string "Example.fixed")).theorems in
      check "explicit declaration registers the selected theorem"
        (List.exists (fun theorem -> Kernel.alpha_equal (Kernel.conclusion theorem) (Kernel.conclusion fixed))
           (Rules.intro_rules (Theory.environment checked.theory).reasoner)));

  run "invalid and overpowered attributes cannot certify proofs" (fun () ->
      List.iter (fun (source, code, message) ->
          rejected ("bad registration reported: " ^ source) ~code ~message (check_document source)) [
        "theory Bad where lemma t [unknown]: shows ⊤ by truth ", "declaration.failed", "unknown theorem attribute or rule set unknown";
        "theory Bad where lemma t [simp, simp]: shows ⊤ by truth ", "theory.syntax", "duplicate theorem attribute simp";
        "theory Bad where lemma t [elim]: shows ⊤ by truth ", "declaration.failed",
        "rule registration: its conclusion is not one of the variables it quantifies";
      ];
      ignore (check_document "theory Good where lemma (at grade C) excluded [simp]: shows p ∨ ¬p by blast " |> success);
      rejected "classical simp theorem cannot solve a constructive goal" ~code:"proof.failed" ~message:"simp: grade C exceeds the goal's grade I" (check_document
          "theory Bad where lemma (at grade C) excluded [simp]: shows p ∨ ¬p by blast lemma (at grade I) constructive: shows p ∨ ¬p by (intro; simp) "));

  run "lawful operations admit local dictionaries" (fun () ->
      check_ok "the local dictionaries are introduced" (check_document {|theory Example where
class indexed α where
  index_value : α → nat

lemma local_index:
    fixes n : nat
    shows ∃d : indexed α. @index_value d = (λx. n)
  by (rule indexed.dictionary_intro)

class pointed α where
  point : α,
  step : α → α
satisfying
  fixed: step point = point

lemma local_point:
    fixes x : α
      and f : α → α
  assumes f x = x
    shows ∃d : pointed α. @point d = x ∧ @step d = f
  by (rule pointed.dictionary_intro; assumption)
|}));

  (* Shared by the successful document and the one that must be refused, so
     that the two differ only in the bound the last lemma asks for. *)
  let classes body = {|theory Example where

/// A preorder: a reflexive, transitive relation.
class preorder α where
  le : α → α → prop
satisfying
  refl: le x x,
  trans: le x y ⇒ le y z ⇒ le x z

/// Antisymmetry is stated of the superclass's own method.  Nothing names
/// the field that carries it: the dictionary is inferred from the type.
class preorder α ⇒ order α where satisfying
  antisym: le x y ⇒ le y x ⇒ x = y

/// The discrete order: the cheapest order there is.
def le_nat : nat → nat → prop where
  le_nat m n = (m = n)

instance (at grade I) preorder nat where

  def le : nat → nat → prop where le = le_nat
by (simp add: le.def le_nat.def; auto)

instance (at grade I) order nat where
by (simp add: preorder_nat.unfoldings le_nat.def; auto)

/// Functions into an ordered type, ordered pointwise: an instance that needs
/// an instance, and so becomes a function of the dictionary its context asks
/// for.  Neither the definition nor the instance writes one.
def le_fun : preorder β ⇒ (α → β) → (α → β) → prop where
  le_fun f g = (∀x. le (f x) (g x))

instance (at grade I) preorder β ⇒ preorder (α → β) where

  def le : (α → β) → (α → β) → prop where le = le_fun
by (simp add: le.def le_fun.def preorder.refl; iprover only: preorder.trans)

/// Propositions under material implication.  Reflexivity here is excluded
/// middle and nothing weaker, so the instance is classical and records it.
def le_prop : prop → prop → prop where
  le_prop p q = (¬p ∨ q)

instance (at grade C) preorder prop where

  def le : prop → prop → prop where le = le_prop
by (simp add: le.def le_prop.def; blast)

|} ^ body ^ {|

|} in

  run "classes and instances are ordinary declarations" (fun () ->
      let checked = check_document (classes "") |> success in
      let fact name = (Theory.fact checked.theory (Ident.of_string name)).theorems in
      List.iter (fun name -> check ("a class publishes its laws: " ^ name) (fact name <> []))
        ["Example.preorder.refl"; "Example.preorder.trans"; "Example.order.antisym"];
      check "a class declares a type of its own arity"
        (Kernel.type_arity (Theory.signature checked.theory) "Example.preorder" = 1);
      check "a superclass coercion is a constant, so its laws hold by typing"
        (Kernel.type_equal (Kernel.constant_type (Theory.signature checked.theory) "Example.order.super_preorder")
           (Syntax.make_function_type
              (Kernel.make_type (Theory.signature checked.theory) ("Example.order", [Kernel.make_type_variable "α"]),
               Kernel.make_type (Theory.signature checked.theory) ("Example.preorder", [Kernel.make_type_variable "α"]))));
      (* Line breaks are the pretty-printer's business, not the reading's. *)
      let show theorem =
        Printer.string_of_thm (Printer.options (Theory.syntax checked.theory)) theorem
        |> String.split_on_char '\n' |> List.concat_map (String.split_on_char ' ')
        |> List.filter (fun word -> word <> "") |> String.concat " " in
      let says name text = match fact name with
        | theorem :: _ -> contains (show theorem) text
        | _ -> false in
      (* The dictionary is written in none of these: it is inferred on the way
         in and suppressed on the way out, by the one resolver. *)
      check "an instance says what its methods compute"
        (says "Example.preorder_nat.unfoldings" "⊢ Example.le = Example.preorder_nat.le @ I");
      check "a superclass coercion says which dictionary it carries"
        (says "Example.order_nat.unfoldings" "⊢ Example.order.super_preorder = Example.preorder_nat @ I");
      check "class laws print as themselves, with no lossless escape"
        (List.for_all (fun name ->
             List.for_all (fun theorem ->
                 let text = show theorem in
                 not (contains text "@c(") && not (contains text "@ty("))
               (fact name))
           ["Example.preorder.refl"; "Example.preorder.trans"; "Example.order.antisym"]);
      check "an instance needing an instance is a function of the dictionary its context asks for"
        (says "Example.preorder_fun.unfoldings"
           "⊢ ∀(preorder_b : Example.preorder β). Example.le = Example.preorder_fun.le @ I");
      (* A generic law asks for a dictionary before it applies, so rewriting
         never matches it at a concrete type.  The instance restates it. *)
      List.iter (fun (name, text) -> check ("an instance restates the laws it satisfies: " ^ name)
                    (says name text))
        ["Example.preorder_nat.refl", "⊢ ∀x. Example.preorder_nat.le x x @ I";
         "Example.preorder_nat.trans",
         "⊢ ∀x y z. Example.preorder_nat.le x y ⇒ Example.preorder_nat.le y z ⇒ Example.preorder_nat.le x z @ I";
         "Example.preorder_fun.refl", "⊢ ∀(preorder_b : Example.preorder β) x. Example.preorder_fun.le x x @ I"];
      (* A law inherited from a superclass reaches only as far as the
         dictionary this instance bound to it; reducing further is that
         instance's business, and it has already done it. *)
      check "an inherited law is restated of the superclass dictionary supplied"
        (says "Example.order_nat.antisym"
           (* Nothing else fixes the type the method is used at, so the
              binders carry it: [∀x y.] would not read back. *)
           "⊢ ∀(x : nat) (y : nat). Example.le x y ⇒ Example.le y x ⇒ x = y @ I");
      (* The lossless escape stays lossless: the explicit constant form is
         never given a dictionary, so it can still say what it means. *)
      check "the explicit constant form takes the dictionary it is given and no other"
        (let read text = Theory.parse_term checked.theory text in
         Kernel.alpha_equal
           (read ("λ(d : Example.preorder α) x. @c(\"Example.le\", " ^ "@ty(\"fun\", @ty(\"Example.preorder\", @tv(\"α\")), @ty(\"fun\", @tv(\"α\"), @ty(\"fun\", @tv(\"α\"), @ty(\"prop\"))))" ^ ") d x x"))
           (read "λ(d : Example.preorder α) x. Example.le x x"));
      (* Risk one, met head on: a suppressed dictionary is only sound if
         reading the printed text back puts exactly it there again. *)
      check "every published class fact survives being printed and read back"
        (List.for_all (fun name ->
             List.for_all (fun theorem ->
                 let text = Printer.string_of_term (Printer.options (Theory.syntax checked.theory))
                     (Kernel.conclusion theorem) in
                 try Kernel.alpha_equal (Theory.parse_term checked.theory text) (Kernel.conclusion theorem)
                 with _ -> false)
               (fact name))
           ["Example.preorder.refl"; "Example.preorder.trans"; "Example.order.antisym";
            "Example.preorder_nat.unfoldings"; "Example.order_nat.unfoldings";
            "Example.preorder_fun.unfoldings"; "Example.preorder_prop.unfoldings"]);
      List.iter (fun name ->
          check ("a constructively proved instance stays at I: " ^ name)
            (Kernel.constant_support (Theory.signature checked.theory) name = World.intuitionistic))
        ["Example.preorder_nat"; "Example.order_nat"; "Example.preorder_fun"];
      (* The whole point of declaring instances rather than assuming them:
         the grade of the law proof is on the constant, and travels. *)
      check "a classically proved instance records that, and says so"
        (Kernel.constant_support (Theory.signature checked.theory) "Example.preorder_prop"
         = World.classical));

  run "a classical instance cannot be used under a constructive bound" (fun () ->
      (* Nothing names the instance: the elaborator finds it from the type,
         and with it the grade of the proof that justified it. *)
      let using bound = classes ("lemma (at grade " ^ bound ^ ") reflexive:\n\
        \  shows le (p : prop) p\n\
        by (simp add: preorder_prop.unfoldings le_prop.def; blast)") in
      ignore (check_document (using "C") |> success);
      rejected "the instance's own grade is what the goal must allow" ~code:"proof.failed" ~message:"simp: grade C exceeds the goal's grade I" (check_document (using "I"));
      (* The goal writes a method and no instance, so the refusal has to
         say which declaration the grade came from. *)
      check "the refusal names the instance whose laws cost that grade"
        (match check_document (using "I") with
         | Error diagnostic ->
             List.exists (function
                 | Diagnostic.Explanation note ->
                     contains note "Example.preorder_prop" && contains note "grade C"
                 | _ -> false) diagnostic.details
         | Ok _ -> false));


  run "inferred superclasses preserve instance grades" (fun () ->
      let subclass bound = classes ("class preorder α ⇒ inherited α where satisfying\n"
        ^ "  refl: le x x\ninstance (at grade " ^ bound ^ ") inherited prop where\n"
        ^ "by (iprover only: preorder.refl)\n") in
      let checked = check_document (subclass "C") |> success in
      let instance = Kernel.constant_support (Theory.signature checked.theory) "Example.inherited_prop" in
      check "the inferred classical superclass contributes its grade"
        (instance = World.classical);
      let projection = List.hd (Theory.fact checked.theory (Ident.of_string "Example.inherited_prop.unfoldings")).theorems in
      check "the automatic projection rewrite retains the classical grade"
        (Kernel.grade projection = World.classical);
      rejected "inference cannot introduce a classical superclass constructively" ~code:"proof.failed" ~message:"iprover: grade C exceeds the goal's grade I" (check_document (subclass "I")));

  run "a missing superclass names the requirement and the instance line" (fun () ->
      let source = {|theory Missing where
class base α where
  value : α → α
satisfying law: value x = x
class base α ⇒ derived α where satisfying law: value x = x
instance derived nat where
by (auto)
|} in
      match check_document source with
      | Ok _ -> failwith "the derived instance unexpectedly inferred a base instance"
      | Error diagnostic ->
          check_eq "specific error code" ~show:Fun.id "instance.missing_superclass" (Diagnostic.code_name diagnostic.code);
          check "the missing class and carrier are named"
            (contains diagnostic.message "base nat" && contains diagnostic.message "derived");
          check "the instance declaration is highlighted"
            (String.starts_with ~prefix:"instance derived nat" (Source.slice diagnostic.primary)));

  run "a class or instance is refused where it goes wrong" (fun () ->
      List.iter (fun (source, slice) ->
          match check_document source with
          | Error (diagnostic : Diagnostic.t) ->
              check (source ^ ": refused at " ^ Source.slice diagnostic.primary) (Source.slice diagnostic.primary = slice)
          | Ok _ -> check (source ^ " (accepted)") false) [
        "theory Bad where class empty α where flag : prop ", "class empty α where flag : prop";
        {|theory Bad where
class trivial α where unit : α satisfying law: unit = unit
instance (at grade I) trivial β where def unit : β where unit = x
by truth
|}, "β";
        "theory Bad where class nowhere α ⇒ order α where satisfying law: x = x ", "nowhere";
      ]);

  run "a class and an instance refuse what they cannot mean" (fun () ->
      List.iter (fun (source, code, message) ->
          rejected ("malformed class or instance reported: " ^ source) ~code ~message (check_document source)) [
        (* No method mentions the parameter, so there is no class to carve. *)
        "theory Bad where class empty α where flag : prop ", "declaration.failed", "class: no operation mentions the parameter α";
        (* The head must be a constructor applied to distinct variables. *)
        {|theory Bad where
class trivial α where unit : α satisfying law: unit = unit
instance (at grade I) trivial β where def unit : β where unit = x
by truth
|}, "declaration.failed", "a variable-head instance requires a class context";
        (* An unknown class is not silently a fresh one. *)
        "theory Bad where instance (at grade I) nowhere nat where
  def le : nat → nat → prop where le = Bad.le
by truth ", "elaboration.unknown", "unknown class nowhere";
        (* Nor is an unknown superclass. *)
        "theory Bad where class nowhere α ⇒ order α where satisfying law: x = x ", "elaboration.unknown", "unknown class nowhere";
        (* A structure is a bundle, not a knot: data is what ties one. *)
        "theory Bad where structure r α = f : r α ", "elaboration.type", "unknown type constructor r";
        (* Coherence is what the registry keeps, so a second instance at one
           head is refused rather than silently shadowing the first, even
           where its constant would have a name of its own. *)
        {|theory Bad where
class preorder α where le : α → α → prop satisfying refl: le x x
def le_nat : nat → nat → prop where le_nat m n = (m = n)
instance (at grade I) preorder nat where
  def le : nat → nat → prop where le = le_nat
by (simp add: le.def le_nat.def; auto)
namespace Other where
instance (at grade I) preorder nat where
  def le : nat → nat → prop where le = le_nat
by (simp add: le.def le_nat.def; auto)
end
|}, "declaration.failed", "there is already an instance of Bad.preorder at nat: Bad.preorder_nat";
        (* A ground instance is a constant, so its operations must be too:
           nothing may be left for a later context to supply. *)
        {|theory Bad where
class pointed α where point : α → prop satisfying law: point x ⇒ point x
instance (at grade I) pointed nat where
  def point : nat → prop where point n = p
by (intro; assumption)
|}, "declaration.failed", "define: the right side of equation 1 mentions p, which is neither bound by its patterns nor a constant in scope";
      ]);

  (* The point of the whole exercise: one statement, proved once, of every
     type that has an instance.  A sort is the only thing written down, and
     it becomes an ordinary universally quantified parameter. *)
  run "a sort states a constraint, and an instance discharges it" (fun () ->
      let checked = check_document (classes {|
/// Proved once, at every preordered type.
lemma (at grade I) chain:
  shows ∀(x : α : {preorder}) y z. le x y ⇒ le y z ⇒ le x z
by (iprover only: preorder.trans)

/// And used at one, with no dictionary written anywhere.
lemma (at grade I) chain_nat:
  shows ∀(m : nat) n p. le m n ⇒ le n p ⇒ le m p
by (iprover only: chain)|}) |> success in
      let show theorem =
        Printer.string_of_thm (Printer.options (Theory.syntax checked.theory)) theorem
        |> String.split_on_char '\n' |> List.concat_map (String.split_on_char ' ')
        |> List.filter (fun word -> word <> "") |> String.concat " " in
      let fact name = (Theory.fact checked.theory (Ident.of_string name)).theorems in
      check "a sort becomes a dictionary parameter, named in ASCII"
        (match fact "Example.chain" with
         | [theorem] -> show theorem =
             "; ⊢ ∀(preorder_a : Example.preorder α) x y z. Example.le x y ⇒ Example.le y z ⇒ Example.le x z @ I"
         | _ -> false);
      check "the constrained lemma applies at a type with an instance"
        (fact "Example.chain_nat" <> []));

  (* [fixes] and [assumes] are about the proof, not the theorem: they name
     what the script may cite. The theorem is the closed implication either
     way, so a presented lemma and the terse one must be indistinguishable
     once proved — which is what makes the two forms interchangeable rather
     than merely similar. *)
  run "a presented lemma states exactly what the terse one does" (fun () ->
      let checked = check_document (classes {|
/// Presented: the dictionary is fixed by the sort that constrains α.
lemma (at grade I) presented:
  fixes α : {preorder} and x y z : α
  assumes first : le x y and second : le y z
  shows le x z
by (iprover only: preorder.trans first second)

/// The same statement, said all at once.
lemma (at grade I) terse:
  shows ∀(x : α : {preorder}) y z. le x y ⇒ le y z ⇒ le x z
by (iprover only: preorder.trans)

/// An unnamed assumption is still a local fact, found without a name.
lemma (at grade I) unnamed:
  fixes m : nat
  assumes le m m
  shows le m m
by assumption|}) |> success in
      let show theorem =
        Printer.string_of_thm (Printer.options (Theory.syntax checked.theory)) theorem
        |> String.split_on_char '\n' |> List.concat_map (String.split_on_char ' ')
        |> List.filter (fun word -> word <> "") |> String.concat " " in
      let fact name = (Theory.fact checked.theory (Ident.of_string name)).theorems in
      check "fixes and assumes expand to the statement the terse form writes"
        (match fact "Example.presented", fact "Example.terse" with
         | [presented], [terse] -> show presented = show terse
         | _ -> false);
      check "and that statement is the one the sort syntax already gave"
        (match fact "Example.presented" with
         | [theorem] -> show theorem =
             "; ⊢ ∀(preorder_a : Example.preorder α) x y z. Example.le x y ⇒ Example.le y z ⇒ Example.le x z @ I"
         | _ -> false);
      check "an unnamed assumption is discharged into the statement"
        (match fact "Example.unnamed" with
         | [theorem] -> show theorem = "; ⊢ ∀(m : nat). Example.le m m ⇒ Example.le m m @ I"
         | _ -> false));

  (* A constraint is a parameter the author never wrote, so a structured
     proof passes over it and fixes the variables that were written. *)
  run "an unmet constraint says what is missing" (fun () ->
      let preamble = {|theory Bad where
class preorder α where
  le : α → α → prop
satisfying
  refl: le x x
data colour = Red | Green
|} in
      List.iter (fun (body, expected) ->
          rejected ("dictionary diagnostic: " ^ expected) ~code:"elaboration.dictionary" ~message:expected
            (check_document (preamble ^ body ^ "\n"))) [
        "lemma (at grade I) none: shows le Red Red by truth", "there is no instance preorder Bad.colour";
        "lemma (at grade I) open_: shows le x x by truth", "the type at which preorder is needed is undetermined; annotate it";
        {|def pick : preorder α → preorder α → α → prop where
  pick d e x = le x x|}, "more than one dictionary for Bad.preorder α is in scope: d and e";
      ]);

  (* A sort naming two classes that share a superclass is read as a class
     with both as parents would be: its dictionaries agree on the shared
     preorder, by premises the statement takes after its assumptions, so
     the laws of both classes speak of one order. Explicit dictionaries
     remain independent, as the diagnostic above shows. *)
  run "a sort with a shared superclass has one coherent order" (fun () ->
      let checked = check_document {|theory Example where
class preorder α where
  le : α → α → prop
satisfying
  refl: le x x

class preorder α ⇒ total α where satisfying
  connex: le x y ∨ le y x

class preorder α ⇒ decided α where
  strict : α → α → prop
satisfying
  strict_def: strict x y ⇔ le x y ∧ ¬le y x

lemma strict_of_not_below:
  fixes α : {total, decided}
  assumes ¬le y x
  shows strict x y
using total.connex[of x y] assms
by (auto simp: decided.strict_def)

lemma connex:
  fixes α : {total, decided}
  shows le x y ∨ le y x
by (simp add: total.connex)

lemma connex_rule:
  fixes α : {total, decided}
  shows le x y ∨ le y x
by (rule total.connex)

lemma connex_auto:
  fixes α : {total, decided}
  shows le x y ∨ le y x
by (auto intro: total.connex)

lemma generic_use:
  fixes α : {total, decided}
  assumes ¬le n m
  shows strict m n
using assms by (rule strict_of_not_below)

instance preorder nat where
  def le : nat → nat → prop where le m n = ⊤
by (simp add: le.def)

instance total nat where
by (simp add: preorder_nat.unfoldings)

instance decided nat where
  def strict : nat → nat → prop where strict m n = ⊥
by (simp add: strict.def preorder_nat.unfoldings)

lemma instance_use:
  fixes m n : nat
  assumes ¬le n m
  shows strict m n
using assms by (simp add: strict_of_not_below)
|} |> success in
      let show name = match (Theory.fact checked.theory (Ident.of_string name)).theorems with
        | [theorem] -> Printer.string_of_thm (Printer.options (Theory.syntax checked.theory)) theorem
                       |> String.split_on_char '\n' |> List.concat_map (String.split_on_char ' ')
                       |> List.filter (fun word -> word <> "") |> String.concat " "
        | _ -> "(no single theorem)" in
      check_eq "the coherence premise follows the written assumption" ~show:Fun.id
        "; ⊢ ∀(decided_a : Example.decided α) (total_a : Example.total α) y x. ¬Example.le y x ⇒ \
         Example.total.super_preorder = Example.decided.super_preorder ⇒ Example.strict x y @ I"
        (show "Example.strict_of_not_below");
      check_eq "at an instance the premise is discharged, and the statement has none" ~show:Fun.id
        "; ⊢ ∀(m : nat) (n : nat). ¬Example.le n m ⇒ Example.strict m n @ I"
        (show "Example.instance_use");
      let report = Statement_round_trip.check checked in
      check_eq "every statement reads back from its display" ~show:(String.concat "; ") [] report.failures);

  (* A constrained definition is the last thing a dictionary can be a
     parameter of, and the point of it is that nothing downstream can tell:
     the constant takes its dictionaries exactly as a method does, so a use
     writes none and a printed term shows none. *)
  run "a definition may take a class context, and then behaves as a method does" (fun () ->
      let checked = check_document (classes {|
data bag α = Empty | More α (bag α)

/// A bound on every element, by the order the context supplies.  The
/// recursive call takes the same dictionary, so recursion is monomorphic
/// in it.
fun member : preorder α ⇒ α → bag α → prop where
  member x Empty = ⊥ |
  member x (More h t) = (le x h ∨ member x t)

/// Used at a type with an instance, writing no dictionary anywhere.
lemma (at grade I) member_nat:
  shows member (m : nat) (More m Empty)
by (simp add: member.simps; iprover only: preorder.refl)|}) |> success in
      let show theorem =
        Printer.string_of_thm (Printer.options (Theory.syntax checked.theory)) theorem
        |> String.split_on_char '\n' |> List.concat_map (String.split_on_char ' ')
        |> List.filter (fun word -> word <> "") |> String.concat " " in
      let fact name = (Theory.fact checked.theory (Ident.of_string name)).theorems in
      check "the context becomes a leading argument of the declared constant"
        (Kernel.type_equal (Kernel.constant_type (Theory.signature checked.theory) "Example.member")
           (Syntax.make_function_type
             (Kernel.make_type (Theory.signature checked.theory) ("Example.preorder", [Kernel.make_type_variable "α"]),
              Syntax.make_function_type (Kernel.make_type_variable "α",
                Syntax.make_function_type (Kernel.make_type (Theory.signature checked.theory)
                                    ("Example.bag", [Kernel.make_type_variable "α"]), Kernel.prop_type)))));
      check "the equations print with the dictionary suppressed, recursive call included"
        (match fact "Example.member.simps" with
         | [theorem] -> show theorem =
             "; ⊢ (∀(preorder_a : Example.preorder α) x. Example.member x Example.Empty ⇔ ⊥) ∧ \
              (∀(preorder_a : Example.preorder α) x h t. Example.member x (Example.More h t) \
              ⇔ Example.le x h ∨ Example.member x t) @ I"
         | _ -> false);
      check "a use at a type with an instance needs no dictionary written"
        (fact "Example.member_nat" <> []));

  (* A relation's dictionaries are parameters it never writes, as a
     constrained definition's are: its rules, cases and induction quantify
     them, and a class-generic proof meets none of them. *)
  run "an inductive relation may take a class context" (fun () ->
      let checked = check_document (classes {|
/// What a preorder reaches upwards in finitely many steps.
inductive reaches : preorder α ⇒ α → α → prop where
  reaches x x |
  reaches x y ∧ le y z ⇒ reaches x z

/// Everything reached lies above where it started.
lemma (at grade I) reaches_le:
  fixes α : {preorder}
  shows ∀a b : α. reaches a b ⇒ le a b
by (induct rule: reaches.induct) (auto intro: preorder.refl preorder.trans)

/// One step up from a reached element is reached.
lemma (at grade I) reaches_step:
  fixes α : {preorder}
    and a b c : α
  assumes reaches a b
      and le b c
  shows reaches a c
by (rule reaches.intros(2)) (auto intro: assms)

/// Used at a type with an instance, writing no dictionary anywhere.
lemma (at grade I) reaches_nat:
  shows reaches (m : nat) m
by (rule reaches.intros(1))

/// What a relation relates, under two constraints at two variables.
coinductive related (relate : α → β → prop) : (preorder α, preorder β) ⇒ α → β → prop where
  relate x y ∧ le x x ∧ le y y ∧ related x y ⇒ related x y

/// Coinduction from the relation itself.
lemma (at grade I) related_intro:
  fixes α : {preorder}
    and β : {preorder}
    and relate : α → β → prop
    and a : α
    and b : β
  assumes relate a b
  shows related relate a b
proof (coinduct (λ(x : α) (y : β). relate x y) using related.coinduct[of relate])
  case initial
  show ?case
    by (rule assms)
next
  case (preservation x y)
  show ?case
    by (auto intro: preorder.refl)
qed|}) |> success in
      let signature = Theory.signature checked.theory in
      let preorder ty = Kernel.make_type signature ("Example.preorder", [ty]) in
      let alpha = Kernel.make_type_variable "α" and beta = Kernel.make_type_variable "β" in
      let relation domain range = Syntax.make_function_type (domain, Syntax.make_function_type (range, Kernel.prop_type)) in
      check "the context leads the arguments of the declared constant"
        (Kernel.type_equal (Kernel.constant_type signature "Example.reaches")
           (Syntax.make_function_type (preorder alpha, relation alpha alpha)));
      check "each constraint of a group leads the written parameters, in order"
        (Kernel.type_equal (Kernel.constant_type signature "Example.related")
           (Syntax.make_function_type (preorder alpha, Syntax.make_function_type (preorder beta,
              Syntax.make_function_type (relation alpha beta, relation alpha beta)))));
      let show theorem =
        Printer.string_of_thm (Printer.options (Theory.syntax checked.theory)) theorem
        |> String.split_on_char '\n' |> List.concat_map (String.split_on_char ' ')
        |> List.filter (fun word -> word <> "") |> String.concat " " in
      let fact name = (Theory.fact checked.theory (Ident.of_string name)).theorems in
      check_eq "the rules print with the dictionary suppressed" ~show:(String.concat "\n")
        ["; ⊢ ∀(preorder_a : Example.preorder α) x. Example.reaches x x @ I";
         "; ⊢ ∀(preorder_a : Example.preorder α) x y z. Example.reaches x y ∧ Example.le y z ⇒ Example.reaches x z @ I"]
        (List.map show (fact "Example.reaches.intros"));
      check "the relations, their principles and the proofs through them stay constructive"
        (List.for_all (fun theorem -> Kernel.grade theorem = World.intuitionistic)
           (List.concat_map fact ["Example.reaches.intros"; "Example.reaches.cases"; "Example.reaches.induct";
                                  "Example.related.coinduct"; "Example.reaches_le"; "Example.reaches_step";
                                  "Example.reaches_nat"; "Example.related_intro"])));

  run "grade bounds name worlds" (fun () ->
      let document body = "theory Example where " ^ body ^ "\n" in
      let accepted = success (check_document (document "lemma (at grade C) uses: shows ∀p : prop. p ∨ ¬p by blast")) in
      let shown = World_name.name (Kernel.grade (List.hd (Theory.fact accepted.theory (Ident.of_string "Example.uses")).theorems)) in
      check_eq "the proof's grade is the bound's world" ~show:Fun.id "C" shown;
      let parsed = parse (document ("lemma (at grade " ^ shown ^ ") again: shows ⊤ by truth")) in
      check "the printed grade reads back as a bound" (match List.rev parsed.commands with
          | {node = Theory_syntax.Lemma {bound = Some {world; _}; _}; _} :: _ -> world = World.classical
          | _ -> false);
      let rejected body expected = match check_document (document body) with
        | Ok _ -> check (expected ^ " (accepted)") false
        | Error (diagnostic : Diagnostic.t) -> check_eq expected ~show:Fun.id expected diagnostic.message in
      rejected "lemma (at grade I + frobnicate x) bad: shows ⊤ by truth" "unknown grade world I+frobnicatex";
      rejected "lemma (at grade axiom a) bad: shows ⊤ by truth" "unknown grade world axioma");

  run "documentation documents what its command declared" (fun () ->
      let checked = success (check_document {|/// Flags and their complements; see [`invert`].
theory Example where

/// A finite datatype.
data flag = Off | On

/// Complement the flag, so that [`inverse`] holds.
fun invert : flag → flag where
  invert Off = On |
  invert On = Off

/// Complementing twice restores the flag.
lemma inverse: shows invert (invert f) = f by (cases f) (simp add: invert.simps)

/// Holds whenever $p$ does.
locale Holding = fixes p : prop assumes holds: p where
  /// Again, $p$.
  lemma again: shows p by (exact holds)
end

/// Truth holds.
interpretation Here: Holding (⊤) by truth
|}) in
      let theory = checked.theory in
      let text kind name = Option.map (fun documentation -> Documentation.text (Documentation.source documentation))
          (Theory.documentation theory {kind; name = Ident.of_string name}) in
      let show = Option.value ~default:"(none)" in
      check_eq "the datatype" ~show (Some "A finite datatype.") (text Type "Example.flag");
      check_eq "its constructors" ~show (Some "A finite datatype.") (text Constant "Example.On");
      check_eq "its generated facts" ~show (Some "A finite datatype.") (text Fact "Example.flag.cases");
      check_eq "a function" ~show (Some "Complement the flag, so that [`inverse`] holds.") (text Constant "Example.invert");
      check_eq "its equations" ~show (text Constant "Example.invert") (text Fact "Example.invert.simps");
      check_eq "a lemma" ~show (Some "Complementing twice restores the flag.") (text Fact "Example.inverse");
      check_eq "a locale" ~show (Some "Holds whenever $p$ does.") (text Locale "Example.Holding");
      check_eq "an interpretation" ~show (Some "Truth holds.") (text Interpretation "Example.Here");
      check_eq "a transported fact keeps its source's documentation" ~show (Some "Again, $p$.")
        (text Fact "Example.Here.again");
      check_eq "the theory" ~show (Some "Flags and their complements; see [`invert`].") (text Theory "Example");
      let reference = List.hd (Documentation.references (Option.get (Theory.documentation theory
          {kind = Constant; name = Ident.of_string "Example.invert"}))) in
      check "a reference may refer ahead"
        (reference.target = Some {kind = Fact; name = Ident.of_string "Example.inverse"});
      check "a fact is found through the declaration its first component names"
        (List.map (fun (entity : Documentation.entity) -> Ident.to_string entity.name)
           (Theory.resolve_entities (Theory.with_scope theory (Namespace.enter (Ident.of_string "Example") Namespace.empty))
              (Some Fact) (Ident.of_string "flag.cases"))
         = ["Example.flag.cases"]);
      check "the theory's references resolve in the scope its commands leave"
        ((List.hd (Documentation.references (Option.get (Theory.documentation theory
            {kind = Theory; name = Ident.of_string "Example"})))).target
         = Some {kind = Constant; name = Ident.of_string "Example.invert"}));

  run "the theory's documentation names the lemmas of its locales as they were written" (fun () ->
      let checked = success (check_document {|/// See [`again`], [`Holding.again`] and [`missing`].
theory Example where

/// Holds whenever $p$ does.
locale Holding = fixes p : prop assumes holds: p where
  /// Again, $p$.
  lemma again: shows p by (exact holds)
end
|}) in
      let documentation = Option.get (Theory.documentation checked.theory
          {kind = Theory; name = Ident.of_string "Example"}) in
      check_eq "targets" ~show:(String.concat ", ")
        ["Example.Holding.again"; "Example.Holding.again"; "(none)"]
        (List.map (fun (reference : Documentation.reference) ->
             match reference.target with
             | Some entity -> Ident.to_string entity.name
             | None -> "(none)") (Documentation.references documentation));
      check_eq "only the missing name warns" ~show:(String.concat ", ") ["`missing`"]
        (List.map (fun (warning : Diagnostic.t) -> Source.slice warning.primary) checked.warnings));

  run "parser reports every declared member with its name range" (fun () ->
      let samples = [
        "data choice = Left | Right", ["Left"; "Right"];
        "codata chain α where head : α, tail : chain α", ["head"; "tail"];
        "structure point α = x : α, y : α", ["x"; "y"];
        "class pointed α where base : α satisfying refl_base: base = base, again: base = base",
          ["base"; "refl_base"; "again"]] in
      List.iter (fun (text, expected) ->
          let source = Source.make ~uri:"file:///Member.grd" ~version:0 text in
          let members = ref [] in
          ignore (success (Parser.parse_command_range (Theory.syntax base)
            ~on_members:(fun found -> members := found) (Source.whole source)));
          check_eq ("member ranges: " ^ text) ~show:(String.concat ", ") expected
            (List.map (fun (member : Parser.member) -> Source.slice member.range) !members);
          check ("members are undocumented: " ^ text)
            (List.for_all (fun (member : Parser.member) -> Option.is_none member.documentation) !members)) samples);

  run "constructors, fields, methods and laws take their own documentation" (fun () ->
      let checked = success (check_document {|theory Example where
/// Three settings.
data setting
  /// Nothing at all.
  = Off
  /// Something.
  | On
  | /// Everything.
    Full

/// A point.
structure point α =
  /// Across.
  x : α,
  y : α

/// A class of pointed types.
class pointed α where
  /// The point.
  base : α,
  /// Another point.
  other : α
satisfying
  /// Itself.
  refl_base: base = base,
  again: base = base
|}) in
      let text kind name = Option.map (fun documentation -> Documentation.text (Documentation.source documentation))
          (Theory.documentation checked.theory {kind; name = Ident.of_string name}) in
      let show = Option.value ~default:"(none)" in
      check_eq "a constructor before its bar" ~show (Some "Something.") (text Constant "Example.On");
      check_eq "the first constructor" ~show (Some "Nothing at all.") (text Constant "Example.Off");
      check_eq "a constructor after its bar" ~show (Some "Everything.") (text Constant "Example.Full");
      check_eq "the type keeps the command's" ~show (Some "Three settings.") (text Type "Example.setting");
      check_eq "a field" ~show (Some "Across.") (text Constant "Example.x");
      check_eq "an undocumented field has the command's" ~show (Some "A point.") (text Constant "Example.y");
      check_eq "a method" ~show (Some "The point.") (text Constant "Example.base");
      check_eq "a method after a comma" ~show (Some "Another point.") (text Constant "Example.other");
      check_eq "a law" ~show (Some "Itself.") (text Fact "Example.pointed.refl_base");
      check_eq "an undocumented law has the command's" ~show (Some "A class of pointed types.")
        (text Fact "Example.pointed.again");
      List.iter (fun (label, text, stray) ->
          match check_document ("theory Example where\n" ^ text ^ "\n") with
          | Ok _ -> check ("rejected: " ^ label) false
          | Error diagnostic -> check_eq label ~show:Fun.id stray (Source.slice diagnostic.primary))
        ["before a field's type", "data box = Box\n  /// Stray.\n  bool", "/// Stray.";
         "in a function's equations", "fun f : bool → bool where\n  /// Stray.\n  f x = x", "/// Stray.";
         "in a lemma's statement", "lemma l:\n  /// Stray.\n  shows ⊤ by truth", "/// Stray.";
         "in a relation's rules", "inductive r : bool → prop where\n  /// Stray.\n  r x", "/// Stray."]);

  run "a later member of a group declared together takes its own documentation" (fun () ->
      let checked = success (check_document {|theory Example where
/// A rose tree.
data tree α = Node α (forest α)
/// Its children.
and forest α = Empty | Grow (tree α) (forest α)

/// Mirrors a tree.
fun mirror : tree α → tree α
/// Mirrors a forest.
and mirror_forest : forest α → forest α where
  mirror (Node a f) = Node a (mirror_forest f)
| mirror_forest Empty = Empty
| mirror_forest (Grow t f) = Grow (mirror t) (mirror_forest f)

/// Even, inductively.
inductive even : nat → prop and
  /// Odd, inductively.
  odd : nat → prop where
  even Zero | odd n ⇒ even (Suc n) | even n ⇒ odd (Suc n)

/// Forever.
coinductive steady : nat → prop
/// Forever again.
and resteady : nat → prop where
  resteady n ⇒ steady n | steady n ⇒ resteady n
|}) in
      let text kind name = Option.map (fun documentation -> Documentation.text (Documentation.source documentation))
          (Theory.documentation checked.theory {kind; name = Ident.of_string name}) in
      let show = Option.value ~default:"(none)" in
      check_eq "the first type keeps the command's" ~show (Some "A rose tree.") (text Type "Example.tree");
      check_eq "a later type before its and" ~show (Some "Its children.") (text Type "Example.forest");
      check_eq "the first function keeps the command's" ~show (Some "Mirrors a tree.") (text Constant "Example.mirror");
      check_eq "a later function" ~show (Some "Mirrors a forest.") (text Constant "Example.mirror_forest");
      check_eq "a later relation after its and" ~show (Some "Odd, inductively.") (text Constant "Example.odd");
      check_eq "the first relation keeps the command's" ~show (Some "Even, inductively.") (text Constant "Example.even");
      check_eq "a later coinductive relation" ~show (Some "Forever again.") (text Constant "Example.resteady");
      check_eq "the first coinductive relation keeps the command's" ~show (Some "Forever.") (text Constant "Example.steady"));

  run "theorem, proposition, corollary and example are lemmas that rank their results" (fun () ->
      let checked = success (check_document {|theory Example where
theorem main: shows ⊤ by truth
proposition (at grade I) substantive: shows ⊤ by truth
corollary consequence: shows ⊤ by (exact main)
example illustration: shows ⊤ by truth
lemma auxiliary: shows ⊤ by truth
|}) in
      let roles = List.filter_map (fun (command : Theory_syntax.command) -> match command.node with
          | Lemma lemma -> Some (Theory_syntax.role_name lemma.role, Ident.to_string lemma.name) | _ -> None)
          checked.document.commands in
      check_eq "roles" ~show:(fun roles -> String.concat ", " (List.map (fun (role, name) -> role ^ " " ^ name) roles))
        ["theorem", "main"; "proposition", "substantive"; "corollary", "consequence"; "example", "illustration"; "lemma", "auxiliary"]
        roles;
      List.iter (fun (keyword, name) ->
          check_eq ("the fact records " ^ keyword) ~show:(Option.value ~default:"(none)") (Some keyword)
            (Theory.keyword checked.theory {kind = Fact; name = Ident.of_string ("Example." ^ name)})) roles;
      check "each keyword is reserved" (List.for_all (fun keyword -> List.mem keyword Keywords.reserved)
                                          ["theorem"; "proposition"; "corollary"; "example"]);
      check "a statement keyword ends the command before it"
        (Result.is_ok (check_document "theory Example where data flag = Off | On theorem t: shows Off = Off by refl "));
      match check_document "theory Example where theorem missing: shows ⊤ " with
      | Error diagnostic -> check_eq "errors name the keyword" ~show:Fun.id "a theorem requires by or proof" diagnostic.message
      | Ok _ -> check "a theorem needs a proof" false);

  run "documentation that documents nothing fails its command" (fun () ->
      List.iter (fun command ->
          match check_document ("theory Example where\nnamespace Inner where\nend\ndata flag = Off | On\n/// Stray.\n" ^ command ^ "\n") with
          | Ok _ -> check ("rejected before " ^ command) false
          | Error diagnostic ->
              check_eq ("code before " ^ command) ~show:Fun.id "documentation.unattached" (Diagnostic.code_name diagnostic.code);
              check_eq ("range before " ^ command) ~show:Fun.id "/// Stray." (Source.slice diagnostic.primary))
        ["open Example"; "declare flag.cases [simp]"; "namespace Other where\nend";
         "notepad proof\n  have ⊤ by truth\nqed"; "import Example.Inner as F"];
      check "a heading's documentation is narrative"
        (Result.is_ok (check_document "theory Example where\n/// Why flags.\nsection Flags\ndata flag = Off | On\n")));

  run "a malformed diagram in documentation fails where it is written" (fun () ->
      let fence = "```" in
      (match check_document ("theory Example where\n/// Flags.\n///\n/// " ^ fence ^ "tikz\n/// \\draw (0,0) -- (1,1);\n/// "
                             ^ fence ^ "\ndata flag = Off | On\n") with
       | Ok _ -> check "a picture outside its environment is rejected" false
       | Error diagnostic ->
           check_eq "code" ~show:Fun.id "documentation.diagram" (Diagnostic.code_name diagnostic.code);
           check "the range is the block" (String.starts_with ~prefix:fence (Source.slice diagnostic.primary)));
      (match check_document ("/// Flags.\n///\n/// " ^ fence ^ "mermaid\n/// graph XY\n/// a --> b\n/// " ^ fence
                             ^ "\ntheory Example where\ndata flag = Off | On\n") with
       | Ok _ -> check "the theory's own documentation is validated" false
       | Error diagnostic -> check_eq "theory code" ~show:Fun.id "documentation.diagram" (Diagnostic.code_name diagnostic.code));
      check "a well-formed diagram is accepted"
        (Result.is_ok (check_document ("theory Example where\n/// Flags.\n///\n/// " ^ fence
                                       ^ "mermaid Two states\n/// graph LR\n///   Off --> On\n/// " ^ fence
                                       ^ "\ndata flag = Off | On\n"))));

  run "references that name nothing warn at their label" (fun () ->
      let checked = success (check_document
          "theory Example where\ndata flag = Off | On\n/// Unlike\n/// [`missing`], see [`Off`].\ndef f : flag → flag where\n  f x = x\n") in
      match List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results with
      | [warning] ->
          check_eq "code" ~show:Fun.id "documentation.link" (Diagnostic.code_name warning.code);
          check_eq "label" ~show:Fun.id "`missing`" (Source.slice warning.primary);
          check "line" ((Source.position warning.primary.source warning.primary.start).line = 3)
      | warnings -> check_eq "one warning" ~show:string_of_int 1 (List.length warnings));

  run "a datatype without a first value is rejected" (fun () ->
      match check_document "theory Example where\ndata stream α = Cons α (stream α)\n" with
      | Ok _ -> check "an empty datatype must not be declared" false
      | Error diagnostic ->
          check "the error explains the missing finite value"
            (String.starts_with ~prefix:"data: Example.stream has no finite constructor-generated value" diagnostic.message));

  run "documentation is imported, relocated and rechecked with its command" (fun () ->
      let written doc = "theory Example where\n/// " ^ doc ^ "\ndata flag = Off | On\nlemma off: shows Off = Off by refl\n" in
      let text = written "A flag." in
      let source version text = Source.make ~uri:"file:///Example.grd" ~version text in
      let document = parse_theory (source 1 text) |> success in
      let initial = Theory.import ~name:document.name base [] in
      let previous = Theory_document.check initial document |> success in
      let entity = {Documentation.kind = Type; name = Ident.of_string "Example.flag"} in
      let span theory = Documentation.span (Documentation.source (Option.get (Theory.documentation theory entity))) in
      let moved = parse_theory (source 2 ("\n\n" ^ text)) |> success in
      let current = Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous} initial moved |> success in
      check "an unchanged prefix is reused" (current.reused = List.length moved.commands);
      check_eq "its documentation is relocated" ~show:string_of_int ((span previous.theory).start + 2)
        (span current.theory).start;
      let edited = parse_theory (source 3 (written "A boolean flag.")) |> success in
      let rechecked = Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous} initial edited |> success in
      check "editing only the documentation rechecks its command" (rechecked.reused = 0);
      let importer = Theory.import ~name:(Theory_name.of_string "Importer") base [current.theory] in
      check "an importer sees the documentation"
        (Option.map (fun documentation -> Documentation.text (Documentation.source documentation))
           (Theory.documentation importer entity) = Some "A flag."));

  run "notation origins are relocated with a reused prefix" (fun () ->
      let text = "theory Example where\nnotation both : x:10 \"⊞\" y:11 at 10 = x ∧ y\n\
                  bundle Pretty where notation pretty : \"⊠\" x:0 at 5 = ¬x end\n" in
      let source version text = Source.make ~uri:"file:///Example.grd" ~version text in
      let document = parse_theory (source 1 text) |> success in
      let initial = Theory.import ~name:document.name base [] in
      let previous = Theory_document.check initial document |> success in
      let moved_source = source 2 ("\n" ^ text) in
      let moved = parse_theory moved_source |> success in
      let current = Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous} initial moved |> success in
      check "an unchanged prefix is reused" (current.reused = List.length document.commands);
      let origin theory suffix = List.find_map (fun (notation : Mixfix.t) ->
          if Ident.basename notation.name = suffix then notation.origin else None)
          (Notation.mixfixes (Theory.syntax theory).notation) |> Option.get in
      let line (range : Source.range) = (Source.position range.source range.start).line in
      let declared = origin current.theory "both" in
      check "a declared notation's origin is in the edited source" (declared.source == moved_source);
      check_eq "a declared notation's origin follows its command" ~show:string_of_int
        (line (origin previous.theory "both") + 1) (line declared);
      check_eq "the origin still spans its command" ~show:Fun.id
        (Source.slice (origin previous.theory "both")) (Source.slice declared);
      let bundled = List.hd (Option.get (Theory.find_bundle current.theory (Ident.of_string "Example.Pretty"))).bundle_origins in
      check "a bundle's origin is in the edited source" (bundled.source == moved_source);
      check_eq "a bundle's origin follows its command" ~show:string_of_int 3 (line bundled));

  run "notation declarations are rejected where they are wrong" (fun () ->
      let rejected text = match check_document ("theory Bad where " ^ text ^ " ") with
        | Error diagnostic -> diagnostic
        | Ok _ -> failwith ("accepted: " ^ text) in
      let located name text ~message ~at =
        let diagnostic = rejected text in
        check_eq (name ^ ": message") ~show:Fun.id message diagnostic.message;
        check_eq (name ^ ": location") ~show:Fun.id at (Source.slice diagnostic.primary) in
      located "a missing precedence" {|notation bad : "⊞" x:0|}
        ~message:"expected at" ~at:"";
      located "an invalid declaration precedence" {|notation bad : "⊞" x:0 at 1000 = x|}
        ~message:"precedence must be 0..999 or 1001 (an atom)" ~at:"1000";
      located "an unused slot" {|notation bad : "⊞" x:0 "⊟" y:0 at 5 = x|}
        ~message:"notation Bad.bad: unused slot y" ~at:"y:0";
      located "an unknown constant in the expansion" {|notation bad : "⊞" x:0 at 5 = missing x|}
        ~message:"unknown constant, fixed parameter or slot missing" ~at:"missing";
      let diagnostic = rejected {|notation bad : "⊞" x:0 at 5 = x ∧|} in
      check_eq "an expansion that does not read" ~show:Fun.id "the expansion does not read" diagnostic.message;
      check_eq "is located at the expansion" ~show:Fun.id "x ∧" (Source.slice diagnostic.primary);
      check "with the grammar's diagnostic as its cause, not in its message"
        (match diagnostic.causes with
         | [cause] -> cause.code = Diagnostic.Parse_expected && Source.slice cause.primary = "" && diagnostic.details = []
         | _ -> false));

  run "prepared instance proofs retain their actual local definitions" (fun () ->
      let document = parse {|theory Example where
class pointed α where point : α
instance pointed prop where
  /// The local proposition.
  def point : prop where point = ⊤
by truth
|} in
      let initial = Theory.import ~name:document.name base [] in
      let class_, instance = match document.commands with [class_; instance] -> class_, instance | _ -> assert false in
      let initial = (success (Theory_document.execute initial class_)).theory in
      let prepared = success (Theory_document.prepare initial instance) in
      let continuation = Theory_document.continuation prepared in
      let proof = match instance.node with Instance instance -> instance.proof | _ -> assert false in
      let completed = success (Proof_check.prove (Proof_check.language continuation) (Theory_document.obligation prepared) proof) in
      let result = success (Theory_document.finalise prepared completed.theorem) in
      let name = "Example.pointed_prop.point" in
      check "finalisation preserves the exact constant identity"
        (Kernel.constant_symbol (Theory.signature result.theory) name =
         Kernel.constant_symbol (Theory.signature (Proof_check.language continuation)) name);
      check "preparation did not publish local declarations"
        (not (List.mem_assoc name (Kernel.constants (Theory.signature initial)))));
  run "an invalid local implementation fails before publication" (fun () ->
      (* The constants of the instance, published only when it is checked. *)
      let instance body =
        let document = parse ("theory Example where class point α where value : α instance point prop where " ^ body) in
        let at_failure = ref None in
        let outcome = Theory_document.check ~options:{Theory_document.default_check_options with
                                                      on_failure = Some (fun prefix -> at_failure := Some prefix.theory)}
            (Theory.import ~name:document.name base []) document in
        let declared theory = List.filter (fun (name, _) -> String.starts_with ~prefix:"Example.point_prop." name)
            (Kernel.constants (Theory.signature theory)) <> [] in
        match outcome, !at_failure with
        | Ok checked, _ -> Ok (declared checked.theory)
        | Error diagnostic, Some theory -> Error (diagnostic, declared theory)
        | Error diagnostic, None -> Error (diagnostic, true) in
      check "a sound implementation publishes the instance"
        (instance "def value : prop where value = ⊤ by truth" = Ok true);
      List.iter (fun (body, expected) ->
          match instance body with
          | Ok _ -> check ("the bad implementation " ^ body ^ " is rejected") false
          | Error (diagnostic, published) ->
              check ("the bad implementation " ^ body ^ " is refused as such")
                (diagnostic.code = Diagnostic.Declaration_failed && contains diagnostic.message expected);
              check ("nothing of the instance " ^ body ^ " is published") (not published))
        ["def value : Data.Boolean.Basic.bool where value = Data.Boolean.Basic.True by truth", "cannot unify Data.Boolean.Basic.bool with prop";
         "def helper : prop where helper = ⊤ by truth", "nothing is defined for value";
         "def value : prop where value = value by truth", "a recursive definition needs a constructor pattern"]);
  run "square brackets in notation need not pair" (fun () ->
      let intervals = {|theory Intervals where
data list α = Nil | Cons α (list α)
notation literals : "[" elements:0 separated by ";" "]" at 1001 = fold Cons Nil elements
def closed_interval : α → α → α → prop where closed_interval a b x = (a = x ∨ b = x)
def open_interval : α → α → α → prop where open_interval a b x = (a = x ∧ b = x)
def right_open_interval : α → α → α → prop where right_open_interval a b x = (a = x)
def left_open_interval : α → α → α → prop where left_open_interval a b x = (b = x)
notation member : x:51 "∈" s:51 at 50 = s x
notation closed_interval_new : "[" a:0 "," b:0 "]" at 1001 = closed_interval a b
notation open_interval_new : "]" a:0 "," b:0 "[" at 1001 = open_interval a b
notation right_open_interval_new : "[" a:0 "," b:0 "[" at 1001 = right_open_interval a b
notation left_open_interval_new : "]" a:0 "," b:0 "]" at 1001 = left_open_interval a b
lemma open_reads: fixes a b x : α shows x ∈ ]a, b[ ⇔ a = x ∧ b = x by (simp add: open_interval.def)
lemma right_open_reads: fixes a b x : α shows x ∈ [a, b[ ⇔ a = x by (simp add: right_open_interval.def)
section Half-open intervals
lemma left_open_reads [simp]: fixes a b x : α shows x ∈ ]a, b] ⇔ b = x by (simp add: left_open_interval.def)
lemma closed_reads: fixes a b x : α shows x ∈ [a, b] ⇔ a = x ∨ b = x by (simp add: closed_interval.def)
lemma all_four:
  fixes a b x : α
  assumes left: x ∈ [a, b[ and right: x ∈ ]a, b]
  shows x ∈ ]a, b[ ∧ x ∈ [a, b]
proof -
  have both: x ∈ ]a, b[ ∧ (a = x ∨ b = x)
    using left right by (simp add: right_open_reads open_reads)
  show x ∈ ]a, b[ ∧ x ∈ [a, b]
    using both closed_reads[where a = a and x = x] open_reads[of a b (x : α)] by simp
qed
lemma membership: fixes s : α → prop and x y : α shows x = y ⇒ x ∈ s ⇒ y ∈ s by auto
lemma instantiated: fixes a b x y : α shows x = y ⇒ x ∈ ]a, b[ ⇒ y ∈ ]a, b[
  by (rule membership[where s = (]a, b[)])
lemma beside_lists: fixes a b : α shows a ∈ [a, b] ∧ [a; b] = Cons a [b] ∧ [[a, b[; ]a, b]] = Cons [a, b[ [ ]a, b] ]
  using closed_reads[of a b a] by simp
lemma (at grade C) decided: fixes a b x : α shows x ∈ [a, b[ ∨ ¬(x ∈ [a, b[) by (cases x ∈ [a, b[) auto
|} in
      let checked = success (check_document intervals) in
      let statement name =
        let theorem = List.hd (Theory.fact checked.theory (Ident.of_string ("Intervals." ^ name))).theorems in
        Kernel.conclusion theorem in
      let syntax = Theory.syntax checked.theory and scope = Theory.scope checked.theory in
      let print term = Printer.string_of_term_in (Printer.options syntax) scope term in
      List.iter (fun (name, expected) ->
          let printed = print (statement name) in
          check_eq ("each interval prints as written: " ^ name) ~show:Fun.id expected printed;
          check ("and reads back: " ^ name) (Kernel.alpha_equal (statement name) (Theory.parse_term checked.theory printed)))
        ["open_reads", "∀a b x. x ∈ ]a, b[ ⇔ a = x ∧ b = x"; "right_open_reads", "∀a b x. x ∈ [a, b[ ⇔ a = x";
         "left_open_reads", "∀a b x. x ∈ ]a, b] ⇔ b = x"; "closed_reads", "∀a b x. x ∈ [a, b] ⇔ a = x ∨ b = x";
         "all_four", "∀a b x. x ∈ [a, b[ ⇒ x ∈ ]a, b] ⇒ x ∈ ]a, b[ ∧ x ∈ [a, b]";
         "instantiated", "∀a b x y. x = y ⇒ x ∈ ]a, b[ ⇒ y ∈ ]a, b[";
         "beside_lists", "∀a b. a ∈ [a, b] ∧ [a; b] = [a; b] ∧ [[a, b[; ]a, b]] = [[a, b[; ]a, b]]";
         "decided", "∀a b x. x ∈ [a, b[ ∨ ¬x ∈ [a, b["];
      check_eq "an unpaired square bracket neither joins nor splits commands" ~show:string_of_int 21
        (List.length (parse intervals).commands);
      let rejected text = match check_document text with
        | Error diagnostic -> diagnostic
        | Ok _ -> failwith ("accepted: " ^ text) in
      let located name text ~message ~at =
        let diagnostic = rejected text in
        check_eq (name ^ ": message") ~show:Fun.id message ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message);
        check_eq (name ^ ": location") ~show:Fun.id at (Source.slice diagnostic.primary) in
      located "an unclosed parenthesis still names its bracket"
        "theory Bad where lemma x: shows (p ∧ q\nlemma y: shows ⊤ by truth\n"
        ~message:"theory.syntax: unclosed “(”: expected “)”, found the end of the input" ~at:"(";
      located "as does an unopened one" "theory Bad where lemma x: shows p ∧ q) by auto\n"
        ~message:"theory.syntax: unexpected “)”" ~at:")";
      located "an unclosed list is reported by the term's parser"
        (intervals ^ "lemma bad: fixes a b : α shows [a; b = Nil by auto\n")
        ~message:"parse.expected: unclosed “[”: expected “]”, found the end of the input" ~at:"[";
      located "as is an unclosed interval"
        (intervals ^ "lemma bad: fixes a b x : α shows x ∈ ]a, b ∧ ⊤ by auto\n")
        ~message:"parse.expected: unclosed “]”: expected “[” or “]”, found the end of the input" ~at:"]";
      located "a notation pairs its parentheses" {|theory Bad where notation bad : "⟦" a:0 ")" at 1001 = a|}
        ~message:"notation.invalid: notation Bad.bad: unmatched ); a pattern pairs its parentheses and braces" ~at:{|")"|};
      located "and its braces" {|theory Bad where notation bad : "{" a:0 "⟧" at 1001 = a|}
        ~message:"notation.invalid: notation Bad.bad: expected }; a pattern pairs its parentheses and braces" ~at:"bad";
      located "each spelled one way" {|theory Bad where notation bad : "(" | "⦇" a:0 ")" at 1001 = a|}
        ~message:"notation.invalid: notation Bad.bad: a parenthesis or brace has no other spelling" ~at:{|"(" | "⦇"|});
  run "a declaration that exhausts its budget is a located diagnostic" (fun () ->
      let text = "theory Example where\ndef origin : α → α where origin x = x\n\
                  bundle Rules where declare origin.def [simp] declare origin.def [simp] end\n" in
      let document = parse text in
      let initial = Theory.import ~name:document.name base [] in
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      (match Theory_document.check ~options:{Theory_document.default_check_options with control = Some control} initial document with
       | Error diagnostic ->
           check_eq "the exhausted bundle reports its own resource code" ~show:Fun.id
             "declaration.resource: search step budget exhausted" ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message);
           check "the failure is marked exhausted" diagnostic.exhausted;
           check "the failure is located at the bundle"
             ((Source.position diagnostic.primary.source diagnostic.primary.start).line = 2)
       | Ok _ -> check "the exhausted bundle is rejected" false);
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      check "cancellation still propagates"
        (match Theory_document.check ~options:{Theory_document.default_check_options with control = Some control} initial document with
         | _ -> false
         | exception Search_control.Cancelled -> true));
  run "a Latin type variable that resembles a type in scope is a warning" (fun () ->
      let stacks = "theory Example where\ndata stack α = Empty | Push α (stack α)\n" in
      let resembling body =
        let checked = success (check_document (stacks ^ body ^ "\n")) in
        List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
        |> List.filter (fun (warning : Diagnostic.t) -> warning.code = Diagnostic.Type_resembles_name) in
      (match resembling "lemma swapped: fixes s : stakc shows s = s by refl" with
       | [warning] ->
           check_eq "the warning names both spellings" ~show:Fun.id
             "\u{201C}stakc\u{201D} is read as a type variable; the type \u{201C}stack\u{201D} is in scope" warning.message;
           check_eq "it is located at the written name" ~show:Fun.id "stakc" (Source.slice warning.primary);
           check "it is a warning" (warning.severity = Diagnostic.Warning);
           check "its fix replaces the name with the type's"
             (match warning.suggestions with
              | [{edits = [{range; replacement = "stack"}]; _}] -> Source.slice range = "stakc"
              | _ -> false)
       | warnings -> check (Printf.sprintf "one warning, not %d" (List.length warnings)) false);
      check "it is reported once for each place it is written"
        (List.length (resembling "lemma twice: fixes s t : stakc shows s = t \u{21D2} t = s by auto") = 1);
      List.iter (fun (what, body) -> check what (resembling body = []))
        ["a Greek type variable", "lemma greek: fixes s : α shows s = s by refl";
         "a one-letter name", "lemma short: fixes s : a shows s = s by refl";
         "a two-letter name", "lemma short: fixes s : sk shows s = s by refl";
         "the type itself", "lemma exact: fixes s : stack α shows s = s by refl";
         "a name near no type", "lemma distant: fixes s : element shows s = s by refl"];
      rejected "applied to arguments, a near miss is an unknown constructor, not a variable"
        ~code:"elaboration.type" ~message:"unknown type constructor stakc"
        (check_document (stacks ^ "lemma applied: fixes s : stakc α shows s = s by refl\n"));
      check "a command the parser rejects reports no warning"
        (match check_document (stacks ^ "lemma broken: fixes s : stakc shows s = by refl\n") with
         | Error diagnostic -> diagnostic.severity = Diagnostic.Error
         | Ok _ -> false));

  run "a free variable that resembles a constant in scope is a warning" (fun () ->
      let colours = "theory Example where\ndata colour = Red | Green\ndef recolour : colour \u{2192} colour where recolour c = c\n" in
      let resembling body =
        let checked = success (check_document (colours ^ body ^ "\n")) in
        List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
        |> List.filter (fun (warning : Diagnostic.t) -> warning.code = Diagnostic.Term_resembles_constant) in
      (match resembling "lemma misspelt: shows recolur = recolur by (intro; refl)" with
       | [first; second] ->
           check_eq "the warning names both spellings" ~show:Fun.id
             "\u{201C}recolur\u{201D} is read as a free variable; the constant \u{201C}recolour\u{201D} is in scope" first.message;
           check_eq "it is located at the written name" ~show:Fun.id "recolur" (Source.slice first.primary);
           check "each place it is written is reported" (Source.compare_range first.primary second.primary <> 0);
           check "it is a warning, never a rejection" (first.severity = Diagnostic.Warning);
           check "its fix replaces the name with the constant's"
             (match first.suggestions with
              | [{edits = [{range; replacement = "recolour"}]; _}] -> Source.slice range = "recolur"
              | _ -> false)
       | warnings -> check (Printf.sprintf "two warnings, not %d" (List.length warnings)) false);
      List.iter (fun (what, body) -> check what (resembling body = []))
        ["a bound variable", "lemma bound: shows (\u{03BB}recolur. recolur) = (\u{03BB}recolur. recolur) by refl";
         "a fixed variable", "lemma fixed: fixes recolur : colour shows recolur = recolur by refl";
         "a two-letter name", "lemma short: shows rc = rc by (intro; refl)";
         "the constant itself", "lemma exact: shows recolour Red = recolour Red by refl";
         "a name near no constant", "lemma distant: shows element = element by (intro; refl)";
         (* Two edits make another word, however long the name. *)
         "a long name two edits away", "lemma two: shows recolr = recolr by (intro; refl)"];
      (* A single slip is a near miss at every length. *)
      List.iter (fun (what, name) ->
          check what (List.map (fun (warning : Diagnostic.t) -> Source.slice warning.primary)
                        (resembling (Printf.sprintf "lemma slip: shows %s = %s by (intro; refl)" name name))
                      = [name; name]))
        ["a substituted letter in a long name", "recolohr";
         "a transposition in a long name", "recoluor"]);

  run "a name that spells a field selector is said to be the selector and no variable" (fun () ->
      (* A selector is a constant in scope, so a lemma that uses its name
         without declaring a variable reads the function, and the clash was
         reported only as a type mismatch. A [fixes] declaration gives the
         name to a variable, as it does for any constant. *)
      let structure = "structure setting = Setting\n  /// The step.\n  rate : bool,\n  /// The stabiliser.\n  epsilon : bool\n" in
      let lemma fixes = Printf.sprintf "theory Example where\nopen import Data.Boolean.Basic\n%s\nlemma stated:\n%s  assumes epsilon = True\n    shows epsilon = True\n\
                                        using assms\nby simp\n" structure fixes in
      (match check_document (lemma "") with
       | Ok _ -> check "an undeclared epsilon is read as the selector" false
       | Error diagnostic ->
           check_eq "the failure is the mismatch of the function with a Boolean" ~show:Fun.id "elaboration.application"
             (Diagnostic.code_name diagnostic.code);
           check ("the selector is named: " ^ diagnostic.message)
             (contains diagnostic.message "\u{201C}epsilon\u{201D} is the field selector \u{201C}Example.epsilon\u{201D} of \
                                           \u{201C}Example.setting\u{201D}, a function in scope, and not a variable"));
      check_ok "a declared variable shadows the selector" (check_document (lemma "  fixes epsilon : bool\n")));
  run "a word of a failed text that is no name adds no clause to its diagnostic" (fun () ->
      (* [x.1] has a component that is no name, so reading it refuses; the
         note leaves it to the diagnostic that reports it, and reads the
         text's other words. *)
      check_eq "no clause for a word that is no name" ~show:Fun.id "" (Theory.hidden_constant_note base "x.1 = x.1");
      check_eq "nor for a constant in scope" ~show:Fun.id "" (Theory.hidden_constant_note base "x.1 = True"));
  run "a variable named as a constant no import makes visible is a warning naming its theory" (fun () ->
      (* [Lib] declares the constants; [Between] imports it, so that [Lib]
         is in the ancestry of a theory importing [Between] but no import
         makes it visible there. *)
      let checked imports text =
        let document = parse_theory (Source.make ~uri:"file:///Theory.grd" ~version:1 text) |> success in
        Theory_document.check (Theory.import ~name:document.name base imports) document in
      let lib = (success (checked [] "theory Lib where\n\
          def beacon : prop \u{2192} prop where beacon p = p\n\
          def marker : α \u{2192} prop where marker x = \u{22A4}\n\
          def polymorphic : α \u{2192} α where polymorphic x = x\n\
          class pointed α where point : α\n\
          def constrained : pointed α \u{21D2} α \u{2192} α where constrained x = x\n\
          def chosen : pointed α \u{21D2} α where chosen = point\n\
          notation flipped : prefix \"flipb\" at 5 = beacon\n\
          data phase = Waxing | Waning\n")).theory in
      let between = Theory.import ~name:(Theory_name.of_string "Between") base [lib] in
      let warnings imports body =
        let result = success (checked imports ("theory Root where\n" ^ body ^ "\n")) in
        List.concat_map (fun (result : Theory_document.result) -> result.warnings) result.results
        |> List.filter (fun (warning : Diagnostic.t) -> warning.code = Diagnostic.Term_hidden_constant) in
      let expected = "\u{201C}beacon\u{201D} is bound as a variable here; Lib declares a constant \u{201C}beacon\u{201D}: \
                      import it to use the constant" in
      (* A proof's local claim that generalises such a name is refused
         before its proof runs. *)
      let refused imports body = match checked imports ("theory Root where\n" ^ body ^ "\n") with
        | Ok _ -> None
        | Error (diagnostic : Diagnostic.t) when diagnostic.code = Diagnostic.Term_hidden_constant -> Some diagnostic
        | Error (diagnostic : Diagnostic.t) -> failwith (Diagnostic.code_name diagnostic.code ^ ": " ^ diagnostic.message) in
      let local_refusal = expected ^ "; a local claim may not generalise a name so read: declare a variable meant to \
                                      share the name in the claim's for clause" in
      (match warnings [between] "lemma stated: shows beacon \u{22A4} = beacon \u{22A4} by auto" with
       | [warning] ->
           check_eq "a statement's warning names the declaring theory" ~show:Fun.id expected warning.message;
           check_eq "it is located where the name is first written" ~show:Fun.id "beacon" (Source.slice warning.primary);
           check "it is a warning, never a rejection" (warning.severity = Diagnostic.Warning)
       | warnings -> check (Printf.sprintf "one statement warning, not %d" (List.length warnings)) false);
      (* Research prepares a statement without checking its proof, and
         reports the same warning with the obligation. *)
      let document = parse_theory (Source.make ~uri:"file:///Root.grd" ~version:1
          "theory Root where\nlemma stated: shows beacon \u{22A4} = beacon \u{22A4} by auto\n") |> success in
      (match document.commands with
       | [command] ->
           let prepared = success (Theory_document.prepare (Theory.import ~name:document.name base [between]) command) in
           check_eq "a prepared statement carries the warning" ~show:(String.concat "; ") [expected]
             (List.map (fun (warning : Diagnostic.t) -> warning.message) (Theory_document.warnings prepared))
       | _ -> check "one command" false);
      (match refused [between] "lemma local: shows \u{22A4}\nproof -\n  have beacon \u{22A4} = beacon \u{22A4} by auto\n\
                                 show ?thesis by truth\nqed" with
       | Some diagnostic ->
           check_eq "a local claim's refusal names the declaring theory" ~show:Fun.id local_refusal diagnostic.message;
           check_eq "it is located in the local claim" ~show:Fun.id "beacon" (Source.slice diagnostic.primary);
           check "it is an error" (diagnostic.severity = Diagnostic.Error)
       | None -> check "the local claim is refused" false);
      List.iter (fun (what, imports, body) -> check what (warnings imports body = []))
        ["a visible constant", [lib], "open import Lib\nlemma visible: shows beacon \u{22A4} = beacon \u{22A4} by auto";
         "a fixed variable", [between], "lemma fixed: fixes beacon : prop \u{2192} prop shows beacon \u{22A4} = beacon \u{22A4} by auto";
         "a bound variable", [between], "lemma bound: shows (\u{03BB}beacon. beacon) = (\u{03BB}beacon. beacon) by refl";
         "a definition's parameter", [between], "def use : prop \u{2192} prop where use beacon = beacon";
         "a local statement's incompatible data-valued variable", [between],
           "open import Data.Boolean.Basic\nlemma unrelated: shows \u{22A4}\nproof -\n\
              have beacon True = beacon True by auto\n  show ?thesis by truth\nqed";
         "a local statement's rigid written type variable", [between],
           "lemma rigid: shows \u{22A4}\nproof -\n  have (beacon : α \u{2192} α) = beacon by auto\n\
              show ?thesis by truth\nqed";
         "a local statement's fixed contextual type variable", [between],
           "lemma contextual: fixes witness : α shows \u{22A4}\nproof -\n\
              have beacon witness = beacon witness by auto\n  show ?thesis by truth\nqed";
         "a name no theory declares", [between], "lemma other: shows signal \u{22A4} = signal \u{22A4} by auto";
         (* A statement is judged as a proof's local statement is: a
            variable inferred at a type the constant cannot have is an
            ordinary variable that shares its name. *)
         "a statement's data-valued variable", [between],
           "open import Data.Boolean.Basic\nlemma unrelated: assumes beacon x = x shows beacon True = beacon True by auto";
         "a statement's rigid written type variable", [between], "lemma rigid: shows (beacon : α \u{2192} α) = beacon by auto";
         "a statement's fixed contextual type variable", [between],
           "lemma contextual: fixes witness : α shows beacon witness = beacon witness by auto";
         (* A variable inferred at a bare type variable is used at no type
            in particular, which is no evidence of a function. *)
         "a statement's variable at a bare type variable", [between], "lemma bare: shows beacon = beacon by auto";
         "a local statement's variable at a bare type variable", [between],
           "lemma bare: shows \u{22A4}\nproof -\n  have beacon = beacon by auto\n  show ?thesis by truth\nqed";
         (* [Lib.phase.index] is a member of the enumeration [phase]: once
            [Lib] is imported, only [phase.index] reaches it, never [index]. *)
         "a member of a hidden declaration", [between], "lemma member: shows index = index by (intro; refl)"];
      (* A constant whose own type is a bare type variable fits a use at
         any type, so a variable used at no type in particular may still
         have meant it. *)
      (match warnings [between] "lemma pointed: shows chosen = chosen by auto" with
       | [warning] ->
           check "a constant of bare type is named for a variable at a bare type variable"
             (contains warning.message "Lib declares a constant \u{201C}chosen\u{201D}")
       | found -> check (Printf.sprintf "one bare-type warning, not %d" (List.length found)) false);
      List.iter (fun name ->
          match warnings [between] ("lemma compatible: shows " ^ name ^ " \u{22A4} = " ^ name ^ " \u{22A4} by auto") with
          | [warning] ->
              check (name ^ " retains its compatible missing-import warning")
                (contains warning.message ("Lib declares a constant \u{201C}" ^ name ^ "\u{201D}"))
          | found -> check (Printf.sprintf "%s has one compatible warning, not %d" name (List.length found)) false)
        ["polymorphic"; "constrained"];
      (match refused [between] "open import Data.Boolean.Basic\n\
          lemma mixed: shows \u{22A4}\nproof -\n\
            have beacon True = beacon True by auto\n\
            have beacon \u{22A4} = beacon \u{22A4} by auto\n\
            show ?thesis by truth\nqed" with
       | Some diagnostic -> check_eq "an incompatible occurrence does not hide a later compatible one"
           ~show:Fun.id local_refusal diagnostic.message
       | None -> check "the later compatible claim is refused" false);
      (* A word only a hidden theory's notation reads is a variable too, as
         [notb] is where the Booleans are not imported. *)
      (match refused [between] "lemma local_notation: shows \u{22A4}\nproof -\n\
                                 have (\u{03BB}x. flipb (x \u{2227} \u{22A4})) = (\u{03BB}x. flipb x) by auto\n\
                                 show ?thesis by truth\nqed" with
       | Some diagnostic ->
           check ("a hidden notation's word is named with its theory: " ^ diagnostic.message)
             (String.starts_with ~prefix:"\u{201C}flipb\u{201D} is bound as a variable here; Lib declares the notation \
                                          \u{201C}flipped\u{201D} that reads it: import it to use the notation"
                diagnostic.message);
           check_eq "it is located where the word is first written" ~show:Fun.id "flipb" (Source.slice diagnostic.primary)
       | None -> check "the local claim is refused" false);
      (* An imported theory that is not opened declares the constant: the
         name alone does not reach it, and is read as a variable. *)
      (match warnings [lib] "import Lib\nlemma unopened: shows beacon \u{22A4} = beacon \u{22A4} by auto" with
       | [warning] ->
           check_eq "an unopened import's constant is named with the remedy" ~show:Fun.id
             "\u{201C}beacon\u{201D} is bound as a variable here; Lib declares a constant \u{201C}beacon\u{201D}, \
              which is imported but not opened: open Lib, or write \u{201C}Lib.beacon\u{201D}, to use the constant"
             warning.message
       | found -> check (Printf.sprintf "one unopened-import warning, not %d" (List.length found)) false);
      (* A type name the scope does not reach is read as a type variable:
         [lantern] is declared by [Lib], which [Between] hides and a plain
         import leaves unopened. *)
      let type_warnings imports body =
        let result = success (checked imports ("theory Root where\n" ^ body ^ "\n")) in
        List.concat_map (fun (result : Theory_document.result) -> result.warnings) result.results
        |> List.filter (fun (warning : Diagnostic.t) -> warning.code = Diagnostic.Type_hidden_type) in
      let lamp = success (checked [] "theory Lamp where\ndata lantern = Lit | Dark\n") in
      let above = Theory.import ~name:(Theory_name.of_string "Above") base [lamp.theory] in
      (match type_warnings [above] "lemma typed: fixes x : lantern shows x = x by refl" with
       | [warning] ->
           check_eq "a hidden type is named with its theory" ~show:Fun.id
             "\u{201C}lantern\u{201D} is bound as a type variable here; Lamp declares a type \u{201C}lantern\u{201D}: \
              import it to use the type" warning.message;
           check_eq "it is located at the type name" ~show:Fun.id "lantern" (Source.slice warning.primary)
       | found -> check (Printf.sprintf "one hidden-type warning, not %d" (List.length found)) false);
      (match type_warnings [lamp.theory] "import Lamp\nlemma typed: fixes x : lantern shows x = x by refl" with
       | [warning] ->
           check_eq "an unopened import's type is named with the remedy" ~show:Fun.id
             "\u{201C}lantern\u{201D} is bound as a type variable here; Lamp declares a type \u{201C}lantern\u{201D}, \
              which is imported but not opened: open Lamp, or write \u{201C}Lamp.lantern\u{201D}, to use the type"
             warning.message
       | found -> check (Printf.sprintf "one unopened-type warning, not %d" (List.length found)) false);
      List.iter (fun (what, imports, body) -> check what (type_warnings imports body = []))
        ["an opened import's type", [lamp.theory], "open import Lamp\nlemma typed: fixes x : lantern shows x = x by refl";
         "a Greek type variable", [above], "lemma greek: fixes x : \u{03B1} shows x = x by refl";
         "a type name no theory declares", [above], "lemma other: fixes x : lamplight shows x = x by refl"];
      (* A proof that fails, as one of a statement more general than meant
         does, reports the name read as a variable at the failure, and as
         soon as the name is read, before the proof is searched. *)
      let failing = "theory Root where\nlemma general: shows beacon p = p by refl\n" in
      let early = ref [] in
      let document = parse_theory (Source.make ~uri:"file:///Theory.grd" ~version:1 failing) |> success in
      (match Theory_document.check ~options:{Theory_document.default_check_options with on_warning = Some (fun warning -> early := warning :: !early)}
               (Theory.import ~name:document.name base [between]) document with
       | Ok _ -> check "the general statement's proof fails" false
       | Error diagnostic ->
           check_eq "the failure names the constant meant" ~show:(String.concat "; ") [expected]
             (List.map (fun (related : Diagnostic.related) -> related.message) diagnostic.related);
           check "the related location is the name"
             (List.for_all (fun (related : Diagnostic.related) -> Source.slice related.range = "beacon") diagnostic.related));
      check_eq "the warning is observed before the failure" ~show:(String.concat "; ") [expected]
        (List.map (fun (warning : Diagnostic.t) -> warning.message) !early);
      (match checked [between] "theory Root where\nlemma general: fixes beacon : prop \u{2192} prop shows beacon p = p by refl\n" with
       | Ok _ -> check "the fixed statement's proof fails" false
       | Error diagnostic -> check "a fixed variable's failure names no hidden constant" (diagnostic.related = []));
      (* Read as a variable, [marker] leaves the type at which the class
         is needed undetermined; the failure names the constant meant. *)
      (match checked [between] "theory Root where\n\
          class pointed \u{03B1} where\n  point : \u{03B1}\n\
          lemma probe: shows \u{22A4}\nproof -\n  have marker point by truth\n  show ?thesis by truth\nqed\n" with
       | Ok _ -> check "the undetermined dictionary is refused" false
       | Error diagnostic ->
           check ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
             ((Diagnostic.code_name diagnostic.code) = "elaboration.dictionary"
              && contains diagnostic.message "\u{201C}marker\u{201D} is bound as a variable here; Lib declares a constant \u{201C}marker\u{201D}")));

  run "constant resemblance respects the completed inferred type" (fun () ->
      let declarations = "theory Example where\ndata colour = Red | Green\n\
          def lift : colour \u{2192} colour where lift c = c\n\
          def pred : colour \u{2192} colour where pred c = c\n\
          def read_byte : colour \u{2192} colour where read_byte c = c\n\
          def write_byte : colour \u{2192} colour where write_byte c = c\n\
          def instructions : colour \u{2192} colour where instructions c = c\n" in
      let warnings body =
        let checked = success (check_document (declarations ^ body ^ "\n")) in
        List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
        |> List.filter (fun (warning : Diagnostic.t) -> warning.code = Diagnostic.Term_resembles_constant) in
      List.iter (fun variable ->
          check (variable ^ " is data, not a function")
            (warnings (Printf.sprintf "lemma colours: shows %s = Red \u{21D2} %s = Red by auto" variable variable) = []))
        ["left"; "parsed"; "read_size"; "write_size"; "instruction"];
      check "a compatible transposed function still warns"
        (List.length (warnings "lemma typo: shows lfit Red = lfit Red by (intro; refl)") = 2);
      check "a short substitution alone is not convincing"
        (warnings "lemma general: shows left = left by (intro; refl)" = []);
      check "failed candidate unification cannot constrain a later occurrence"
        (warnings "lemma independent: shows left = Red \u{2227} parsed = Green \u{21D2} left = Red \u{2227} parsed = Green by auto" = []));

  run "an instance may be declared at a closed compound type" (fun () ->
      let widths = {|theory Closed where

data leaf = Leaf

data twice α = Twice α

data twice_more α = Twice_more α

notation type width : n:numeral at 1001 = binary leaf twice twice_more n

class marked α where
  mark : α → prop

def unmarked : α → prop where
  unmarked x = ⊤

|} in
      let closed width = Printf.sprintf "instance marked %s where\n  def mark : %s → prop where mark = unmarked\nby truth\n\n" width width in
      let structural = "instance marked α ⇒ marked (twice α) where\n  def mark : twice α → prop where mark = unmarked\nby truth\n\n" in
      let checked = success (check_document (widths ^ closed "5" ^ closed "7" ^ structural)) in
      (* The dictionary [mark] is applied to, spelled by its constants. *)
      let dictionary text =
        let rec spell term = match Syntax.strip_applications term with
          | Kernel.Constant ({name; _}, _), [] -> name
          | Kernel.Constant ({name; _}, _), arguments -> name ^ "(" ^ String.concat ", " (List.map spell arguments) ^ ")"
          | _ -> "?" in
        match Syntax.strip_applications (Theory.parse_term checked.theory text) with
        | _, dictionary :: _ -> spell dictionary
        | _ -> "" in
      check_eq "an instance at a closed type is found there" ~show:Fun.id
        "Closed.marked_twice_more_twice_leaf" (dictionary "mark (x : 5)");
      check_eq "and is distinct from another of the same head" ~show:Fun.id
        "Closed.marked_twice_more_twice_more_leaf" (dictionary "mark (x : 7)");
      check_eq "a head instance reaches one inside" ~show:Fun.id
        "Closed.marked_twice(Closed.marked_twice_more_twice_leaf)" (dictionary "mark (x : 10)");
      rejected "no instance is derived at another closed type of the head" ~code:"elaboration.dictionary"
        ~message:"there is no instance marked Closed.twice_more"
        (Result.map ignore (check_document (widths ^ closed "5" ^ "lemma other: shows mark (x : 3) by truth\n")));
      let refused name text message = match check_document text with
        | Error diagnostic -> check_eq name ~show:Fun.id message diagnostic.message
        | Ok _ -> check (name ^ ": accepted") false in
      let overlap = "instance Closed.marked_twice_leaf (Closed.marked at Closed.twice(Closed.leaf)) overlaps \
                     Closed.marked_twice (Closed.marked at Closed.twice): a class has instances at closed types or at \
                     their head constructor, not both" in
      refused "a closed instance under a head instance overlaps it" (widths ^ structural ^ closed "2") overlap;
      refused "and so does a head instance over a closed one" (widths ^ closed "2" ^ structural)
        "instance Closed.marked_twice (Closed.marked at Closed.twice) overlaps Closed.marked_twice_leaf \
         (Closed.marked at Closed.twice(Closed.leaf)): a class has instances at closed types or at their head \
         constructor, not both";
      (* Two imports may each declare one side of an overlap. *)
      let declared = (success (check_document widths)).theory in
      let syntax = Theory.syntax declared in
      let ty name arguments = Kernel.make_type syntax.signature (name, arguments) in
      let marked carrier = ty "Closed.marked" [carrier] and alpha = Kernel.make_type_variable "α" in
      let one = Class_registry.register_instance syntax.classes
          {name = Ident.of_string "One.marked_two"; type_class = Ident.of_string "Closed.marked"; head = Some "Closed.twice";
           ty = marked (ty "Closed.twice" [ty "Closed.leaf" []]); unfoldings = []} in
      let other = Class_registry.register_instance syntax.classes
          {name = Ident.of_string "Other.marked_twice"; type_class = Ident.of_string "Closed.marked"; head = Some "Closed.twice";
           ty = Syntax.make_function_type (marked alpha, marked (ty "Closed.twice" [alpha])); unfoldings = []} in
      conflicts_with "an overlap two imports declare is refused where they join"
        "instance One.marked_two (Closed.marked at Closed.twice(Closed.leaf)) overlaps Other.marked_twice \
         (Closed.marked at Closed.twice): a class has instances at closed types or at their head constructor, not both"
        (fun () -> Class_registry.merge [one; other]);
      refused "a head applied to a compound type and a variable is refused"
        (widths ^ "instance marked (twice (twice α)) where\n  def mark : twice (twice α) → prop where mark = unmarked\nby truth\n")
        "instance: Closed.twice is applied to a compound type and to a type variable, so the instance could not be found again";
      refused "a closed instance takes no context"
        (widths ^ "instance marked α ⇒ marked 5 where\n  def mark : 5 → prop where mark = unmarked\nby truth\n")
        "instance: an instance at a closed type takes no class context");
  (* What the documentation lint reports, as codes and the source each is reported at. *)
  let warnings text = Theory_document.undocumented (success (check_document text)) in
  let lint text = List.map (fun (diagnostic : Diagnostic.t) -> (Diagnostic.code_name diagnostic.code), Source.slice diagnostic.primary) (warnings text) in
  let show_lint warnings = String.concat "; " (List.map (fun (code, slice) -> code ^ " at " ^ String.escaped slice) warnings) in
  let allow = "#[allow(missing_documentation)]" in
  let documented body = "/// Example.\ntheory Example where\n" ^ body in
  run "a pragma lets a theory, a declaration, a member or a scope go undocumented" (fun () ->
      check_eq "an allowed theory and declaration" ~show:show_lint []
        (lint (allow ^ "\ntheory Example where\n" ^ allow ^ "\ndata flag = Off | On\n"));
      check_eq "without the pragmas both are reported" ~show:show_lint
        ["documentation.missing", "theory Example where"; "documentation.missing", "data flag = Off | On"]
        (lint "theory Example where\ndata flag = Off | On\n");
      check_eq "an allowed definition beside a documented one" ~show:show_lint []
        (lint (documented ("/// Flags.\ndata flag = Off | On\n" ^ allow ^ "\ndef twice : prop → prop where twice b = b\n")));
      (match warnings (documented ("data triple =\n    " ^ allow ^ "\n    Left\n  | " ^ allow ^ " Middle\n  | Right\n")) with
       | [warning] ->
           check "a member allowed before it is not reported" (not (contains warning.message "Example.Left"));
           check "nor one allowed after its bar" (not (contains warning.message "Example.Middle"));
           check "the rest of the command is" (contains warning.message "Example.Right")
       | warnings -> check ("one warning for the rest: " ^ string_of_int (List.length warnings)) false);
      check_eq "an allowed structure covers its fields" ~show:show_lint []
        (lint (documented (allow ^ "\nstructure point =\n  x : prop,\n  y : prop\n")));
      check_eq "a pragma before a namespace covers its scope" ~show:show_lint []
        (lint (documented (allow ^ "\nnamespace Inner where\ndata flag = Off | On\ndef twice : prop → prop where twice b = b\nend\n")));
      check_eq "the scope ends at its end" ~show:show_lint ["documentation.missing", "data after = Done"]
        (lint (documented (allow ^ "\nnamespace Inner where\ndata flag = Off | On\nend\ndata after = Done\n"))));

  run "the token bound applies to each command, not to the theory" (fun () ->
      let header = "theory Example where\n" and first = "def first : prop where first = ⊤\n" in
      (* Each of these commands has eight tokens. *)
      let commands = Lexer.command_tokens / 8 + 1 in
      let plain = String.concat "" (List.init commands (fun index -> Printf.sprintf "def c%d : prop where c%d = ⊤\n" index index)) in
      check "a theory of many small commands is read whole"
        (match parse_theory (Source.make ~uri:"file:///Example.grd" ~version:3 (header ^ plain)) with
         | Ok document -> List.length document.commands = commands
         | Error _ -> false);
      let wide = "def wide : prop where wide = " ^ String.concat " ∧ " (List.init (Lexer.command_tokens / 2) (fun _ -> "⊤")) ^ "\n" in
      match check_document (header ^ first ^ wide) with
      | Ok _ -> check "one command of more tokens than the bound is refused" false
      | Error diagnostic ->
          check_eq "one command of more tokens than the bound is refused" ~show:Fun.id "lex.tokens" (Diagnostic.code_name diagnostic.code);
          check "the refusal lies within that command" (diagnostic.primary.start > String.length (header ^ first)));

  run "a pragma that allows nothing is reported" (fun () ->
      let unnecessary = "documentation.unnecessary_allow" in
      check_eq "before documentation" ~show:show_lint [unnecessary, allow; unnecessary, allow]
        (lint (allow ^ "\n/// Example.\ntheory Example where\n/// Flags.\n" ^ allow ^ "\ndata flag = Off | On\n"));
      check_eq "before a member the command documents" ~show:show_lint [unnecessary, allow]
        (lint (documented ("/// Pairs.\ndata pair =\n    " ^ allow ^ "\n    Left\n  | Right\n")));
      check_eq "before a member the command's pragma allows" ~show:show_lint [unnecessary, allow]
        (lint (documented (allow ^ "\ndata pair =\n    " ^ allow ^ "\n    Left\n  | Right\n")));
      check_eq "before a heading, which declares nothing" ~show:show_lint [unnecessary, allow]
        (lint (documented (allow ^ "\nsection Flags\n")));
      check_eq "within a scope a pragma already covers" ~show:show_lint [unnecessary, allow]
        (lint (documented (allow ^ "\nnamespace Inner where\n" ^ allow ^ "\ndata flag = Off | On\nend\n")));
      check_eq "before a scope whose declarations are documented" ~show:show_lint [unnecessary, allow]
        (lint (documented (allow ^ "\nnamespace Inner where\n/// Flags.\ndata flag = Off | On\nend\n"))));

  run "a malformed or misplaced pragma is an error" (fun () ->
      List.iter (fun (label, text, code, slice) ->
          match check_document text with
          | Ok _ -> check ("rejected: " ^ label) false
          | Error diagnostic ->
              check_eq (label ^ ": code") ~show:Fun.id code (Diagnostic.code_name diagnostic.code);
              check_eq (label ^ ": range") ~show:Fun.id slice (Source.slice diagnostic.primary))
        ["an unknown pragma", "theory Example where\n#[deny(missing_documentation)]\ndata flag = Off | On\n", "pragma.unknown", "deny";
         "an unknown lint", "theory Example where\n#[allow(missing_docs)]\ndata flag = Off | On\n", "pragma.unknown", "missing_docs";
         "a repeated lint", "theory Example where\n#[allow(missing_documentation, missing_documentation)]\ndata flag = Off | On\n",
         "pragma.syntax", "missing_documentation";
         "a lint repeated by another pragma", "theory Example where\n" ^ allow ^ "\n" ^ allow ^ "\ndata flag = Off | On\n",
         "theory.syntax", allow;
         "a malformed pragma", "theory Example where\n#[allow missing_documentation]\ndata flag = Off | On\n",
         "pragma.syntax", "missing_documentation";
         "a pragma at the end", "theory Example where\ndata flag = Off | On\n" ^ allow ^ "\n", "theory.syntax", allow;
         "a pragma before an import", "theory Example where\n" ^ allow ^ "\nimport Data.Boolean.Basic\n", "theory.syntax", allow;
         "a pragma no member follows", "theory Example where\nstructure point =\n  x : prop, " ^ allow ^ " : prop\n", "pragma.member", allow;
         "documentation split by a pragma", "theory Example where\n/// One.\n" ^ allow ^ "\n/// Two.\ndata flag = Off | On\n",
         "theory.syntax", "/// Two."]);

  run "a # in a term is never a pragma" (fun () ->
      let checked = success (check_document (documented ({|/// Sequences.
data seq = Empty | More prop seq
/// Consing.
notation more : infixr "#" at 7 = More
/// Pairs.
notation pair : "[" a:0 "," b:0 "]" at 1001 = More a (More b Empty)
/// Occurrence.
def occurs : prop → seq → prop where occurs x s = (s ≠ Empty)
/// Occurrence, written as multiset membership is.
notation occurs_in : infix "∈#" at 6 = occurs
|} ^ allow ^ {|
def both : prop → prop → prop → prop where
  both x a b = (x ∈# [a, b] ∧ x # [a, b] = x #[a, b] ∧ x ∈# x
    #[a, b])
|}))) in
      check_eq "the allowed definition is not reported" ~show:string_of_int 0
        (List.length (Theory_document.undocumented checked));
      let definition = Theory.fact checked.theory (Ident.of_string "Example.both.def") in
      let printed = String.concat " " (List.map (fun theorem ->
          Printer.string_of_term (Printer.options (Theory.syntax checked.theory)) (Kernel.conclusion theorem)) definition.theorems)
        |> String.split_on_char '\n' |> List.map String.trim |> String.concat " " in
      let pair = "(Example.More a (Example.More b Example.Empty))" in
      check ("membership in a pair is read: " ^ printed) (contains printed ("Example.occurs x " ^ pair));
      check ("consing is read, touching a pair or not: " ^ printed)
        (contains printed ("Example.More x " ^ pair ^ " = Example.More x " ^ pair)
         && contains printed ("Example.occurs x (Example.More x " ^ pair ^ ")")));

  run "a survey reports every failure, those that need a failed command as consequential" (fun () ->
      let document = parse {|theory Example where
def broken : bool → bool where broken x = (x ∧ (3 : bool))
def user : bool → bool where user x = broken x
def unrelated : bool → bool where unrelated x = (x + x)
def kept : bool → bool where kept x = x
lemma kept_applied: shows kept x = x by (simp add: kept.def)
|} in
      let failed = ref None in
      let initial = Theory.import ~name:document.name base [] in
      match Theory_document.check ~options:{Theory_document.default_check_options with on_failure = Some (fun prefix -> failed := Some prefix)} initial document with
      | Ok _ -> check "the document fails" false
      | Error diagnostic ->
          let failures = Theory_document.survey (Option.get !failed) diagnostic in
          let line (range : Source.range) = (Source.position range.source range.start).line + 1 in
          let shown = List.map (fun (failure : Theory_document.failure) ->
              Printf.sprintf "%d %s [%s]" (line failure.command) (Diagnostic.code_name failure.diagnostic.code)
                (String.concat ", " (List.map (fun (name, range) -> Printf.sprintf "%s at %d" name (line range))
                                       failure.dependencies))) failures in
          check_eq "each failure is reported once, in order, after the first failure too" ~show:(String.concat "; ")
            ["2 elaboration.application []"; "3 declaration.unavailable [broken at 2]"; "4 elaboration.dictionary []"] shown;
          let consequential = List.nth failures 1 in
          check_eq "a consequential failure names its dependency" ~show:Fun.id
            "not checked, since it needs what failed before it: broken" consequential.diagnostic.message;
          check "and is related to the failed command"
            (List.map (fun (related : Diagnostic.related) -> line related.range) consequential.diagnostic.related = [2]));

  run "a survey reads what a failed command declares and passes over a failed scope" (fun () ->
      let document = parse {|theory Example where
data shade = Light | Dark missing
lemma dark: shows Dark = Dark by simp
context includes Missing where
def inside : bool → bool where inside x = x
end
def after : bool → bool where after x = x
lemma after_applied: shows after x = x by (simp add: after.def)
|} in
      let failed = ref None in
      let initial = Theory.import ~name:document.name base [] in
      match Theory_document.check ~options:{Theory_document.default_check_options with on_failure = Some (fun prefix -> failed := Some prefix)} initial document with
      | Ok _ -> check "the document fails" false
      | Error diagnostic ->
          let line (range : Source.range) = (Source.position range.source range.start).line + 1 in
          let shown = List.map (fun (failure : Theory_document.failure) ->
              Printf.sprintf "%d %s [%s]" (line failure.command) (Diagnostic.code_name failure.diagnostic.code)
                (String.concat ", " (List.map (fun (name, range) -> Printf.sprintf "%s at %d" name (line range))
                                       failure.dependencies))) (Theory_document.survey (Option.get !failed) diagnostic) in
          check_eq "a constructor and a scope are each a dependency" ~show:(String.concat "; ")
            ["2 declaration.failed []"; "3 declaration.unavailable [Dark at 2]"; "4 declaration.failed []";
             "5 declaration.unavailable [context includes Missing where at 4]"] shown);

  run "a long definition polls its control as it works" (fun () ->
      let initial, definition = string_chain 100 in
      (* The definition checked with a control cancelled once [limit] units
         of work are charged, and the most work charged between two polls
         of the control. *)
      let checking limit =
        let charges = ref 0 and last = ref 0 and gap = ref 0 in
        let cancelled () =
          gap := max !gap (!charges - !last);
          last := !charges;
          !charges > limit in
        let control = Search_control.start {Search_control.default with cancelled} in
        let result = match Work_budget.with_limit ~steps:max_int ~poll:(fun () -> incr charges) (fun () ->
            Theory_document.execute ~control initial definition) with
          | checked -> ignore (success checked); `Checked
          | exception Control_exception.Cancelled -> `Cancelled in
        result, !charges, max !gap (!charges - !last) in
      match checking max_int with
      | `Cancelled, _, _ -> check "the definition is checked" false
      | `Checked, charges, gap ->
          (* The definitional package and the kernel charge the work budget,
             not search steps, as the printer does. *)
          check (Printf.sprintf "the control is polled at least every 1024 units of work (%d of %d)" gap charges)
            (gap <= 1024);
          check "cancelling the definition late in its work stops it"
            (let result, _, _ = checking (charges - charges / 10) in result = `Cancelled));

  run "a long chain of string tests elaborates to shared subterms in linear work" (fun () ->
      let checked arms =
        let initial, definition = string_chain arms in
        work (fun () -> success (Theory_document.execute initial definition)) in
      (* Quadrupling the arms about quadruples the work charged. Copies of
         equal subterms, which node tables hash alike but compare physically,
         once made a chain of 600 arms take more than a minute in uncharged
         bucket scans: the count of copies below rules them out. *)
      let _, small = checked 150 in
      let checked, large = checked 600 in
      check (Printf.sprintf "a chain of 600 arms costs %d units of work, against %d for a quarter of them" large small)
        (large <= 8 * small);
      let statement = Kernel.conclusion (List.hd (Theory.fact checked.theory (Ident.of_string "Example.recognise.def")).theorems) in
      (* The distinct nodes of each subterm, which traversals keyed by node
         meet in one hash bucket. *)
      let copies = Term_table.create 1024 and visited = Term_nodes.create 1024 in
      let rec count tm =
        if not (Term_nodes.mem visited tm) then begin
          Term_nodes.add visited tm ();
          Term_table.replace copies tm (1 + Option.value ~default:0 (Term_table.find_opt copies tm));
          match tm with
          | Kernel.Application (f, x, _) -> count f; count x
          | Kernel.Abstraction (_, body, _) -> count body
          | Kernel.Variable _ | Kernel.Constant _ -> ()
        end in
      count statement;
      (* A binder is a variable rather than a term node, so it is not counted;
         a variable's occurrences may still be two nodes, as generalisation
         writes it apart from them. *)
      check "each subterm of the definition is at most two nodes"
        (Term_table.fold (fun _ copies most -> max copies most) copies 0 <= 2));

  run "an alternative a method script never tries is faded, with its removal as the fix" (fun () ->
      let unreached text =
        let checked = success (check_document ("theory Example where\n" ^ text)) in
        List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
        |> List.filter (fun (warning : Diagnostic.t) -> warning.code = Diagnostic.Proof_unreached_method) in
      (match unreached "lemma dead:\n  fixes x : bool\n  shows x = x\nby (refl | simp)\n" with
       | [hint] ->
           check "lies on the alternative" (Source.slice hint.primary = "simp");
           check "is faded" (Diagnostic.presentation hint.code = Diagnostic.Unnecessary);
           check "its fix keeps the method that ran"
             (List.exists (fun (fix : Diagnostic.suggestion) ->
                  List.exists (fun (edit : Diagnostic.edit) -> edit.replacement = "refl") fix.edits) hint.suggestions)
       | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
      check "an alternative tried after a failure is not reported"
        (unreached "lemma tried:\n  fixes x : bool\n  shows x = x\nby (assumption | refl)\n" = []));
  finish ()
