(** End-to-end editor observations use real parsing, elaboration and checking. *)
open Graded
open Graded_editor
open Graded_wire.Json
open Check

let encode json = Graded_wire.Json.encode json

let foundation = Foundation.create (Bootstrap.create ())
let base = Library_fixture.load foundation "Arithmetic.Natural.Addition"
let uri = "file:///Example.grd"
let request method_ params = Object ["jsonrpc", String "2.0"; "id", integer 1; "method", String method_; "params", params]
(* The Graded source a hover shows in its fenced block, before any
   documentation. *)
let signature value =
  match String.split_on_char '\n' value with
  | fence :: rest when String.starts_with ~prefix:"```" fence ->
      let closing = String.make (String.length fence - String.length "graded") '`' in
      let rec take = function
        | line :: _ when line = closing -> []
        | line :: rest -> line :: take rest
        | [] -> [] in
      String.concat "\n" (take rest)
  | _ -> value

let send state method_ params = match snd (Lsp_session.receive state (request method_ params)) with
  | reply :: _ -> (match member_opt "error" reply with None -> member "result" reply
      | Some error -> failwith (Graded_wire.Json.encode error))
  | [] -> failwith "missing response"
let at source needle =
  let text = Source.text source in
  let rec find i = if i + String.length needle > String.length text then failwith ("missing " ^ needle)
    else if String.sub text i (String.length needle) = needle then i else find (i + 1) in
  let position = Source.position source (find 0) in
  Object ["textDocument", Object ["uri", String uri; "version", integer (Source.version source)]; "position", Lsp_json.position position]
(* Searches are unlimited in work, so neither the default limit nor machine
   load cuts one short; only the tests of an exhausted limit give one. *)
let check_text ?(search_work = max_int) text =
  let source = Source.make ~uri ~version:1 text in
  let state = Lsp_session.create ~search_work ~name_of_uri:(fun _ -> Theory_name.of_string "Example") base in
  let state = fst (Lsp_session.receive state (request "initialize" (Object []))) in
  let state = fst (Lsp_session.receive state (Lsp_json.notification "textDocument/didOpen" (Object [
      "textDocument", Object ["uri", String uri; "version", integer 1; "text", String text]]))) in
  match Lsp_session.next state with
  | state, Some job, _ ->
      fst (Lsp_session.finish state (Lsp_session.run job ~read:(fun _ -> Error "no imports"))), source
  | _ -> failwith "missing checking job"
let report state source needle = send state "graded/goals" (at source needle)
(* The position just after a needle, such as the end of a line. *)
let after source needle =
  let params = at source needle in
  let offset = Source.offset source (Lsp_json.read_position (member "position" params)) + String.length needle in
  Object ["textDocument", member "textDocument" params; "position", Lsp_json.position (Source.position source offset)]
(* The state just after a step, before the claim that follows it: on the
   claim's statement, the state shown is the one the claim opens. *)
let report_after state source needle = send state "graded/goals" (after source needle)
(* The source text of the observation a goals reply selected, and its phase. *)
let selected source reply =
  let range = member "range" reply in
  let offset field = Source.offset source (Lsp_json.read_position (member field range)) in
  Source.slice (Source.range source (offset "start") (offset "end")), as_string (member "phase" reply)
let array name json = member name json |> as_array
(* A semantic token type's index in the server's legend. *)
let token name =
  let types = member "tokenTypes" Source_features.legend |> as_array in
  let rec find index = function
    | [] -> failwith ("no token type " ^ name)
    | String candidate :: _ when candidate = name -> index
    | _ :: rest -> find (index + 1) rest in
  find 0 types
let add fields params = Object (fields @ as_object params)

(* A document with every block form the folding and outline rules must
   nest: sections around proofs, locales, reopened contexts, composite
   locales, interpretations and proof-local bundles. *)
let structured_document = {|/// Structured proofs, locales and proof-local automation.
theory Structured where import Foundation

/// Local facts.
section Statements and local reasoning

/// A conjunction commutes.
example swap:
    fixes p q : prop
  assumes pair: p ∧ q
    shows q ∧ p
proof -
  have first: p
    by (iprover only: pair)
  have second: q
    by (iprover only: pair)
  from second first show ?thesis
    by (split; assumption)
qed

/// Calculations.
section Calculations and lexical scope

/// Equalities compose.
example equality_chain:
    fixes x y z : nat
  assumes xy: x = y
      and yz: y = z
    shows x = z
proof -
  have x = y
    by (exact xy)
  also have ... = z
    by (exact yz)
  finally show ?thesis
    by (exact this)
qed

/// Witnesses.
section Witnesses and named alternatives

/// A continuation rule.
lemma witness_rule:
    fixes n : nat
  obtains (found) x : nat where x = n
proof
  show ?thesis
    by (rule found[of n]; refl)
qed

/// Induction.
section Named induction

/// Renamed cases.
lemmas natural_induction = nat.induct[case_names base step]

/// Locales.
section Hypothetical theories

/// A locale.
locale Origin = fixes n : nat assumes at_origin: n = Zero where
  /// A definition.
  def successor : nat where successor = Suc n
  /// A continuation rule.
  lemma selected: obtains (chosen) x : nat where x = n
  proof
    show ?thesis
      by (rule chosen[of Zero]; exact at_origin[symmetric])
  qed
end

/// An interpretation.
interpretation AtZero: Origin (Zero) by refl

// Reopening a locale extends it.
context Origin where
  /// A theorem collection added by reopening the locale.
  lemmas selected_again = selected
end

/// A fact added to the locale after its interpretation.
example interpreted_witness:
  shows ∃x : nat. x = Zero
using AtZero.selected_again proof cases
  case (chosen x)
  show ?case
    by (witness x; exact chosen.hyps)
qed

/// Composition.
locale TwoOrigins = Left: Origin m + Right: Origin n + fixes m n : nat where
  /// Both parents' assumptions.
  lemma equal: shows m = n
  proof
    have m = Zero
      by (exact Left.at_origin)
    also have ... = n
      by (exact Right.at_origin[symmetric])
    finally show ?thesis
      by (exact this)
  qed
end
/// [`TwoOrigins`] at `Zero` and `Zero`.
interpretation Zeros: TwoOrigins Zero Zero by (split; refl)
/// The composite locale's theorem at the interpretation.
example composed_result: shows Zero = Zero by (exact Zeros.equal)

/// Bundles.
section Local automation

/// A proof-local bundle.
example local_automation:
    fixes p q : prop
  assumes equality: p = q
    shows p = q
proof -
  bundle LocalRules where
    declare equality [simp]
  end
  include LocalRules
  show ?thesis
    by (simp (no_asm))
qed

/// Obligations.
section Deferred obligations and scratch work

/// A presumption.
example deferred_pair:
    fixes p : prop
  assumes available: p
    shows p ∧ p
proof
  presume ready: p
  show ?thesis
    by (split; exact ready)
  show p
    by (exact available)
qed


|}

let () =
  run "failed proofs retain states and never bleed into another declaration" (fun () ->
      let state, source = check_text "theory Example where\nlemma bad: shows p ⇒ ⊥ by (intro; truth)\nsection Later\n" in
      let reply = report state source "truth" in
      check "failed method input retained" (array "goals" reply <> []);
      check "earlier accepted intro retained" (List.length (array "observations" reply) >= 4);
      check "outside a proof has no state" (array "goals" (report state source "Later") = []);
      check "failed command does not publish a theorem" (send state "textDocument/hover" (at source "bad") = Null));
  run "backtracked attempts do not appear in the accepted execution" (fun () ->
      let state, source = check_text "theory Example where\nlemma ok: shows ⊤ by (refl | truth)\n" in
      let reply = report state source "truth" in
      check "proof checked" (member "state" reply = String "checked");
      check "no abandoned failure" (List.for_all (fun o -> member "phase" o <> String "failed") (array "observations" reply));
      let observations = array "observations" reply in
      let last = List.length observations - 1 in
      let final = send state "graded/goals" (at source "truth" |> add ["observation", integer last; "generation", member "generation" reply]) in
      check "finalisation records the reconstructed grade" (member "phase" final = String "finalised" && member_opt "theoremGrade" final <> None));
  run "incomplete structured proofs expose preceding steps without admission" (fun () ->
      let state, source = check_text "theory Example where\nlemma unfinished: shows p ⇒ p\nproof\nfix p\nassume h : p\napply" in
      let reply = report state source "apply" in
      check "unfinished document rejected" (member "state" reply = String "failed");
      check "named context retained" (List.exists (fun goal -> List.exists (fun h -> member "name" h = String "h") (array "assumptions" goal)) (array "goals" reply)));
  run "goal states list each bundled assumption once" (fun () ->
      let names text method_ =
        let state, source = check_text text in
        match array "goals" (report state source method_) with
        | goal :: _ -> List.sort compare (List.map (fun h -> match member "name" h with String name -> name | _ -> "")
                                            (array "assumptions" goal))
        | [] -> [] in
      let show = String.concat ", " in
      check_eq "named and unnamed assumptions appear once, under their own labels" ~show
        ["assms_2"; "assms_3"; "first"]
        (names "theory Example where\nlemma bad: fixes p q r : prop assumes first: p and q and r shows ⊥ by truth\n" "truth");
      check_eq "a single unnamed assumption appears as assms" ~show ["assms"]
        (names "theory Example where\nlemma bad: fixes p : prop assumes p shows ⊥ by truth\n" "truth"));
  run "notation literals hover, navigate and colour as operators" (fun () ->
      let text = "theory Example where\nnotation meet_op : infixr \"⊓\" at 4 = (∧)\nlemma both: shows p ⊓ q ⇒ p by iprover\n" in
      let state, source = check_text text in
      let hover = send state "textDocument/hover" (at source "⊓ q") |> member "contents" |> member "value" in
      check "hover shows the declaration"
        (match hover with String value -> String.starts_with ~prefix:"notation meet_op" (signature value) | _ -> false);
      let logical = send state "textDocument/hover" (at source "⇒ p") |> member "contents" |> member "value" in
      check "hover names the logic's own notation"
        (match logical with String value -> String.ends_with ~suffix:"part of the logic's own syntax" (signature value) | _ -> false);
      let listing = send state "graded/syntax" (at source "⊓ q") |> as_array in
      check "the syntax listing includes the declaration and the logic's"
        (List.exists (fun entry -> member "name" entry = String "Example.meet_op"
                                   && member "kind" entry = String "notation") listing
         && List.exists (fun entry -> member "name" entry = String "Foundation.conjunction") listing);
      let definition = send state "textDocument/definition" (at source "⊓ q") |> as_array in
      check "definition reaches the declaration" (match definition with [location] ->
          member "line" (member "start" (member "range" location)) = integer 1 | _ -> false);
      let tokens = send state "textDocument/semanticTokens/full" (at source "⊓ q") |> array "data" |> List.map as_integer in
      let rec decode line column acc = function
        | dl :: dc :: length :: kind :: _modifiers :: rest ->
            let next = line + dl in let column = if dl = 0 then column + dc else dc in
            decode next column ((next, column, length, kind) :: acc) rest
        | [] -> List.rev acc | _ -> failwith "malformed semantic tokens" in
      let position = member "position" (at source "⊓ q") in
      check "the literal is an operator" (List.exists (fun (line, column, _, kind) ->
          integer line = member "line" position && integer column = member "character" position && kind = token "operator")
          (decode 0 0 [] tokens)));
  run "constructor navigation and semantic categories use resolved names" (fun () ->
      let text = "theory Example where\ndata maybe α\n = Nothing\n | Just α\ndef identity : α → α where identity x = x\nlemma map: shows identity (Just x) = Just x by (simp add: identity.def)\nlemma shadow: fixes Just : prop shows Just ⇒ Just by (intro; assumption)\n" in
      let state, source = check_text text in
      let definition = send state "textDocument/definition" (at source "Just x") |> as_array in
      check "constructor targets its own declaration" (match definition with [location] ->
          member "line" (member "start" (member "range" location)) = integer 3 | _ -> false);
      let tokens = send state "textDocument/semanticTokens/full" (at source "Just x") |> array "data" |> List.map as_integer in
      let rec decode line column acc = function
        | dl :: dc :: length :: kind :: _modifiers :: rest ->
            let next = line + dl in let column = if dl = 0 then column + dc else dc in
            decode next column ((next, column, length, kind) :: acc) rest
        | [] -> List.rev acc | _ -> failwith "malformed semantic tokens" in
      let tokens = decode 0 0 [] tokens in
      let kind needle = let position = member "position" (at source needle) in
        List.find_map (fun (line, column, _, kind) -> if line = as_integer (member "line" position) && column = as_integer (member "character" position) then Some kind else None) tokens in
      check "constructor uses enumMember" (kind "Just x" = Some (token "enumMember"));
      (* A fact's member component is spelled like a command but names the
         fact, so only the declaration's keyword is coloured as one. *)
      check "the definition keyword is a keyword" (kind "def identity" = Some (token "keyword"));
      check "its fact's member component is not" (kind "def)" = None);
      check "function uses function" (kind "identity (Just" = Some (token "function"));
      check "free variable uses variable" (kind "x) =" = Some (token "variable"));
      check "bound variable shadows constructor" (kind "Just ⇒" = Some (token "variable"));
      check "shadow has no constructor destination" (send state "textDocument/definition" (at source "Just ⇒") = Array []));
  run "positional keywords are keywords only where the parser takes them" (fun () ->
      let decode tokens =
        let rec go line column acc = function
          | dl :: dc :: length :: kind :: _modifiers :: rest ->
              let next = line + dl in let column = if dl = 0 then column + dc else dc in
              go next column ((next, column, length, kind) :: acc) rest
          | [] -> List.rev acc | _ -> failwith "malformed semantic tokens" in
        go 0 0 [] (tokens |> member "data" |> as_array |> List.map as_integer) in
      (* The kind of the token at the [nth] occurrence of [word] on the line
         containing [line], which is ASCII up to that word. *)
      let kind_in source tokens line ?(nth = 1) word =
        let text = Source.text source in
        let lines = String.split_on_char '\n' text in
        let row = let rec find i = function
            | [] -> failwith ("missing line " ^ line)
            | l :: rest -> if Check.contains l line then i, l else find (i + 1) rest in find 0 lines in
        let number, content = row in
        let rec column from n =
          let rec seek i = if String.sub content i (String.length word) = word then i else seek (i + 1) in
          let i = seek from in if n = 1 then i else column (i + 1) (n - 1) in
        let character = column 0 nth in
        List.find_map (fun (l, c, _, kind) -> if l = number && c = character then Some kind else None) tokens in
      let text = String.concat "\n" [
          "theory Example where";
          "import Algebra.Ring as R public";
          "open import Algebra.Field public";
          "fun gcd : ℕ → ℕ → ℕ where gcd a Zero = a | gcd a (Suc b) = gcd (Suc b) (a mod Suc b)";
          "termination relation (measure (λ(a, b). b)) by auto";
          "lemma one: shows P n by (induct n arbitrary: m)";
          "lemma two: shows P n by (induct rule: nat_induct taking (λn. P n))";
          "lemma rule: shows public ⇒ public by (simp add: as)";
          ""] in
      let source = Source.make ~uri ~version:1 text in
      let tokens = decode (Source_features.semantic_tokens (Document_text.make source)) in
      let kind = kind_in source tokens in
      let keyword = Some (token "keyword") in
      check "an import's alias keyword" (kind "Algebra.Ring" "as" = keyword);
      check "a re-exporting import's public" (kind "Algebra.Ring" "public" = keyword);
      check "an opened import's public" (kind "Algebra.Field" "public" = keyword);
      check "a termination relation" (kind "termination" "relation" = keyword);
      check "an induct generalisation" (kind "lemma one" "arbitrary" = keyword);
      check "an induct rule" (kind "lemma two" "rule" = keyword);
      check "an induct predicate list" (kind "lemma two" "taking" = keyword);
      check "a fact named rule is not a keyword" (kind "lemma rule" "rule" <> keyword);
      check "public elsewhere is not a keyword" (kind "lemma rule" "public" <> keyword);
      check "as elsewhere is not a keyword" (kind "lemma rule" "as" <> keyword);
      (* Once checked, the words are what the theory made them. *)
      let text = "theory Example where\ndef public : α → α where public x = x\nlemma named: fixes as : prop shows public as ⇒ public as by (intro; assumption)\n" in
      let state, source = check_text text in
      let tokens = decode (send state "textDocument/semanticTokens/full" (at source "def public")) in
      let kind = kind_in source tokens in
      check "a constant named public is a function" (kind "lemma named" "public" = Some (token "function"));
      check "and is not a keyword where it is declared" (kind "def public" "public" <> keyword);
      check "a variable named as is not a keyword where it is fixed" (kind "lemma named" "as" <> keyword);
      check "and is a variable where it is used" (kind "lemma named" ~nth:2 "as" = Some (token "variable")));
  run "folds cover definitions and section hierarchy despite unfinished proof" (fun () ->
      let text = "theory Example where\nsection First\ndef identity : α → α\nwhere identity x = x\nsubsection Inner\nlemma a:\n shows ⊤\n by truth\nsection Second\nlemma b: shows p ⇒ p\nproof\nfix p\n" in
      let source = Source.make ~uri ~version:1 text in
      let folds = Source_features.folding (Document_text.make source) |> as_array in
      let has first last = List.exists (fun f -> member "startLine" f = integer first && member "endLine" f = integer last) folds in
      check "entire first section" (has 1 7);
      check "function including equations" (has 2 3);
      check "lemma includes proof" (has 5 7);
      check "nested subsection" (has 4 7);
      check "unfinished lemma remains foldable" (has 9 11));
  run "folds nest, match the outline and cover locale and context blocks" (fun () ->
      let text = structured_document in
      let uri = "file:///Structured.grd" in
      let source = Source.make ~uri ~version:1 text in
      let folds = Source_features.folding (Document_text.make source) |> as_array |> List.map (fun fold ->
          as_integer (member "startLine" fold), as_integer (member "endLine" fold)) in
      let show_fold (first, last) = Printf.sprintf "%d-%d" first last in
      let crossing = List.concat_map (fun (a, b) -> List.filter_map (fun (c, d) ->
          if a < c && c <= b && b < d then Some (show_fold (a, b) ^ " crosses " ^ show_fold (c, d)) else None) folds) folds in
      check_eq "folds nest properly" ~show:(String.concat ", ") [] crossing;
      let line needle =
        let rec find i = if String.sub text i (String.length needle) = needle then i else find (i + 1) in
        (Source.position source (find 0)).line in
      let fold_at needle = List.assoc_opt (line needle) folds in
      let expect name first last =
        check_eq name ~show:(function Some last -> show_fold (line first, last) | None -> "none")
          (Some (line last)) (fold_at first) in
      expect "a section ends at its last command, not a locale's inner qed"
        "section Hypothetical theories" "example composed_result";
      expect "a section runs past a proof-local declare and bundle end"
        "section Local automation" "qed\n\n/// Obligations.";
      expect "a locale block folds to its end" "locale Origin" "end\n\n/// An interpretation.";
      expect "a reopened context folds to its end" "context Origin where" "end\n\n/// A fact added to the locale after its interpretation";
      expect "a locale with parents folds to its end" "locale TwoOrigins" "end\n/// [`TwoOrigins`] at";
      check_eq "a proof-local include opens no fold" ~show:(function Some last -> string_of_int last | None -> "none")
        None (fold_at "include LocalRules");
      (* Every outline heading folds, and its members lie inside its fold. *)
      let state = Lsp_session.create ~name_of_uri:(fun _ -> Theory_name.of_string "Structured") foundation in
      let state = fst (Lsp_session.receive state (request "initialize" (Object []))) in
      let state = fst (Lsp_session.receive state (Lsp_json.notification "textDocument/didOpen" (Object [
          "textDocument", Object ["uri", String uri; "version", integer 1; "text", String text]]))) in
      let state = match Lsp_session.next state with
        | state, Some job, _ -> fst (Lsp_session.finish state (Lsp_session.run job ~read:(fun _ -> Error "no imports")))
        | _ -> failwith "missing checking job" in
      let symbols = send state "textDocument/documentSymbol" (Object ["textDocument", Object ["uri", String uri]]) |> as_array in
      let start symbol = as_integer (member "line" (member "start" (member "range" (member "location" symbol)))) in
      let headings = List.filter (fun symbol -> member "kind" symbol = integer 3) symbols in
      check "the outline has the document's sections" (List.length headings >= 7);
      List.iter (fun heading ->
          let title = as_string (member "name" heading) in
          match List.assoc_opt (start heading) folds with
          | None -> check ("heading " ^ title ^ " folds") false
          | Some last ->
              List.iter (fun symbol ->
                  if member_opt "containerName" symbol = Some (String title) then
                    check (Printf.sprintf "%s lies inside the fold of %s" (as_string (member "name" symbol)) title)
                      (start heading < start symbol && start symbol <= last)) symbols) headings);
  (* A fact's member component is spelled like a command, so the boundary rule
     must not read [declare twice.def] as opening a declaration at [def]. *)
  run "a member component named like a command opens no declaration" (fun () ->
      let text = "theory Example where\ndef twice : α → α\nwhere twice x = x\ndeclare twice.def [simp]\nlemma a: shows ⊤ by truth\n" in
      let folds = Source_features.folding (Document_text.make (Source.make ~uri ~version:1 text)) |> as_array in
      let starts line = List.exists (fun f -> member "startLine" f = integer line) folds in
      check "the definition still folds over its equation" (starts 1);
      check "and the registration opens nothing" (not (starts 3)));
  run "searches cannot act on an invalidated generation" (fun () ->
      let state, source = check_text "theory Example where\nlemma pending: shows p ⇒ p by intro\n" in
      let params = at source "intro" in
      let reply = send state "graded/goals" params in
      let params = add ["generation", member "generation" reply] params in
      let found = send state "graded/search" (add ["query", String "pending"] params) in
      check "a search answers at the checked generation" (member "generation" found = member "generation" reply);
      let after = send state "graded/goals" params in
      check "a search changes no observations" (reply = after);
      let state, messages = Lsp_session.receive state (request "graded/checking" (add ["action", String "pause"] params)) in
      check "pausing publishes no replacement diagnostics" (not (List.exists (fun message ->
          member_opt "method" message = Some (String "textDocument/publishDiagnostics")) messages));
      check_eq "pausing keeps the checked observations and their generation" ~show:encode
        after (send state "graded/goals" params);
      let state, _ = Lsp_session.receive state (Lsp_json.notification "workspace/didChangeWatchedFiles"
          (Object ["changes", Array [Object ["uri", String uri; "type", integer 2]]])) in
      check_eq "saving an open document leaves its observations, since its buffer is what is checked" ~show:encode
        after (send state "graded/goals" params);
      let state, _ = Lsp_session.receive state (Lsp_json.notification "textDocument/didChange" (Object [
          "textDocument", Object ["uri", String uri; "version", integer 2];
          "contentChanges", Array [Object ["text", String (Source.text source)]]])) in
      check "paused document is not scheduled" (match Lsp_session.next state with _, None, _ -> true | _ -> false);
      check_eq "an invalidated paused document reports its pause" ~show:encode
        (String "paused") (send state "graded/goals" (at source "intro") |> member "state");
      let response = snd (Lsp_session.receive state (request "graded/search" (add ["query", String "pending"] params))) |> List.hd in
      check "stale search rejected" (member_opt "error" response <> None));
  run "positions inside nested blocks, cases and after a claim show the latest state there" (fun () ->
      let state, source = check_text {|
theory Example where
lemma nested: fixes p : prop assumes h: p shows p
proof
  {
    have copy: p by exact h
    note twice = copy

  }
  have inner: p
  proof
    have deep: p by exact h
    show p by exact deep
  qed
  show p by exact h
qed
lemma top: shows ⊤ ∧ ⊤
proof
  have ab: ⊤ by truth
  show ?thesis by (split; exact ab)
qed
lemma induction: fixes n : nat shows Prelude.Addition.plus_nat.add n Zero = n
proof (induct n)
  case (Suc k)
  have again: Prelude.Addition.plus_nat.add k Zero = k by exact Suc.IH
  show ?case by (simp add: Arithmetic.Natural.Addition.add_suc)
next
  case Zero
  show ?case by (simp add: Arithmetic.Natural.Addition.add_zero)
qed
lemma broken: fixes p : prop assumes h: p shows p
proof
  {
    have wrong: ⊥ by exact h
  }
  show p by exact h
qed

|} in
      let show = function text, phase -> Printf.sprintf "%S (%s)" text phase in
      let selection position = selected source (send state "graded/goals" position) in
      check_eq "the end of a step inside a block shows the state after it" ~show
        ("have copy: p by exact h", "after") (selection (after source "have copy: p by exact h"));
      check_eq "a blank line inside a block shows the latest completed step" ~show
        ("note twice = copy", "after") (selection (at source "\n  }\n  have inner"));
      check_eq "the end of a step in a nested proof shows the state after it" ~show
        ("have deep: p by exact h", "after") (selection (after source "have deep: p by exact h"));
      check_eq "the end of a nested proof's last step shows its result" ~show
        ("show p by exact deep", "after") (selection (after source "show p by exact deep"));
      check_eq "after a nested proof the enclosing claim is complete" ~show
        ("have inner: p\n  proof\n    have deep: p by exact h\n    show p by exact deep\n  qed", "after")
        (selection (after source "show p by exact deep\n  qed"));
      check_eq "a position inside a tactic shows its input" ~show
        ("exact deep", "before") (selection (at source "deep\n  qed"));
      let top = send state "graded/goals" (after source "have ab: ⊤ by truth") in
      check_eq "the end of a top-level claim shows the state after it, not its finalisation" ~show
        ("have ab: ⊤ by truth", "after") (selected source top);
      check "the new local fact is in scope there" (match array "goals" top with
          | goal :: _ -> List.exists (fun h -> member "name" h = String "ab") (array "assumptions" goal) | [] -> false);
      check_eq "the end of a claim in a case shows the state after it" ~show
        ("have again: Prelude.Addition.plus_nat.add k Zero = k by exact Suc.IH", "after") (selection (after source "by exact Suc.IH"));
      check_eq "the end of a failing line inside a block shows its failure" ~show
        ("exact h", "failed") (selection (after source "have wrong: ⊥ by exact h")));
  run "search is work-limited, deterministic, cancellable and reuses rendered statements" (fun () ->
      let text = "theory Example where\nlemma reflex: shows Zero = Zero by refl\nlemma target: shows ⊤\nproof\n  show ⊤ by truth\nqed\n" in
      let state, source = check_text text in
      let params = at source "show ⊤" in
      let params = add ["generation", member "generation" (send state "graded/goals" params)] params in
      let search state query = send state "graded/search" (add ["query", String query] params) in
      let first = search state "zzzz_nothing" in
      check_eq "an exhaustive search is complete" ~show:encode
        (Array [Bool true; integer 0]) (Array [member "complete" first; member "total" first]);
      let unreadable = snd (Lsp_session.receive state (request "graded/search" (add ["pattern", String "?x = ?x"] params))) in
      check "an unreadable pattern is refused as invalid parameters, saying how to write one"
        (match unreadable with
         | reply :: _ ->
             let error = member "error" reply in
             let message = as_string (member "message" error) in
             member "code" error = integer (-32602)
             && String.starts_with ~prefix:"The conclusion pattern could not be read: " message
             && Text.contains message "A conclusion pattern is a proposition"
         | [] -> false);
      check_eq "a statement word matches after statements were cached" ~show:encode
        (Array [String "Example.reflex"])
        (Array (List.filter_map (fun item -> if member "name" item = String "Example.reflex" then Some (member "name" item) else None)
                  (array "items" (search state "zero = zero"))));
      check_eq "repeating a search gives the same reply" ~show:encode
        (search state "zero = zero") (search state "zero = zero");
      let cancelled = snd (Lsp_session.receive ~cancelled:(fun id -> id = integer 1) (fst (check_text text))
          (request "graded/search" (add ["query", String "zzzz_nothing"] params))) in
      check_eq "a cancelled search answers RequestCancelled" ~show:encode
        (Object ["code", integer (-32800); "message", String "The search was cancelled."])
        (match cancelled with reply :: _ -> member "error" reply | [] -> Null);
      let hurried = fst (check_text ~search_work:0 text) in
      let partial = search hurried "zzzz_nothing" in
      check_eq "an exhausted work limit reports an incomplete, truncated search" ~show:encode
        (Array [Bool false; Bool true; Bool true])
        (Array [member "complete" partial; member "truncated" partial;
                Bool (String.starts_with ~prefix:"Every fact was searched by name, but the search reached its work limit"
                        (as_string (member "message" partial)))]);
      check_eq "a name match is found however little work remains for statements" ~show:encode
        (Array [Bool false; Bool true])
        (Array [member "complete" (search hurried "reflex");
                Bool (List.exists (fun item -> member "name" item = String "Example.reflex") (array "items" (search hurried "reflex")))]);
      (* Which statements a limited search reaches depends on the request
         alone: not on machine load, nor on what earlier searches rendered. *)
      let direct ?work renderings query = Proof_tools.search_context ?work renderings Queries.Plain ~theory:base
          ~abbreviations:[] ~fixed:[] ~goal:None ~local:[] {Proof_tools.default_query with text = query} in
      let warm = Proof_tools.renderings () in
      let full = direct ~work:max_int warm "zero" in
      check_eq "an unlimited search is complete" ~show:encode (Bool true) (member "complete" full);
      let beyond = Proof_tools.search_context warm Queries.Plain ~theory:base ~abbreviations:[]
          ~fixed:[] ~goal:None ~local:[] {Proof_tools.default_query with offset = max_int; limit = 20} in
      check_eq "a page beyond the integer boundary is empty and not truncated" ~show:encode
        (Array [Array []; Bool false; Bool true])
        (Array [member "items" beyond; member "truncated" beyond; member "complete" beyond]);
      check "the out-of-range page has no next offset" (member_opt "nextOffset" beyond = None);
      let cold = direct ~work:300 (Proof_tools.renderings ()) "zero" in
      check_eq "a limited search stops before the last statement" ~show:encode (Bool false) (member "complete" cold);
      check_eq "a limited search gives the same reply with every statement already rendered" ~show:encode
        cold (direct ~work:300 warm "zero");
      check_eq "a search within the default limit matches the unlimited search" ~show:encode
        full (direct warm "zero");
      let workers = 3 and ready = Atomic.make 0 in
      let searches = List.init workers (fun _ -> Domain.spawn (fun () ->
          let theory = Theory.with_scope base (Theory.scope base) in
          Atomic.incr ready;
          while Atomic.get ready < workers do Domain.cpu_relax () done;
          for _ = 1 to 2 do
            let result = Proof_tools.search_context warm Queries.Plain ~theory
                ~abbreviations:[] ~fixed:[] ~goal:None ~local:[] {Proof_tools.default_query with text = "zero"} in
            if result <> full then failwith "concurrent cache activity changed a fact search result"
          done)) in
      List.iter Domain.join searches;
      let p = Kernel.make_variable ("p", Kernel.prop_type) in
      let large = List.fold_left (fun body _ -> Syntax.make_implication (p, body)) p (List.init 1000 Fun.id) in
      let theorem = Kernel.assume ~context:(Kernel.Context.of_terms [p]) large in
      let searches ?(cancelled = fun () -> false) work =
        Proof_tools.search_context ~cancelled ~work (Proof_tools.renderings ()) Queries.Plain ~theory:base
          ~abbreviations:[] ~fixed:[] ~goal:None ~local:["large", [theorem]]
          {Proof_tools.default_query with text = "no_such_name"} in
      let baseline = ref 0 in
      ignore (searches ~cancelled:(fun () -> incr baseline; false) 0);
      let calls = ref 0 in
      let stopped = match searches ~cancelled:(fun () -> incr calls; !calls > !baseline) 100_000 with
        | _ -> false
        | exception Proof_tools.Cancelled -> true in
      check "cancellation is polled inside the large conclusion" (stopped && !calls > !baseline));
  run "editor messages are sentences that keep checker detail without internal names" (fun () ->
      let state, source = check_text "theory Example where\nlemma pending: shows p ⇒ p by (intro; assumption)\nnotepad proof\n  fix p : prop\nqed\n" in
      let show = encode in
      let error method_ params = match snd (Lsp_session.receive state (request method_ params)) with
        | reply :: _ -> member "message" (member "error" reply) | [] -> Null in
      check_eq "an expired observation asks for a refresh" ~show
        (String "This proof observation is out of date. Refresh the proof state.") (error "graded/goals" (add ["generation", integer 99] (at source "intro")));
      check_eq "an unsupported method is named" ~show
        (String "The server does not support graded/unknown.") (error "graded/unknown" (at source "intro")));
  run "structured observations expose chaining, calculations and independent cases" (fun () ->
      let state, source = check_text {|
theory Example where
lemma calculated: fixes p q r : prop assumes a : p = q and b : q = r shows p = r
proof -
  have first : p = q by exact a
  also have second : q = r by exact b
  finally show ?thesis by assumption
qed
lemma induction: fixes n : nat shows Prelude.Addition.plus_nat.add n Zero = n
proof (induct n)
  case (Suc k)
  show ?case by (simp add: Arithmetic.Natural.Addition.add_suc)
next
  case Zero
  show ?case by (simp add: Arithmetic.Natural.Addition.add_zero)
qed

|} in
      let calculation = report_after state source "also" |> member "context" |> member "calculation" in
      check "pending relation calculation is visible" (member "kind" calculation = String "relation" && List.length (array "theorems" calculation) = 1);
      let context = report_after state source "finally" |> member "context" in
      check "finally supplies a visible chained theorem" (List.length (array "chained" context) = 1);
      let cases = report_after state source "case (Suc k)" in
      check "case metadata follows reordered goals" (member "cases" (member "context" cases) = Array [String "Suc"; String "Zero"]);
      let goals = array "goals" cases in
      check "a pending sibling does not acquire the focused branch's hypothesis"
        (List.length goals = 2 && not (List.exists (fun h -> member "name" h = String "Suc.IH") (array "assumptions" (List.nth goals 1)))));
  run "observations render the syntax of their lexical proof context" (fun () ->
      let state, source = check_text {|
theory Example where
lemma local_syntax: shows Zero = Zero
proof
  notation zero_mark : "local_zero" at 1001 = Zero
  show ?thesis by refl
qed

|} in
      let reply = report state source "show ?thesis" in
      check "local notation reaches goal rendering" (match array "goals" reply with
        | goal :: _ -> member "text" (member "conclusion" goal) = String "local_zero = local_zero"
        | [] -> false));
  run "goal terms carry the occurrences their display resolves" (fun () ->
      let state, source = check_text {|
theory Example where
def identity : α → α
where identity x = x
lemma probe: shows ∀ n : nat. identity n = n
  by (simp add: identity.def)

|} in
      let reply = report state source "(simp add:" in
      let conclusion = match array "goals" reply with goal :: _ -> member "conclusion" goal | [] -> Null in
      let text = as_string (member "text" conclusion) in
      (* Offsets count UTF-16 code units: ∀ and ℕ are one unit, three bytes. *)
      let spanned start stop = List.find_opt (fun span ->
          member "start" span = integer start && member "end" span = integer stop) (array "spans" conclusion) in
      let entity kind name span = member_opt "entity" span = Some (Object ["kind", String kind; "name", String name]) in
      check "the display is the goal's text" (text = "∀(n : ℕ). identity n = n");
      check "a constant names its declaration"
        (match spanned 10 18 with Some span -> member "token" span = String "function" && entity "constant" "Example.identity" span | None -> false);
      check "a notation literal names its notation"
        (match spanned 0 1 with Some span -> member "token" span = String "operator" && entity "notation" "Foundation.universal" span | None -> false);
      check "a bound variable carries its type"
        (match spanned 19 20 with Some span -> member "token" span = String "variable" && member "type" span = String "ℕ" | None -> false);
      check "spans are in display order" (let starts = List.map (fun span -> as_integer (member "start" span)) (array "spans" conclusion) in
        starts = List.sort compare starts);
      let documentation = send state "graded/documentation" (Object [
          "textDocument", Object ["uri", String uri]; "kind", String "constant"; "name", String "Example.identity"]) in
      check "documentation presents a constant's signature"
        (signature (as_string (member "value" documentation)) = "Example.identity : α → α"));
  run "presumptions and lexical abbreviations remain visible in editor observations" (fun () ->
      let state, source = check_text {|
theory Example where
lemma delayed: shows Zero = Zero
proof
  let ?value = Zero
  presume h: ?value = ?value
  show ?thesis by exact h
  show Zero = Zero by refl
qed

|} in
      let reply = report_after state source "presume h: ?value = ?value" in
      let context = member "context" reply in
      check "presumption is a separate pending obligation"
        (member "state" reply = String "checked" && List.length (array "goals" reply) = 2
         && member "deferredGoals" context = Array [integer 2]);
      check "abbreviation preserves its name and rendered expansion"
        (match array "abbreviations" context with
         | [binding] -> member "name" binding = String "?value" && member "text" (member "term" binding) = String "Zero"
         | _ -> false);
      let delayed = report_after state source "show ?thesis by exact h" |> member "context" in
      check "deferred position follows completion of the main claim"
        (member "deferredGoals" delayed = Array [integer 1]);
      check "presumed fact is absent from its own proof context"
        (not (List.exists (fun fact -> member "name" fact = String "h") (array "facts" delayed))));
  run "notepad observations show forward context and real nested claims" (fun () ->
      let state, source = check_text {|
theory Example where
notepad proof
  fix p : prop
  assume h: p
  have copy: p by exact h
  note final_copy = copy
qed

|} in
      let outer = report state source "note final_copy" in
      check "forward context has no artificial truth goal"
        (member "state" outer = String "checked" && member "goals" outer = Array []
         && member "goalFree" (member "context" outer) = Bool true
         && member "enclosingClaim" (member "context" outer) = Null
         && member "cases" (member "context" outer) = Array []);
      let nested = report state source "exact h" in
      check "local claim has its actual proof obligation"
        (List.length (array "goals" nested) = 1 && member "goalFree" (member "context" nested) = Bool false);
      let incomplete, source = check_text "theory Example where\nnotepad proof\nfix p : prop\nassume h: p\nhave copy: p by exact h\n" in
      let partial = report incomplete source "have copy" in
      check "unfinished notepad retains observations without being accepted"
        (member "state" partial = String "failed" && array "observations" partial <> []));
  run "theorem collection definitions and completions retain their source origin" (fun () ->
      let state, source = check_text "theory Example where\nlemma initial: shows ⊤ by truth\nlemmas collection = initial\nlemma use: shows ⊤ by exact collection\n" in
      let locations = send state "textDocument/definition" (at source "collection\n") |> as_array in
      check "collection reference targets the binding rather than its input fact"
        (match locations with [location] ->
            member "line" (member "start" (member "range" location)) = integer 2 | _ -> false));
  run "editor tools share lexical proof syntax, term bindings and fact collections" (fun () ->
      let state, source = check_text {|
theory Example where
lemma reflex: shows Zero = Zero by refl
lemma truth_fact: shows ⊤ by truth
lemmas pair = reflex truth_fact
lemma stored: shows ∃n:nat. n = Zero by (witness Zero; refl)
lemma uses_context: shows ∃n:nat. n = Zero
proof
  notation local_zero : "local_zero" at 1001 = Zero
  let ?value = Zero
  note local_pair = pair
  show ?thesis by (witness (?value); refl)
qed
notepad proof
  fix p : prop
  assume local_h: p
  note copy = local_h
qed

|} in
      let params = at source "witness (?value)" in
      let before = send state "graded/goals" params in
      let params = add ["generation", member "generation" before] params in
      let matches = send state "graded/search" (add ["query", String "stored"; "pattern", String "?thesis"] params) |> array "items" in
      check "search expands the dynamic enclosing-claim binding" (List.length matches = 1);
      let locals = send state "graded/search" (add ["query", String "local_pair"] params) |> array "items" in
      check "search exposes executable member references for local bundles"
        (List.map (member "reference") locals = [String "local_pair(1)"; String "local_pair(2)"]
         && List.for_all (fun item -> member "local" item = Bool true) locals);
      let hover = send state "textDocument/hover" (at source "value);") |> member "contents" |> member "value" in
      check "abbreviation hover uses local notation" (signature (as_string hover) = "?value = local_zero");
      let completions = send state "textDocument/completion" (at source "value);") |> array "items" in
      check "abbreviation completion uses its own namespace"
        (List.exists (fun item -> member "label" item = String "value") completions
         && not (List.exists (fun item -> member "label" item = String "reflex") completions));
      check "tools leave the checked document snapshot unchanged" (send state "graded/goals" (at source "witness (?value)") = before);
      let local_hover = send state "textDocument/hover" (at source "local_h\nqed") in
      check "notepad local fact hover needs no enclosing goal" (local_hover <> Null);
      let local_completion = send state "textDocument/completion" (at source "local_h\nqed") |> array "items" in
      check "notepad completion includes local facts"
        (List.exists (fun item -> member "label" item = String "local_h") local_completion));
  run "a method macro is offered where a method is expected" (fun () ->
      let state, source = check_text {|
theory Example where
/// Proves reflexive equations.
method smart = simp | refl
lemma trivial: shows (Zero : nat) = Zero
by smart

|} in
      let items = send state "textDocument/completion" (at source "smart\n") |> array "items" in
      check "the macro is a completion, under its canonical name"
        (List.exists (fun item -> member "label" item = String "smart" && member "detail" item = String "Example.smart") items);
      let hover = send state "textDocument/hover" (at source "smart\n") |> member "contents" |> member "value" in
      check "and its documentation is its hover"
        (match hover with String text -> String.length text > 0 | _ -> false));
  run "obtains proofs expose checked continuation premises in the editor" (fun () ->
      let state, source = check_text {|
theory Example where
lemma zero_exists: obtains x : nat where x = Zero
proof
  show ?thesis by (rule that[of Zero]; refl)
qed

|} in
      let reply = report state source "show ?thesis" in
      let context = member "context" reply in
      check "obtains theorem is checked"
        (member "state" reply = String "checked");
      check "the continuation is an assumption, not an assumed witness"
        (List.exists (fun fact -> member "name" fact = String "that") (array "facts" context)
         && not (List.exists (fun variable -> member "name" variable = String "x") (array "variables" context))));
  run "named induction rules expose case names and premise roles through the editor" (fun () ->
      let state, source = check_text {|
theory Example where
lemmas natural_induction = nat.induct[case_names base step]
lemma addition: shows Prelude.Addition.plus_nat.add n Zero = n
proof (induct n using natural_induction)
  case (step k)
  show ?case by (simp (no_asm) only: Arithmetic.Natural.Addition.add_suc step.IH; refl)
next
  case base
  show ?case by (simp (no_asm) only: Arithmetic.Natural.Addition.add_zero; refl)
qed

|} in
      let reply = report_after state source "case (step k)" in
      check "the named induction proof checks" (member "state" reply = String "checked");
      check "the pane receives user-selected case names"
        (member "cases" (member "context" reply) = Array [String "step"; String "base"]);
      check "induction premises have their named IH bundle"
        (List.exists (fun fact -> member "name" fact = String "step.IH") (array "facts" (member "context" reply)));
      let range_text hover =
        let range = member "range" hover in
        let offset field = Source.offset source (Lsp_json.read_position (member field range)) in
        Source.slice (Source.range source (offset "start") (offset "end")) in
      List.iter (fun (needle, label) ->
          let hover = send state "textDocument/hover" (at source needle) in
          check_eq ("hover over " ^ label ^ " covers the dotted case fact") ~show:Fun.id "step.IH" (range_text hover);
          check ("hover over " ^ label ^ " shows the fact, not the case bundle")
            (not (String.starts_with ~prefix:"Bundle" (member "value" (member "contents" hover) |> as_string))))
        ["IH; refl", "its member"; "step.IH", "its case name"];
      check "completion after a case name's dot offers its members"
        (send state "textDocument/completion" (after source "Arithmetic.Natural.Addition.add_suc step.") |> array "items"
         |> List.exists (fun item -> member "label" item = String "step.IH"));
      check "case transformation has hover documentation"
        (send state "textDocument/hover" (at source "case_names") <> Null);
      check "case transformation is offered by completion"
        (send state "textDocument/completion" (at source "case_names") |> array "items"
         |> List.exists (fun item -> member "label" item = String "case_names")));
  run "proof-local bundles provide lexical notation and folding in editor snapshots" (fun () ->
      let state, source = check_text {|
theory Example where
lemma local: shows Zero = Zero
proof
  bundle Words where
    notation origin_word : "origin_mark" at 1001 = Zero
  end
  include Words
  show origin_mark = Zero by refl
qed

|} in
      let reply = report state source "show origin_mark" in
      check "local bundle proof checks" (member "state" reply = String "checked");
      let folds = send state "textDocument/foldingRange" (at source "bundle Words") |> as_array in
      let line = member "line" (member "position" (at source "bundle Words")) in
      check "the local bundle has a fold spanning its end"
        (List.exists (fun fold -> member "startLine" fold = line && as_integer (member "endLine" fold) = as_integer line + 2) folds));
  run "composed locale contexts expose their prefixed assumptions to editor tools" (fun () ->
      let state, source = check_text {|
theory Example where
locale Base = fixes p : prop assumes h: p
locale Pair = Left: Base p + Right: Base q + fixes p q : prop where
  lemma combined: shows p ∧ q
  proof
    show ?thesis by (split; (exact Left.h | exact Right.h))
  qed
end

|} in
      let reply = report state source "show ?thesis" in
      check "the composed context checks" (member "state" reply = String "checked");
      let context = member "context" reply in
      List.iter (fun label -> check ("the parent assumption " ^ label ^ " retains its prefix")
          (List.exists (fun fact -> member "name" fact = String label) (array "facts" context))) ["Left.h"; "Right.h"];
      check "inherited assumptions have local hover information"
        (send state "textDocument/hover" (at source "Left.h") <> Null));
  run "locale definition views have local types, navigation and interpreted completion" (fun () ->
      let state, source = check_text {|
theory Example where
locale Offset = fixes n : nat where
  def successor : nat where successor = Suc n
  lemma local: shows successor = Suc n
  proof show ?thesis by exact successor.def qed
end
interpretation One: Offset Zero by truth
lemma outside: shows One.successor = Suc Zero
proof show ?thesis by exact One.successor.def qed

|} in
      let reply = report state source "exact successor.def" in
      check "a local definition checks" (member "state" reply = String "checked");
      let hover = send state "textDocument/hover" (at source "successor = Suc n\n  proof") in
      check_eq "hover reports the type after supplying the locale parameters" ~show:Fun.id
        "Example.Offset.successor : ℕ\n// Expands to successor n"
        (signature (as_string (member "value" (member "contents" hover))));
      check "the definition's use navigates to its declaration"
        (send state "textDocument/definition" (at source "successor = Suc n\n  proof") |> as_array |> List.length = 1);
      check "interpreted terms appear in completion"
        (send state "textDocument/completion" (at source "One.successor = Suc Zero") |> array "items"
         |> List.exists (fun item -> member "label" item = String "One.successor"));
      let hover = send state "textDocument/hover" (at source "One.successor = Suc Zero") in
      check_eq "interpreted term hover uses its instantiated type" ~show:Fun.id
        "Example.One.successor : ℕ\n// Expands to Offset.successor Zero"
        (signature (as_string (member "value" (member "contents" hover)))));
  run "bundle completion hover and navigation respect locale and proof scopes" (fun () ->
      let state, source = check_text {|
theory Example where
locale Offset = fixes n : nat assumes baseline: n = n where
  def successor : nat where successor = Suc n
  bundle Equations where
    declare successor.def [simp]
    notation origin_word : "origin_mark" at 1001 = Zero
  end
  lemma local: shows successor = Suc n
  proof
    note Equations = successor.def
    include Equations
    show ?thesis by (simp (no_asm); refl)
  qed
end
interpretation One: Offset Zero by refl
lemma concrete: shows One.successor = Suc Zero
proof
  bundle Private where include One.Equations end
  include Private One.Equations
  show One.successor = Suc origin_mark by (simp (no_asm); refl)
qed
lemma later: shows ⊤
proof include One.Equations show ⊤ by truth qed

|} in
      let local = at source "Equations\n    show" in
      let hover = send state "textDocument/hover" local |> member "contents" |> member "value" |> as_string in
      check "include resolves the bundle even when a local fact has the same name"
        (contains hover "Bundle Example.Offset.Equations" && contains hover "Requires locale context Example.Offset"
         && contains hover "⊢" && contains hover "[simp]");
      let concrete = at source "One.Equations\n  show" in
      let completions = send state "textDocument/completion" concrete |> array "items" in
      check "include completion offers interpreted and proof-local bundles only"
        (List.exists (fun item -> member "label" item = String "One.Equations") completions
         && List.exists (fun item -> member "label" item = String "Private") completions
         && List.for_all (fun item -> member "kind" item = integer 9
            && member "detail" item <> String "Example.Offset.Equations") completions);
      let locations = send state "textDocument/definition" concrete |> as_array in
      let declaration = at source "bundle Equations" |> member "position" in
      check "interpreted bundles navigate to their source declaration" (match locations with
          | [location] -> member "line" (member "start" (member "range" location)) = member "line" declaration
          | _ -> false);
      let hover = send state "textDocument/hover" concrete |> member "contents" |> member "value" |> as_string in
      check "interpreted hover describes actual registrations and copied notation"
        (contains hover "Bundle Example.One.Equations" && contains hover "Theory scope"
         && contains hover "Notation: Example.Offset.origin_word" && not (contains hover "⊢"));
      let later = send state "textDocument/completion" (at source "One.Equations show ⊤") |> array "items" in
      check "proof-local bundle completion does not leak"
        (not (List.exists (fun item -> member "label" item = String "Private") later));
      let reply = report state source "show One.successor" in
      check "bundle proof checks" (member "state" reply = String "checked"));
  run "captured notation reaches editor snapshots and navigation" (fun () ->
      let state, source = check_text {|
theory Example where
locale Offset = fixes n : nat where
  def successor : nat where successor = Suc n
  bundle Words where
    notation base_word : "base_word" at 1001 = n
    notation successor_word : "successor_word" at 1001 = successor
    declare successor.def [simp]
  end
end
interpretation One: Offset Zero by truth
lemma concrete: shows One.successor = Suc Zero
proof
  include One.Words
  show successor_word = Suc base_word by (simp (no_asm); refl)
qed
lemma witness: shows ∃x:nat. x = Zero
proof include One.Words show ?thesis by (witness base_word; refl) qed
lemma local: fixes k : nat shows ∃x:nat. x = k
proof
  bundle Local where notation local_word : "local_word" at 1001 = k end
  include Local
  show ?thesis by (witness local_word; refl)
qed
lemma later: shows ∃x:nat. x = Zero
proof show ?thesis by (witness Zero; refl) qed

|} in
      let reply = report state source "show successor_word" in
      check "captured notation proof checks" (member "state" reply = String "checked");
      check "proof rendering uses the instantiated parameter notation"
        (contains (Graded_wire.Json.encode reply) "base_word");
      let hover = send state "textDocument/hover" (at source "One.Words\n  show")
        |> member "contents" |> member "value" |> as_string in
      check "bundle hover lists specialised notation identities"
        (contains hover "Example.One.base_word" && contains hover "Example.One.successor_word");
      let definition = send state "textDocument/definition" (at source "successor_word = Suc") |> as_array in
      check "captured definition views navigate to the underlying declaration" (match definition with
          | [location] -> member "line" (member "start" (member "range" location))
              = member "line" (member "position" (at source "def successor"))
          | _ -> false));
  run "pattern aliases have hover, completion, navigation and syntax entries" (fun () ->
      let state,source=check_text {|
theory Example where
/// A successor, binding its predecessor.
pattern Successor k : nat = Suc k
fun pred : nat → nat where pred (Successor k) = k | pred Zero = Zero
lemma computes: shows pred (Suc Zero) = Zero by simp
|} in
      let usage=at source "Successor k)" in
      let hover=send state "textDocument/hover" usage |> member "contents" |> member "value" |> as_string in
      check "alias hover shows its source" (String.starts_with ~prefix:"pattern Successor" (signature hover));
      let definitions=send state "textDocument/definition" usage |> as_array in
      check "alias definition points to its declaration" (definitions<>[]);
      let entries=send state "graded/syntax" usage |> as_array in
      check "syntax inspection lists the alias" (List.exists(fun entry->member "kind" entry=String "pattern alias") entries);
      let completions=send state "textDocument/completion" (after source "(Succe") |> array "items" in
      check "pattern completion is present" (List.exists(fun entry->member "label" entry=String "Successor") completions));
  run "type aliases hover, navigate, complete and annotate printed goals" (fun () ->
      let state, source = check_text {|theory Example where
/// A continuation carrier.
alias continuation α = (α → prop) → prop
lemma reflexive:
  fixes k : continuation nat
  shows k = k
by refl
|} in
      let usage = at source "continuation nat" in
      let hover = send state "textDocument/hover" usage |> member "contents" |> member "value" |> as_string in
      check "hover describes the alias" (contains hover "alias Example.continuation α =");
      check "hover instantiates the expansion" (contains hover "(ℕ → prop) → prop");
      check "definition points to alias declaration" (send state "textDocument/definition" usage |> as_array <> []);
      let completion = send state "textDocument/completion" (after source "fixes k : cont") |> array "items" in
      check "type alias completes" (List.exists (fun item -> member "label" item = String "continuation") completion);
      let reply = report state source "by refl" in
      let variables = array "goals" reply |> List.concat_map (array "variables") in
      check "goal types contract to aliases" (List.exists (fun variable ->
          contains (member "type" variable |> member "text" |> as_string) "continuation ℕ") variables);
      check "printed spans retain the substituted expansion" (List.exists (fun variable ->
          array "spans" (member "type" variable) |> List.exists (fun span ->
              member_opt "expansion" span = Some (String "(ℕ → prop) → prop"))) variables));
  finish ()
