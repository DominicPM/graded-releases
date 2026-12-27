(** An application that names a constant where notation in scope would
    display it is hinted, as information, with the display to write, and a
    function written as a lambda that the display writes as an operator
    section with a placeholder is hinted with the section. *)
open Graded
open Graded_editor
open Check

let foundation = Foundation.create (Bootstrap.create ())

let operations = {|
/// Disjunction by another name.
def plus : prop → prop → prop where plus p q = (p ∨ q)
/// Conjunction by one name.
def meet : prop → prop → prop where meet p q = (p ∧ q)
/// Implication by another name.
def join : prop → prop → prop where join p q = (p ⇒ q)
notation addition : infixl "+" at 8 = plus
notation meeting : infixl "⊙" at 8 = meet
notation joining : infixl "⊙" at 8 = join
|}

(* The notation hints that checking [body] after [operations] reports. *)
let hints body =
  let checked = success (check_document foundation ("/// Hints.\ntheory Hints where\n" ^ operations ^ body)) in
  List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
  |> List.filter (fun (hint : Diagnostic.t) -> hint.code = Diagnostic.Notation_available)

(* The source of a hint with its fix applied. *)
let fixed_source (hint : Diagnostic.t) =
  let text = Source.text hint.primary.source in
  List.fold_left (fun text (edit : Diagnostic.edit) ->
      String.sub text 0 edit.range.start ^ edit.replacement
      ^ String.sub text edit.range.stop (String.length text - edit.range.stop))
    text (match hint.suggestions with [{edits; _}] -> List.rev edits | _ -> [])

let () =
  run "a fix keeps the line breaks of a term that spans lines" (fun () ->
      let statement = "lemma broken:\n  shows plus\n      (p ∧ q)\n      r ⇒ ⊤\n  by (intro; truth)\n" in
      match hints statement with
      | [hint] ->
          check_eq "the fix writes the display's tokens with the term's line breaks" ~show:Fun.id
            "(p ∧ q) +\n      r" (match hint.suggestions with [{edits = [edit]; _}] -> edit.replacement | _ -> "");
          let checked = success (check_document foundation (fixed_source hint)) in
          check "the fixed source checks without notation hints"
            (List.for_all (fun (result : Theory_document.result) ->
                 not (List.exists (fun (hint : Diagnostic.t) -> hint.code = Diagnostic.Notation_available) result.warnings))
                checked.results)
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a fix breaks a line it would make longer than the limit" (fun () ->
      let group = "(proposition_one ∧ proposition_two ∧ proposition_three ∧ proposition_four ∧ proposition_five ∧ proposition_six)" in
      let statement = "lemma wide:\n  shows plus\n      " ^ group ^ "\n      r ⇒ ⊤\n  by (intro; truth)\n" in
      match hints statement with
      | [hint] ->
          let source = fixed_source hint in
          let lines = String.split_on_char '\n' source in
          let characters line = String.fold_left (fun n c -> if Char.code c land 0xC0 = 0x80 then n else n + 1) 0 line in
          check "no line is over the limit" (List.for_all (fun line -> characters line <= 120) lines);
          let statement_text =
            let start = Option.get (Text.find source "  shows") in
            String.sub source start (Option.get (Text.find ~from:start source "⇒ ⊤") + String.length "⇒ ⊤" - start) in
          check_eq "the display is written, broken at a blank" ~show:Fun.id
            "  shows (proposition_one ∧ proposition_two ∧ proposition_three ∧ proposition_four ∧ proposition_five ∧\n\
             \      proposition_six) +\n      r ⇒ ⊤" statement_text;
          let checked = success (check_document foundation source) in
          check "the fixed source checks without notation hints"
            (List.for_all (fun (result : Theory_document.result) ->
                 not (List.exists (fun (hint : Diagnostic.t) -> hint.code = Diagnostic.Notation_available) result.warnings))
                checked.results)
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a hint keeps the grouping the source wrote" (fun () ->
      (* The statement as the hint's fix leaves it. *)
      let fixed (hint : Diagnostic.t) =
        let text = Source.text hint.primary.source in
        match hint.suggestions with
        | [{edits = [edit]; _}] ->
            String.sub text 0 edit.range.start ^ edit.replacement
            ^ String.sub text edit.range.stop (String.length text - edit.range.stop)
        | _ -> text in
      List.iter (fun (written, grouped) ->
          match hints ("lemma grouped: shows " ^ written ^ "\n") with
          | [hint] -> check ("the fix keeps the parentheses of " ^ written) (contains (fixed hint) ("shows " ^ grouped))
          | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false)
        ["(plus p q) ⇒ p + q by (intro; assumption)", "(p + q) ⇒ p + q";
         "(¬(a = b)) ⇔ a ≠ b by (intro; refl)", "(a ≠ b) ⇔ a ≠ b"]);
  run "a constant applied by name where its notation is in scope is hinted" (fun () ->
      match hints {|
lemma raw: shows plus p q ⇒ p + q by (intro; assumption)
|} with
      | [hint] ->
          check "lies on the application" (Source.slice hint.primary = "plus p q");
          check_eq "names the display and the notation" ~show:Fun.id
            "write “p + q” with the notation Hints.addition rather than applying plus by name" hint.message;
          check "is information" (hint.severity = Diagnostic.Information);
          let json = Lsp_json.diagnostic ~related:false hint in
          check "an editor receives a hint" (Graded_wire.Json.field "severity" Graded_wire.Json.as_integer json = 4);
          check "the needed text is not faded" (Graded_wire.Json.member_opt "tags" json = None)
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a hint writes the abbreviations the source wrote, not their values" (fun () ->
      let replacements body = List.concat_map (fun (hint : Diagnostic.t) ->
          List.concat_map (fun (suggestion : Diagnostic.suggestion) ->
              List.map (fun (edit : Diagnostic.edit) -> edit.replacement) suggestion.edits) hint.suggestions) (hints body) in
      check_eq "a proof's, applied and polymorphic ones, the claim's and a calculation's" ~show:(String.concat " / ")
        ["(· ∧ q)"; "?both + r"; "?on r + p"; "?same p + q"; "?thesis + p"; "... + q"]
        (replacements {|
lemma abbreviated: fixes p q r : prop shows (p ∧ q ∧ r) = (p ∧ q ∧ r)
proof -
  let ?both = p ∧ q ∧ r
  let ?on = λs. s ∧ q
  let ?same = λx. x
  have plus ?both r ⇒ ?both + r by (intro; assumption)
  have plus (?on r) p ⇒ ?on r + p by (intro; assumption)
  have plus (?same p) q ⇒ ?same p + q by (intro; assumption)
  have plus ?thesis p ⇒ ?thesis + p by (intro; assumption)
  have (p ∧ q) = (p ∧ q) by refl
  also have plus ... q = ... + q by refl
  show ?thesis by refl
qed
|}));
  run "the widest application of a spine is hinted once" (fun () ->
      match hints {|
lemma nested: shows plus (plus p q) r ⇒ p + q + r by (intro; assumption)
|} with
      | [hint] -> check "lies on the whole application" (Source.slice hint.primary = "plus (plus p q) r")
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a name in backticks where its symbol is in scope is hinted across its operands" (fun () ->
      match hints {|
lemma backticked: shows p `plus` q ⇒ p + q by (intro; assumption)
|} with
      | [hint] ->
          check "lies on the operator and its operands" (Source.slice hint.primary = "p `plus` q");
          check "names the display" (contains hint.message "“p + q”")
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "the notation itself and an application it cannot write are not hinted" (fun () ->
      check "written with the notation" (hints "lemma written: shows p + q ⇒ p + q by (intro; assumption)\n" = []);
      check "applied to too few operands" (hints "lemma partial: shows plus p = plus p by (intro; refl)\n" = []));
  run "an ambiguous notation is not hinted" (fun () ->
      check "both readings of ⊙ are well typed" (hints "lemma ambiguous: shows meet p q ⇒ meet p q by (intro; assumption)\n" = []));
  run "a class operation's own defining equations are not hinted" (fun () ->
      check "the instance defines the operation it writes" (hints {|
/// Carriers with a combination.
class combining α where
  combine : α → α → α
notation combination : infixl "⊕" at 8 = combine
/// Propositions combine by conjunction.
instance combining prop where
  def combine : prop → prop → prop where
    combine p q = (p ∧ q)
by truth
|} = []);
      match hints {|
/// Carriers with a combination.
class combining α where
  combine : α → α → α
notation combination : infixl "⊕" at 8 = combine
/// Propositions combine by conjunction.
instance combining prop where
  def combine : prop → prop → prop where
    combine p q = (p ∧ q)
by truth
lemma combined: shows combine p q ⇒ p ⊕ q by (intro; assumption)
|} with
      | [hint] -> check "a later use names the display" (contains hint.message "“p ⊕ q”")
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "an instantiation the notation can write is hinted" (fun () ->
      match hints {|
lemma same: shows x = x by (intro; refl)
lemma instantiated: shows ⊤ using same[of (plus p q)] by truth
|} with
      | [hint] ->
          check_eq "lies within the instantiation's parentheses" ~show:Fun.id "plus p q" (Source.slice hint.primary);
          check "names the display to write there" (contains hint.message "“p + q”")
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "notation the position cannot use is not hinted" (fun () ->
      check "hidden in a locale's context" (hints {|
locale Hiding = fixes r : prop
context Hiding where
  hide notation Hints.addition
  lemma hidden: shows plus p r ⇒ plus p r by (intro; assumption)
end
|} = []);
      check "hidden in a namespace" (hints {|
namespace Hidden where
  hide notation Hints.addition
  lemma hidden: shows plus p q ⇒ plus p q by (intro; assumption)
end
|} = []);
      check "in a bundle not included" (hints {|
/// Exclusive disjunction by name.
def differ : prop → prop → prop where differ p q = (p ⇔ ¬q)
bundle Differing where
  notation differing : infixl "⊻" at 8 = differ
end
lemma excluded: shows differ p q ⇒ differ p q by (intro; assumption)
|} = []));
  run "a display that reads otherwise where it would be written is not hinted" (fun () ->
      let relation = {|
/// A point's conjunction with a proposition, compared with a value.
def holds_at : prop → prop → prop → prop where holds_at p x y = ((p ∧ x) = y)
notation holding : p:1000 "(" x:0 ")" "=" y:7 at 6 = holds_at p x y
lemma same: shows x = x by (intro; refl)
|} in
      check "an untyped binder also reads p(q) = y as an equation"
        (hints (relation ^ "lemma untyped: shows ⊤ using same[of (λp y. holds_at p q y)] by truth\n") = []);
      (match hints (relation ^ "lemma typed: shows ⊤ using same[of (λ(p : prop) y. holds_at p q y)] by truth\n") with
       | [hint] -> check_eq "a typed binder reads it one way" ~show:Fun.id
                     "write “p(q) = y” with the notation Hints.holding rather than applying holds_at by name" hint.message
       | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
      match hints (relation ^ "lemma operand: fixes p : prop shows holds_at p q r = s ⇒ (p(q) = r) = s by (intro; assumption)\n") with
      | [hint] -> check "an operand that must be parenthesised is named so" (contains hint.message "“(p(q) = r)”")
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  let relation = {|
/// Two values are related when they are equal.
def below : α → α → prop where below x y = (x = y)
notation lower : infix "⊑" at 50 = below
/// Removal of a proposition from another.
def remove : prop → prop → prop where remove p q = (p ∧ ¬q)
notation removal : infixl "⊖" at 8 = remove
/// A function applied to a value.
def apply_to : α → (α → β) → β where apply_to x f = f x
notation application : infixl "▷" at 7 = apply_to
lemma same: shows x = x by (intro; refl)
|} in
  let section_message section lambda =
    Printf.sprintf "write “%s” as a placeholder section rather than the lambda “%s”" section lambda in
  let sectioned source = match hints (relation ^ "lemma sectioned: shows ⊤ using same[of (" ^ source ^ ")] by truth\n") with
    | [hint] -> Some hint
    | _ -> None in
  run "a lambda that the display writes as a section is hinted" (fun () ->
      (match sectioned "λx. x ⊑ q" with
       | Some hint ->
           check_eq "names the section and the lambda" ~show:Fun.id (section_message "(· ⊑ q)" "λx. x ⊑ q") hint.message;
           check_eq "lies on the lambda within its parentheses" ~show:Fun.id "(λx. x ⊑ q)" (Source.slice hint.primary);
           check "is information" (hint.severity = Diagnostic.Information)
       | None -> check "a hint for the open left operand" false);
      (match sectioned "λy. a ⊖ y" with
       | Some hint -> check_eq "the open right operand" ~show:Fun.id (section_message "(a ⊖ ·)" "λy. a ⊖ y") hint.message
       | None -> check "a hint for the open right operand" false);
      (match sectioned "λp. p ⊖ a ⊖ b" with
       | Some hint -> check_eq "a chain of the operator" ~show:Fun.id (section_message "(· ⊖ a ⊖ b)" "λp. p ⊖ a ⊖ b") hint.message
       | None -> check "a hint for a chain" false);
      (match sectioned "\\x. x ⊑ q" with
       | Some hint -> check "the backslash spelling is a lambda too" (contains hint.message "“(· ⊑ q)”")
       | None -> check "a hint for the backslash spelling" false);
      match hints (relation ^ "lemma bare: shows ⊤ using same[of ((λx.\n  x ⊑ q))] by truth\n") with
      | [hint] ->
          check_eq "a lambda in several parentheses and lines is replaced with them" ~show:Fun.id "((λx.\n  x ⊑ q))" (Source.slice hint.primary);
          check "its blanks are collapsed in the message" (contains hint.message "“λx. x ⊑ q”")
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a lambda over a class operation at a variable carrier is hinted" (fun () ->
      match hints {|
/// Carriers with a combination.
class combining α where
  combine : α → α → α
notation combination : infixl "⊕" at 8 = combine
lemma same: shows x = x by (intro; refl)
lemma carried: fixes α : combining and v : α shows ⊤ using same[of (λx. x ⊕ v)] by truth
|} with
      | [hint] -> check_eq "the section need not name the carrier's dictionary" ~show:Fun.id
                    (section_message "(· ⊕ v)" "λx. x ⊕ v") hint.message
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a lambda that is no section is not hinted" (fun () ->
      check "the variable is both operands" (sectioned "λx. x ⊖ x" = None);
      check "the variable is also within an operand" (sectioned "λx. x ⊖ (x ⊖ a)" = None);
      check "the variable is not an operand of the outermost operator" (sectioned "λx. (x ⊖ a) ⊑ b" = None);
      check "a typed binder" (sectioned "λ(x : prop). x ⊖ a" = None);
      check "a binder written with a type" (sectioned "λx : prop. x ⊖ a" = None);
      check "an evaluation of the variable" (sectioned "λf. f p" = None);
      check "a constant's application by name that no notation writes" (sectioned "λx. x ⊖ a ∨ x" = None);
      check "several binders" (sectioned "λx y. x ⊖ y" = None);
      check "a body without the variable" (sectioned "λx. a ⊖ b" = None);
      check "a section written already" (sectioned "· ⊖ a" = None && hints (relation ^ "lemma written: shows ⊤ using same[of (· ⊖ a)] by truth\n") = []));
  run "a lambda over an abbreviation is not hinted with what it stands for" (fun () ->
      let abbreviated operand = hints (relation ^ {|
lemma local: fixes q : prop shows ⊤
proof -
  let ?c = q ⊖ q
  show ?thesis using same[of (λp. p ⊖ |} ^ operand ^ {|)] by truth
qed
|}) in
      check "the operand written out is hinted" (List.length (abbreviated "q") = 1);
      check "the operand abbreviated is not" (abbreviated "?c" = []));
  run "a lambda whose section would read otherwise is not hinted" (fun () ->
      check "a binder of a notation is no lambda" (hints (relation ^ "lemma binder: shows ∀p. p ⊖ a ⇒ p ⊖ a by (intro; assumption)\n") = []);
      check "an application of a lambda to its operand"
        (List.length (hints (relation ^ "lemma applied: shows ⊤ using same[of ((λx. x ⊖ a) p)] by truth\n")) = 1);
      check "a free variable the section would capture is read as written"
        (match hints (relation ^ "lemma hygienic: fixes x : prop shows ⊤ using same[of (λy. x ⊖ y)] by truth\n") with
         | [hint] -> contains hint.message "“(x ⊖ ·)”"
         | _ -> false));
  run "a section in notation out of scope is not hinted" (fun () ->
      check "hidden in a namespace" (hints (relation ^ {|
namespace Hidden where
  hide notation Hints.removal
  lemma hidden: shows ⊤ using same[of (λp. remove p q)] by truth
end
|}) = []);
      check "in a bundle not included" (hints {|
/// Exclusive disjunction by name.
def differ : prop → prop → prop where differ p q = (p ⇔ ¬q)
bundle Differing where
  notation differing : infixl "⊻" at 8 = differ
end
lemma same: shows x = x by (intro; refl)
lemma excluded: shows ⊤ using same[of (λp. differ p q)] by truth
|} = []));
  run "a lambda that names its operator is hinted with the section, once" (fun () ->
      match hints (relation ^ "lemma named: shows ⊤ using same[of (λp. remove p q)] by truth\n") with
      | [hint] ->
          check "the lambda is replaced, not the application within it" (Source.slice hint.primary = "(λp. remove p q)");
          check_eq "names the section" ~show:Fun.id (section_message "(· ⊖ q)" "λp. remove p q") hint.message
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "an application within a lambda that is no section is hinted alone" (fun () ->
      match hints (relation ^ "lemma within: shows ⊤ using same[of (λp. remove p q ∧ p)] by truth\n") with
      | [hint] -> check "the application is hinted" (contains hint.message "rather than applying remove by name")
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a term written with notation that another in scope writes more of is hinted, with its fix" (fun () ->
      match hints "lemma differ: shows ¬(a = b) ⇔ a ≠ b by (intro; refl)\n" with
      | [hint] ->
          check_eq "lies on the negation and what it negates" ~show:Fun.id "¬(a = b)" (Source.slice hint.primary);
          check_eq "names the display and both notations" ~show:Fun.id
            "write “a ≠ b” with the notation Foundation.inequality, which writes more of the term than Foundation.negation"
            hint.message;
          check "the fix writes the display in its place"
            (List.map (fun (suggestion : Diagnostic.suggestion) ->
                 List.map (fun (edit : Diagnostic.edit) -> Source.slice edit.range, edit.replacement) suggestion.edits)
               hint.suggestions = [["¬(a = b)", "a ≠ b"]])
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a notation of the library's own that writes more of a term is hinted the same way" (fun () ->
      let membership = {|
/// Membership of a predicate.
def member : α → (α → prop) → prop where member x s = s x
notation membership : infix "∈" at 6 = member
notation nonmembership : left:7 "∉" right:7 at 6 = ¬member left right
|} in
      match hints (membership ^ "lemma outside: shows ¬(x ∈ s) ⇔ x ∉ s by (intro; refl)\n") with
      | [hint] -> check_eq "the display" ~show:Fun.id "¬(x ∈ s)" (Source.slice hint.primary);
          check "names it" (contains hint.message "“x ∉ s” with the notation Hints.nonmembership")
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a notation headed by a conjunction writes its operands, not the conjunction of them" (fun () ->
      let bounded = {|
/// A proposition, as it bounds another.
def bounded : prop → prop where bounded p = p
notation inclusion : left:7 "≼" right:7 at 6 = bounded left ∧ (left ⇒ right)
|} in
      check "a conjunction of two written with it is not hinted"
        (hints (bounded ^ "lemma both: shows p ≼ q ∧ r ≼ q ⇔ p ≼ q ∧ r ≼ q by (intro; refl)\n") = []);
      (* The chain and its first conjunct, written with the notation, begin
         at the same place. *)
      check "nor a chain of conjunctions whose first alone is written with it"
        (hints (bounded ^ "lemma first: shows p ≼ q ∧ r ∧ ¬s ∧ t ⇔ p ≼ q ∧ r ∧ ¬s ∧ t by (intro; refl)\n") = []);
      let guarded = {|
/// A proposition, as it guards another.
def guard : prop → prop where guard p = p
/// A proposition, as it releases another.
def release : prop → prop where release p = p
notation guarded : "⟪" g:0 "⟫" "(" x:0 ")" at 1001 = g ∧ guard x
notation released : "⟪" g:0 ";" h:0 "⟫" "(" x:0 ")" at 1001 = release (g ⇒ h ⇒ x)
|} in
      check "nor a conjunction whose first operand a closed notation headed by it writes"
        (hints (guarded ^ "lemma closed: shows ⟪p⟫(q) ∧ ⟪p; q⟫(r) ⇔ ⟪p⟫(q) ∧ ⟪p; q⟫(r) by (intro; refl)\n") = []);
      (* The source's text begins and ends with a parenthesis, but is no
         group: the display takes none. *)
      match hints (bounded ^ "lemma spelled: shows (bounded p) ∧ (p ⇒ q) ⇔ p ≼ q by (intro; refl)\n") with
      | [hint] ->
          check "the fix writes the display alone in the conjunction's place"
            (List.map (fun (suggestion : Diagnostic.suggestion) ->
                 List.map (fun (edit : Diagnostic.edit) -> Source.slice edit.range, edit.replacement) suggestion.edits)
               hint.suggestions = [["(bounded p) ∧ (p ⇒ q)", "p ≼ q"]])
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a display that leaves open a type the source's ascription fixed is not hinted" (fun () ->
      (* The display writes the binder without its type. Where nothing else
         fixes that type, the term it reads as has a type of its own, not the
         type variable the context fixes, so the fix would change the claim. *)
      let within have = Printf.sprintf {|
lemma ascribed:
  fixes y : α
  shows y = y ⇒ y = y
proof -
  have %s ⇒ y = y ⇒ y = y
    by (intro; assumption)
  show ?thesis
    by (intro; assumption)
qed
|} have in
      check "an ascription that alone fixes the type keeps the negation"
        (hints (within "¬((λx : α. x) = (λx : α. x))") = []);
      match hints (within "¬((λx : α. x) = (λx. y))") with
      | [hint] ->
          check_eq "one the rest of the term fixes is still hinted" ~show:Fun.id
            "write “(λx. x) ≠ (λx. y)” with the notation Foundation.inequality, which writes more of the term than \
             Foundation.negation" hint.message
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "a negation that no wider notation writes is not hinted" (fun () ->
      check "of a conjunction" (hints "lemma neither: shows ¬(p ∧ q) ⇔ ¬(p ∧ q) by (intro; refl)\n" = []);
      check "of an equivalence, which ≠ does not write" (hints "lemma nonequivalent: shows ¬(p ⇔ q) ⇔ ¬(p ⇔ q) by (intro; refl)\n" = []);
      check "of a variable" (hints "lemma plain: shows ¬p ⇔ ¬p by (intro; refl)\n" = []));
  run "a checked command keeps no written application" (fun () ->
      let checked = success (check_document foundation ("theory Kept where\n" ^ operations
                                                        ^ "lemma raw: shows plus p q ⇒ p + q by (intro; assumption)\n")) in
      check "no result retains one"
        (List.for_all (fun (result : Theory_document.result) ->
             not (List.exists Notation_availability.written result.occurrences)) checked.results));
  run "a name qualified more than its scope needs is hinted with the shorter spelling" (fun () ->
      let named body =
        let checked = success (check_document foundation
            ("/// Hints.\ntheory Hints where\n/// The identity on propositions.\ndef other : prop → prop where other p = p\n" ^ body)) in
        List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
        |> List.filter (fun (hint : Diagnostic.t) -> hint.code = Diagnostic.Name_shorter) in
      (match named "lemma long: shows Hints.other p ⇒ other p by (intro; assumption)\n" with
       | [hint] ->
           check "lies on the name" (Source.slice hint.primary = "Hints.other");
           check_eq "names the spelling" ~show:Fun.id
             "write “other”, which names the same constant here, rather than “Hints.other”" hint.message;
           check "is advice" (Diagnostic.presentation hint.code = Diagnostic.Advice);
           check "its fix writes the spelling"
             (List.exists (fun (fix : Diagnostic.suggestion) ->
                  List.exists (fun (edit : Diagnostic.edit) -> edit.replacement = "other") fix.edits) hint.suggestions)
       | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
      check "a binder that would capture the spelling keeps the qualified name"
        (named "lemma bound: shows (λother. Hints.other other) = (λother. Hints.other other) by refl\n" = []);
      check "the shortest spelling is not hinted" (named "lemma short: shows other p ⇒ other p by (intro; assumption)\n" = []));
  run "a fact cited with a name qualified more than its scope needs is hinted with the shorter spelling" (fun () ->
      let theory body = "/// Hints.\ntheory Hints where\n/// The identity on propositions.\ndef other : prop → prop where other p = p\n\
                         /// Unfolding it.\nlemma unfold: shows other p ⇔ p by (simp add: other.def)\n" ^ body in
      let named body =
        let checked = success (check_document foundation (theory body)) in
        List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
        |> List.filter (fun (hint : Diagnostic.t) -> hint.code = Diagnostic.Name_shorter) in
      let fixes hints = List.concat_map (fun (hint : Diagnostic.t) ->
          List.concat_map (fun (fix : Diagnostic.suggestion) ->
              List.map (fun (edit : Diagnostic.edit) -> Source.slice edit.range, edit.replacement) fix.edits) hint.suggestions) hints in
      let cited = "lemma simplified: shows other p ⇔ p by (simp add: Hints.other.def)\n\
                   lemma expression: shows other p ⇔ p using Hints.unfold by simp\n" in
      (match named cited with
       | [method_; expression] as hints ->
           check_eq "names the spelling" ~show:Fun.id
             "write “other.def”, which names the same fact here, rather than “Hints.other.def”" method_.message;
           check "is advice" (Diagnostic.presentation method_.code = Diagnostic.Advice);
           check "lies on the name in a fact expression" (Source.slice expression.primary = "Hints.unfold");
           check_eq "each fix writes the shorter spelling" ~show:(fun pairs -> String.concat "; " (List.map (fun (a, b) -> a ^ " -> " ^ b) pairs))
             ["Hints.other.def", "other.def"; "Hints.unfold", "unfold"] (fixes hints);
           check "the fixed theory checks without the hints"
             (named "lemma simplified: shows other p ⇔ p by (simp add: other.def)\n\
                     lemma expression: shows other p ⇔ p using unfold by simp\n" = [])
       | found -> check (Printf.sprintf "two hints, got %d" (List.length found)) false);
      check "a name a local fact takes keeps its qualifier"
        (named "lemma captured: shows other p ⇔ p\nproof -\n  have unfold: ⊤\n    by truth\n  show ?thesis\n    using Hints.unfold\n    by simp\nqed\n" = []);
      check "the shortest spelling is not hinted" (named "lemma short: shows other p ⇔ p using unfold by simp\n" = []));
    run "a hint that cannot be computed is dropped and cancellation still propagates" (fun () ->
      let source = Source.make ~uri:"memory:///advisory.grd" ~version:0 "x" in
      let failure = Diagnostic.error ~code:Diagnostic.Declaration_failed ~phase:Diagnostic.Parsing (Source.range source 0 1) "too large to lex" in
      check "a lexer failure leaves no hint" (Theory_document.advisory (fun () -> raise (Lexer.Error failure)) = []);
      check "any other failure leaves no hint" (Theory_document.advisory (fun () -> invalid_arg "String.sub") = []);
      check "hints computed are kept" (Theory_document.advisory (fun () -> [failure]) = [failure]);
      check "cancellation propagates"
        (match Theory_document.advisory (fun () -> raise Control_exception.Cancelled) with
         | _ -> false | exception Control_exception.Cancelled -> true);
      check "an exhausted budget propagates"
        (match Theory_document.advisory (fun () -> Control_exception.exceeded "steps") with
         | _ -> false | exception Control_exception.Resource_limit _ -> true));
  finish ()
