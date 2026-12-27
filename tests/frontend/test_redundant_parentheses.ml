(** Grouping parentheses that a fragment reads the same without are hinted,
    as information, with their removal as the fix: decided by reading the
    fragment again without them, so precedence, associativity, the reach of
    binders and the parentheses that are syntax of their own all count. Those
    a reader needs, who knows only the conventional relative precedence of
    operators, are not hinted. *)
open Graded
open Graded_editor
open Check

let foundation = Foundation.create (Bootstrap.create ())

let operations = {|
/// Disjunction by another name.
def plus : prop → prop → prop where plus p q = p ∨ q
/// Conjunction by another name.
def times : prop → prop → prop where times p q = p ∧ q
/// Implication by another name.
def power : prop → prop → prop where power p q = p ⇒ q
notation addition : infixl "+" at 65 = plus
notation multiplication : infixl "*" at 70 = times
notation exponentiation : infixr "^" at 75 = power
notation subtraction : infixl "-" at 65 = times
notation remainder : infixl "mod" at 70 = plus
notation equivalence : infix "≈" at 6 = power
/// A pair of propositions, conjoined.
def pair : prop → prop → prop where pair p q = p ∧ q
notation pairing : "(" a:0 "," b:0 ")" at 1001 = pair a b
notation nothing : "(" ")" at 1001 = ⊤
/// A proposition's magnitude.
def magnitude : prop → prop where magnitude p = p
notation magnitude : "|" p:0 "|" at 1001 = magnitude p
notation dual : prefix "†" at 60 = magnitude
notation flip : prefix "flip" at 60 = magnitude
notation embedding : prefix "↑" at 999 = magnitude
notation judgement : p:7 "⊩" q:7 "▪" at 6 = power p q
/// A proposition updated at another to a third, conjoined.
def update : prop → prop → prop → prop where update f x y = f ∧ x ∧ y
notation update : f:1001 "(" x:0 ":=" y:0 ")" at 1001 = update f x y
/// A proposition indexed by another, conjoined.
def index : prop → prop → prop where index f x = f ∧ x
notation subscript : f:1001 "[" x:0 "]" at 1001 = index f x
notation evaluation : p:1000 "(" q:0 ")" "!" at 6 = power p q
lemma same: shows x = x by (intro; refl)
|}

(* The parenthesis hints that checking [body] after [operations] reports. *)
let hints body =
  let checked = success (check_document foundation ("/// Hints.\ntheory Hints where\n" ^ operations ^ body)) in
  List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
  |> List.filter (fun (hint : Diagnostic.t) -> hint.code = Diagnostic.Syntax_redundant_parentheses)

let hinted body = List.map (fun (hint : Diagnostic.t) -> Source.slice hint.primary) (hints body)

let prefix = "def d : prop → prop → prop → prop where d p q r = "

let definition body = prefix ^ body ^ "\n"

(* A definition beside list-like operators of a family of their own. *)
let lists body = "namespace Lists where\nnotation cons : infixr \"#\" at 60 = times\n\
                  notation append : infixr \"++\" at 60 = plus\n" ^ definition body ^ "end\n"

(* What a hint's fix leaves of the right side of [definition]. *)
let fixed (hint : Diagnostic.t) =
  let edits = List.concat_map (fun (suggestion : Diagnostic.suggestion) -> suggestion.edits) hint.suggestions
    |> List.sort (fun (left : Diagnostic.edit) (right : Diagnostic.edit) -> compare right.range.start left.range.start) in
  let text = List.fold_left (fun text (edit : Diagnostic.edit) ->
      String.sub text 0 edit.range.start ^ edit.replacement
      ^ String.sub text edit.range.stop (String.length text - edit.range.stop)) (Source.text hint.primary.source) edits in
  let line = List.find (String.starts_with ~prefix) (String.split_on_char '\n' text) in
  String.sub line (String.length prefix) (String.length line - String.length prefix)

let () =
  run "parentheses the fragment reads the same without are hinted" (fun () ->
      match hints (definition "(plus p q) + r") with
      | [hint] ->
          check_eq "lies on the pair and what it encloses" ~show:Fun.id "(plus p q)" (Source.slice hint.primary);
          check_eq "names what they enclose" ~show:Fun.id
            "the parentheses around “plus p q” can be removed: it reads the same without them" hint.message;
          check "is information" (hint.severity = Diagnostic.Information);
          check_eq "its fix removes the pair" ~show:Fun.id "plus p q + r" (fixed hint);
          let json = Lsp_json.diagnostic ~related:false hint in
          check "an editor receives a hint" (Graded_wire.Json.field "severity" Graded_wire.Json.as_integer json = 4);
          check "the enclosed text is not faded" (Graded_wire.Json.member_opt "tags" json = None)
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "precedence and associativity decide" (fun () ->
      check "a tighter left operand" (hinted (definition "(p * q) + r") = ["(p * q)"]);
      check "a left-associative chain" (hinted (definition "(p + q) + r") = ["(p + q)"]);
      check "a right-associative chain" (hinted (definition "p ^ (q ^ r)") = ["(q ^ r)"]);
      check "a prefix operator's operand" (hinted (definition "(¬p) ∧ q") = ["(¬p)"]);
      check "a looser operand is needed" (hinted (definition "(p + q) * r") = []);
      check "against left associativity" (hinted (definition "p + (q + r)") = []);
      check "against right associativity" (hinted (definition "(p ^ q) ^ r") = []);
      check "a negated conjunction" (hinted (definition "¬(p ∧ q)") = []);
      check "the whole of a definition's right side" (hinted (definition "(p ∧ q)") = ["(p ∧ q)"]);
      check "an argument atom" (hinted (definition "plus (p) q") = ["(p)"]);
      check "an updated atom" (hinted (definition "plus (p)(r := p) q") = ["(p)"]);
      (match hints (definition "(q(r := p)) ∧ p") with
       | [hint] ->
           check_eq "an update as a connective's operand" ~show:Fun.id "(q(r := p))" (Source.slice hint.primary);
           check_eq "its fix removes that pair" ~show:Fun.id "q(r := p) ∧ p" (fixed hint)
       | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false));
  run "parentheses a reader needs are not hinted" (fun () ->
      check "an equation as an equation's operand" (hinted (definition "p = (q = r)") = []);
      check "an equation as a definition's right side" (hinted (definition "(p = q)") = []);
      check "a relation as an equation's operand" (hinted (definition "p = (q ≈ r)") = []);
      check "a relation in backticks as an equation's operand" (hinted (definition "p = (q `plus` r)") = []);
      check "a relation as a negation's operand" (hinted (definition "¬(p ≈ q)") = []);
      check "a judgement as a negation's operand" (hinted (definition "¬(p ⊩ q ▪)") = []);
      check "an infix operand of a prefix operator" (hinted (definition "†(p + q)") = []);
      check "an application after a prefix operator spelled as a word" (hinted (definition "flip (plus p q)") = []);
      (* A group's syntax spans the parentheses around it, and its operands
         lie within them. *)
      check "the same within an application's argument" (hinted (definition "plus (flip (plus p q)) r") = []);
      check "the same within a λ's body" (hinted (definition "(λx. plus (flip (plus x q)) x) p") = []);
      check "an infix operand of a prefix operator within an argument" (hinted (definition "plus (†(p + q)) r") = []);
      check "a binder spanning an infix body after a relation" (hinted (definition "p ≈ (∀x. x ⇒ p)") = []);
      check "a binder with an atomic body after a relation" (hinted (definition "p ≈ (∀x. x)") = []);
      check "a binder with an applied body after an operation" (hinted (definition "p + (∀x. plus x p)") = []);
      check "an application before a bracket its notation opens" (hinted (definition "(plus p q)(r) !") = []);
      check "an application updated" (hinted (definition "(plus p q)(r := p)") = []);
      check "an application subscripted" (hinted (definition "(plus p q)[r]") = []);
      (* Without them the update or subscript would seem to apply to the
         whole application, though the grammar reads it the same. *)
      check "an updated application as an argument" (hinted (definition "plus ((plus p q)(r := p)) q") = []);
      check "an update as an argument" (hinted (definition "plus (q(r := p)) q") = []);
      check "a subscript as an argument" (hinted (definition "plus (q[r]) p") = []);
      check "a doubled update as an argument" (hinted (definition "plus ((q(r := p))) p") = ["((q(r := p)))"]);
      check "a binder spanning an infix body after a prefix operator" (hinted (definition "†(∀x. x ⇒ p)") = []);
      check "a binder an ascription follows" (hinted (definition "(p ∧ (∀x. x ⇒ p) : prop)") = []);
      check "a binder a closing literal follows" (hinted (definition "|p ∧ (∀x. x ⇒ p)|") = []);
      check "a doubled binder an ascription follows" (hinted (definition "(p ∧ ((∀x. x ⇒ p)) : prop)") = ["((∀x. x ⇒ p))"]);
      check "a doubled equation as an equation's operand" (hinted (definition "p = ((q = r))") = ["((q = r))"]);
      check "an operation of another family" (hinted (lists "(p + q) # r") = []);
      check "another operator of the family to the right" (hinted (lists "p # (q ++ r)") = []);
      check "a remainder before a product at its precedence" (hinted (definition "(p mod q) * r") = []);
      check "a product before a remainder at its precedence" (hinted (definition "(p * q) mod r") = []);
      check "a difference before a sum at its precedence" (hinted (definition "(p - q) + r") = []);
      check "an application as a coercion's operand" (hinted (definition "↑(plus p q)") = []);
      check "an application as a prefix symbol's operand" (hinted (definition "†(plus p q)") = []);
      check "an application as negation's operand" (hinted (definition "¬(plus p q)") = []);
      check "an application as a prefix operand within an argument" (hinted (definition "plus (†(plus p q)) r") = []);
      check "a nested application as a prefix operand" (hinted (definition "†(plus (plus p q) r)") = []));
  run "parentheses conventional precedence makes plain are hinted" (fun () ->
      check "a relation as a connective's operand" (hinted (definition "(p ≈ q) ∧ (q ≈ r)") = ["(p ≈ q)"; "(q ≈ r)"]);
      check "an operation as a relation's operand" (hinted (definition "(p + q) ≈ r") = ["(p + q)"]);
      check "a connective as another's operand" (hinted (definition "(p ∧ q) ∨ r") = ["(p ∧ q)"]);
      check "a tighter operation of the family" (hinted (definition "p * (q ^ r)") = ["(q ^ r)"]);
      check "a repeated operator read as it associates" (hinted (definition "(p mod q) mod r") = ["(p mod q)"]);
      check "a tighter operation of the family on the left" (hinted (definition "(p mod q) + r") = ["(p mod q)"]);
      check "a tighter operation of the family on the right" (hinted (definition "p - (q mod r)") = ["(q mod r)"]);
      check "a prefix expression as a connective's operand" (hinted (definition "(†p) ∧ q") = ["(†p)"]);
      check "an atom as a prefix operator's operand" (hinted (definition "†(p)") = ["(p)"]);
      check "a coercion as a connective's operand" (hinted (definition "(↑p) ∧ q") = ["(↑p)"]);
      check "a doubled application as a prefix operator's operand" (hinted (definition "†((plus p q))") = ["((plus p q))"]);
      check "a binder ending the fragment" (hinted (definition "p ∧ (∀x. x ⇒ p)") = ["(∀x. x ⇒ p)"]);
      check "a binder ending a group" (hinted (definition "plus (p ∧ (∀x. x ⇒ p)) q") = ["(∀x. x ⇒ p)"]);
      check "a binder filling a notation's slot" (hinted (definition "|(∀x. x ⇒ p)|") = ["(∀x. x ⇒ p)"]);
      check "an operation of another family as a relation's operand" (hinted (lists "(p # q) = r") = ["(p # q)"]);
      check "a chain of one operator" (hinted (lists "p ++ (q ++ r)") = ["(q ++ r)"]));
  run "nested parentheses are each hinted and removable together" (fun () ->
      match hints (definition "((p))") with
      | [outer; inner] ->
          check_eq "the outer pair" ~show:Fun.id "((p))" (Source.slice outer.primary);
          check_eq "the inner pair" ~show:Fun.id "(p)" (Source.slice inner.primary);
          check_eq "the outer removed alone" ~show:Fun.id "(p)" (fixed outer);
          check_eq "the inner removed alone" ~show:Fun.id "(p)" (fixed inner)
      | found -> check (Printf.sprintf "two hints, got %d" (List.length found)) false);
  run "a parenthesis that alone keeps two tokens apart becomes a blank" (fun () ->
      match hints (definition "plus(p)q") with
      | [hint] -> check_eq "the names stay apart" ~show:Fun.id "plus p q" (fixed hint)
      | found -> check (Printf.sprintf "one hint, got %d" (List.length found)) false);
  run "types are hinted as terms are" (fun () ->
      check "an atom" (hinted "def t : (prop) → prop where t p = p\n" = ["(prop)"]);
      check "the right of an arrow" (hinted "def t : prop → (prop → prop) where t p q = p\n" = ["(prop → prop)"]);
      check "a doubled function type" (hinted "def t : ((prop → prop)) → prop where t f = f ⊤\n" = ["((prop → prop))"]);
      check "the left of an arrow is needed" (hinted "def t : (prop → prop) → prop where t f = f ⊤\n" = []);
      check "a fixed variable's type" (hinted "lemma l: fixes x : (prop) shows x ⇒ x by (intro; assumption)\n" = ["(prop)"]));
  run "binders reach as far right as they can" (fun () ->
      check "a lambda applied" (hinted (definition "(λx. x ∧ p) q") = []);
      check "a quantifier before a conjunction" (hinted (definition "(∀x. x = p) ∧ q") = []);
      check "a quantifier's body" (hinted "lemma l: shows ∀x. (x ∧ p) ⇒ x by auto\n" = ["(x ∧ p)"]));
  run "parentheses that are syntax of their own are not hinted" (fun () ->
      check "a tuple" (hinted (definition "(p, q)") = []);
      check "the unit" (hinted (definition "()") = []);
      check "an ascription" (hinted (definition "(p : prop)") = []);
      check "a placeholder section" (hinted (definition "(· + p) q") = []);
      check "an operator section" (hinted (definition "(+) p q") = []);
      check "a typed binder" (hinted "lemma l: shows ∀(x : prop). x ⇒ x by auto\n" = []);
      check "a tuple in a group is the group's" (hinted (definition "((p, q))") = ["((p, q))"]));
  run "parentheses that keep a proof step's fragment whole are not hinted" (fun () ->
      (* An assumption runs to the next step, which a proof-step word
         followed by another step begins, as the bound [next] before [show]
         would without the parentheses. *)
      let proof bound = Printf.sprintf
          "lemma l:\n  fixes p : prop\n  shows p ∧ (∀%s. %s ⇒ %s) ⇒ p\nproof\n  assume h: p ∧ (∀%s. %s ⇒ %s)\n  show p\n    using h\n    by auto\nqed\n"
          bound bound bound bound bound bound in
      check "a bound word that would begin the next step" (hinted (proof "next") = []);
      check "a bound name that begins nothing" (hinted (proof "x") = ["(∀x. x ⇒ x)"]);
      check "a claim, which runs to its proof" (hinted
        "lemma l:\n  fixes p : prop\n  shows p ⇒ p\nproof\n  assume h: p\n  have k: p ∧ (∀next. next ⇒ next)\n    using h\n    by auto\n  show p\n    using k\n    by auto\nqed\n"
        = ["(∀next. next ⇒ next)"]));
  run "parentheses that delimit a fragment are not hinted" (fun () ->
      check "an instantiation's argument" (hinted "lemma l: shows ⊤ using same[of (plus p q)] by truth\n" = []);
      check "within an instantiation's argument" (hinted "lemma l: shows ⊤ using same[of ((plus p q))] by truth\n" = ["(plus p q)"]);
      check "a bar the grammar might take to separate" (hinted (definition "(|p|) ∧ p") = []);
      check "a bar of notation that stays within it" (hinted (definition "|(p)|") = ["(p)"]));
  run "parentheses that end an equation's case before the next equation's bar are not hinted" (fun () ->
      (* Without them, the bar that begins the next equation would read as
         another arm of the case they close. *)
      let declarations = "data colour = Red prop | Green\ndata cell = Cell prop\n" in
      check "around a case whose arms hold another case"
        (hinted (declarations ^ "fun g : colour → colour → prop where\n  g (Red x) c = x ∧\n    (case Cell x of\n\
                                 \      Cell y ⇒ y ∧ (case c of Red z ⇒ z | Green ⇒ ⊥)) |\n  g Green c = ⊤\n") = []);
      check "around a case alone"
        (hinted (declarations ^ "fun f : colour → colour → prop where\n\
                                 \  f (Red x) c = (case c of Red y ⇒ y | Green ⇒ ⊥) |\n  f Green c = ⊤\n") = []));
  finish ()
