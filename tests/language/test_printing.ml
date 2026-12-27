(* Printing that reads back: generated names, arbitrary kernel syntax,
   dependency kinds and the display context. *)

open Graded
open Kernel
open Syntax
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic"; "Computability.Turing.Tape.Basic";
     "Data.Boolean.Basic"; "Data.Char.Basic"; "Data.List.Basic"; "Data.Maybe.Basic"; "Data.Nat.Equality";
     "Data.Product.Basic"; "Foundations.DecidableEquality"; "Function.Basic"; "Sets.Set.Basic"] end)
open Fixture

let set_scope = Namespace.open_namespace (Ident.of_string "Sets.Set.Basic") Namespace.empty

let () =
  run "long binary numeral displays retain all digits in order" (fun () ->
      let syntax = Theory.syntax theory and scope = Theory.scope theory in
      let parse text = Parser.parse_term ~scope syntax text in
      let show = Printer.Round_trip.string_of_term_in (Printer.options syntax) scope in
      let digits = "1234567890" ^ String.make 90 '0' ^ "987654321" in
      let term = parse ("(" ^ digits ^ " : ℕ)") in
      let printed = show term in
      check "the decimal spelling is preserved" (contains printed digits);
      check "the printed numeral reads back" (Kernel.alpha_equal term (parse printed)));
  run "headed and headless notation candidates preserve their display order" (fun () ->
      let local = Theory.import ~name:(Theory_name.of_string "HeadCandidates") theory [] in
      let local = List.fold_left (fun local command -> fst (Theory.execute local command)) local [
          "def negate_prop : prop → prop where negate_prop p = ¬p";
          "notation named : \"★\" p:1001 at 1001 = negate_prop p";
          "notation application : \"⟬\" f:0 \"⟭\" x:1001 at 1001 = f x";
        ] in
      let syntax = Theory.syntax local and scope = Theory.scope local in
      let parse = Parser.parse_term ~scope syntax in
      let show = Printer.Round_trip.string_of_term_in (Printer.options syntax) scope in
      List.iter (fun source ->
          let term = parse source in
          let printed = show term in
          check ("the display reads back: " ^ printed) (Kernel.alpha_equal term (parse printed)))
        ["negate_prop p"; "(f : prop → prop) p"; "negate_prop (negate_prop p)"];
      check "the specific headed notation remains preferred"
        (contains (show (parse "negate_prop p")) "★");
      check "a variable-headed application keeps its headless notation"
        (contains (show (parse "(f : prop → prop) p")) "⟬"));
  run "a separated sequence folded inside a larger expansion prints as written" (fun () ->
      let local = Theory.import ~name:(Theory_name.of_string "Selections") theory [] in
      let local = List.fold_left (fun local command -> fst (Theory.execute local command)) local [
          "open Data.List.Basic";
          "data scalar = Column nat";
          "data query τ = Table τ | Project (list scalar) (query τ) | Where scalar (query τ) | Cross (query τ) (query τ)";
          "notation column : \"#\" n:1000 at 1001 = Column n";
          "notation table : \"TABLE\" t:1000 at 1001 = Table t";
          "notation select : \"SELECT\" es:7 separated by \",\" \"FROM\" q:12 at 13 = Project (fold Cons Nil es) q";
          "notation select_where : \"SELECT\" es:7 separated by \",\" \"FROM\" q:12 \"WHERE\" c:0 at 13 \
           = Project (fold Cons Nil es) (Where c q)";
        ] in
      let syntax = Theory.syntax local and scope = Theory.scope local in
      let parse = Parser.parse_term ~scope syntax in
      let show = Printer.Round_trip.string_of_term_in (Printer.options syntax) scope in
      (* Each body is read under binders of [t] and [u], so that no carrier
         needs writing; the list spine inverts against the folded slot, and
         an operand ending in an open slot is grouped against the next. *)
      List.iter (fun (body, expected) ->
          let term = parse ("λ(t : nat) (u : nat). " ^ body) in
          let printed = show term in
          check ("the display reads back: " ^ printed) (Kernel.alpha_equal term (parse printed));
          check (Printf.sprintf "%s is displayed as %s: %s" body expected printed)
            (String.ends_with ~suffix:(". " ^ expected) printed))
        ["Project [Column 0; Column 1] (Table t)", "SELECT #0, #1 FROM TABLE t";
         "Project [] (Table t)", "SELECT FROM TABLE t";
         "SELECT #0 FROM SELECT #1, #2 FROM TABLE t", "SELECT #0 FROM SELECT #1, #2 FROM TABLE t";
         "Project [Column 0] (Where (Column 1) (Table t))", "SELECT #0 FROM TABLE t WHERE #1";
         "Cross (Table t) (Table u)", "Cross (TABLE t) TABLE u";
         "Cross (Table (Suc t)) (Table u)", "Cross (TABLE Suc t) TABLE u"]);
  run "an operand is written by the notations declared with the notation it belongs to" (fun () ->
      let local = Theory.import ~name:(Theory_name.of_string "Joins") theory [] in
      let local = List.fold_left (fun local command -> fst (Theory.execute local command)) local [
          "open Data.List.Basic";
          "data join = Cross | Inner nat";
          "data source = Table nat nat";
          "data query = Select (list (nat × nat)) (list (source × join)) | Exists query";
          "notation item : e:2 \"AS\" n:1001 at 1 = (e, n)";
          "notation table : t:1001 \"AS\" x:1001 at 15 = Table t x";
          "notation from_table : t:1001 \"AS\" x:1001 at 14 = [(Table t x, Cross)]";
          "notation cross_join : f:14 \"CROSS\" \"JOIN\" s:15 at 14 = (s, Cross) # f";
          "notation select : \"SELECT\" items:0 separated by \",\" \"FROM\" f:14 at 13 = Select (fold Cons Nil items) f";
          "notation exists : \"EXISTS\" / \"(\" q:0 \")\" at 1001 = Exists q";
        ] in
      let syntax = Theory.syntax local and scope = Theory.scope local in
      let parse = Parser.parse_term ~scope syntax in
      let show = Printer.Round_trip.string_of_term_in (Printer.options syntax) scope in
      (* The items and joins are a list of pairs and a list of pairs with
         constructors, which a tuple and a list literal would write too; in
         the query they are written as the query's notation declares them,
         and a pair elsewhere is still a tuple, as a list beside the [#]
         declared with the list literal is still a list. The declared break
         before the bracket of EXISTS is a space. *)
      List.iter (fun (body, expected) ->
          let term = parse ("λ(a : nat) (b : nat). " ^ body) in
          let printed = show term in
          check ("the display reads back: " ^ printed) (Kernel.alpha_equal term (parse printed));
          check (Printf.sprintf "%s is displayed as %s: %s" body expected printed)
            (String.ends_with ~suffix:(". " ^ expected) printed))
        ["Select [(a, b); (b, a)] [(Table a b, Cross); (Table b a, Cross)]", "SELECT a AS b, b AS a FROM b AS a CROSS JOIN a AS b";
         "Exists (Select [(a, b)] [(Table a b, Cross)])", "EXISTS (SELECT a AS b FROM a AS b)";
         "[(a, b)]", "[(a, b)]";
         "λys. [a] # ys", "[a] # ys"]);
  run "a literal with a combining mark is one word beside its bare letter" (fun () ->
      let local = Theory.import ~name:(Theory_name.of_string "Marked") theory [] in
      let local = List.fold_left (fun local command -> fst (Theory.execute local command)) local [
          "def risk : prop → prop → prop where risk p q = p ∧ q";
          "notation empirical_risk : \"R̂\" \"[\" p:0 \"]\" \"(\" q:0 \")\" at 1001 = risk p q";
        ] in
      let syntax = Theory.syntax local and scope = Theory.scope local in
      let parse = Parser.parse_prop ~scope syntax in
      let show = Printer.Round_trip.string_of_term_in (Printer.options syntax) scope in
      List.iter (fun source ->
          let term = parse source in
          let printed = show term in
          check ("the display reads back: " ^ printed) (Kernel.alpha_equal term (parse printed));
          check ("the notation is printed: " ^ printed) (contains printed "R̂[");
          check ("the bare letter is a variable: " ^ printed) (Kernel.alpha_equal term (parse source)))
        ["∀R. R̂[R](R) ∧ R"; "∀(x̄ : prop) (R : prop). R̂[x̄](R) ⇔ R ∨ x̄"];
      check "the bound letter and the notation name different things"
        (Kernel.alpha_equal (parse "∀R. R̂[R](R) ∧ R") (parse "∀R. Marked.risk R R ∧ R"));
      (* A postfix bar in scope claims the mark: n̄ is the bar applied to n,
         and a bound x̄ is renamed so that it is not read so. *)
      let barred = List.fold_left (fun local command -> fst (Theory.execute local command)) local [
          "def negate_prop : prop → prop where negate_prop p = ¬p";
          "notation barred : postfix \"̄\" at 1001 = negate_prop";
        ] in
      let syntax = Theory.syntax barred and scope = Theory.scope barred in
      let parse_barred = Parser.parse_prop ~scope syntax in
      let show_barred = Printer.Round_trip.string_of_term_in (Printer.options syntax) scope in
      let applied = parse_barred "∀n. n̄ ∧ (n ∧ n)̄" in
      check "the bar applies to a name and to a bracketed term"
        (Kernel.alpha_equal applied (parse_barred "∀n. Marked.negate_prop n ∧ Marked.negate_prop (n ∧ n)"));
      check ("the bar reads back: " ^ show_barred applied) (Kernel.alpha_equal applied (parse_barred (show_barred applied)));
      let bound = parse "∀(x̄ : prop). x̄ ∧ R̂[x̄](x̄)" in
      let printed = show_barred bound in
      check ("a bound name the bar would split is renamed: " ^ printed)
        (not (contains printed "@v(") && contains printed "R̂[" && Kernel.alpha_equal bound (parse_barred printed)));
  run "character and string literals read as their codes and print as written" (fun () ->
      let local = Theory.import ~name:(Theory_name.of_string "Literals") theory [] in
      let local = List.fold_left (fun local command -> fst (Theory.execute local command)) local
          ["open Data.Char.Basic"; "open Data.List.Basic";
           "notation character_literals : c:character at 1001 = char_of (scalar 0 1 (numeral (binary One Bit0 Bit1 c)) c)";
           "notation string_literals : s:string at 1001 = \
            characters Cons @c(\"Data.List.Basic.Nil\", list char) (char_of (scalar 0 1 (numeral (binary One Bit0 Bit1 s)) s)) s"] in
      let syntax = Theory.syntax local and scope = Theory.scope local in
      let parse text = Parser.parse_term ~scope syntax text in
      let show term = Printer.string_of_term_in (Printer.options syntax) scope term in
      (* A literal's allowance grows with its length, under the ceiling of
         every input's, which half a million characters exceed. *)
      let literal length = Source.whole (Source.make ~uri:"file:///LongString.grd" ~version:1
          ("\"" ^ String.make length 'a' ^ "\"")) in
      let oversized = literal 500_000 in
      let allocated = Gc.allocated_bytes () in
      let result = Math_syntax.parse_term (Notation.in_scope scope syntax.notation) oversized in
      let allocated = Gc.allocated_bytes () -. allocated in
      check "oversized string notation is refused with a resource diagnostic"
        (match result with Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "parse.resource" | Ok _ -> false);
      check "the oversized string is refused before an expanded tree is built" (allocated < 40_000_000.);
      let polls = ref 0 in
      check "string expansion observes cancellation"
        (match Math_syntax.parse_term ~cancelled:(fun () -> incr polls; !polls > 1_000)
                 (Notation.in_scope scope syntax.notation) (literal 40_000) with
         | _ -> false | exception Control_exception.Cancelled -> true);
      let mixed = "\"" ^ String.make 60 'a' ^ "λ" ^ String.make 60 'b' ^ "\"" in
      check_eq "a longer string keeps Unicode characters in order" ~show:Fun.id mixed (show (parse mixed));
      List.iter (fun (literal, meaning) ->
          check_eq ("the code of " ^ literal) ~equal:Kernel.term_equal ~show
            (parse meaning) (parse literal);
          check_eq ("the display of " ^ literal) ~show:Fun.id literal (show (parse literal)))
        ["'a'", "char_of 97"; "'\\u{0}'", "char_of 0"; "'\\u{1}'", "char_of 1"; "'\\''", "char_of 39";
         "'\\\\'", "char_of 92"; "'\\n'", "char_of 10"; "'\\t'", "char_of 9"; "'λ'", "char_of 955";
         "'\\u{10FFFF}'", "char_of 0x10FFFF";
         "\"ab\"", "Cons (char_of 97) (Cons (char_of 98) Nil)"; "\"\"", "(Nil : list char)";
         "\"\\\"\\\\\\n\\t\"", "Cons (char_of 34) (Cons (char_of 92) (Cons (char_of 10) (Cons (char_of 9) Nil)))"];
      List.iter (fun code ->
          let term = parse ("char_of " ^ code) in
          let shown = show term in
          check ("a code that is no scalar value prints as a number: " ^ shown)
            (not (String.contains shown '\'') && Kernel.alpha_equal term (parse shown)))
        ["0xD800"; "0xDFFF"; "0x110000"; "100000000000000000000000000000"];
      check_eq "a character spelled by its escape prints as itself" ~show:Fun.id "'a'" (show (parse "'\\u{61}'"));
      check_eq "a list of characters that is no literal keeps its own notation" ~show:Fun.id "'a' # xs"
        (show (parse "Cons 'a' xs"));
      (* A dot between two quoted strings is written against both. *)
      let qualified = List.fold_left (fun local command -> fst (Theory.execute local command)) local
          ["data name = Qualified (list char) (list char)";
           "notation qualified : x:string \".\" n:string at 1001 = \
            Qualified (characters Cons @c(\"Data.List.Basic.Nil\", list char) (char_of (scalar 0 1 (numeral (binary One Bit0 Bit1 x)) x)) x) \
            (characters Cons @c(\"Data.List.Basic.Nil\", list char) (char_of (scalar 0 1 (numeral (binary One Bit0 Bit1 n)) n)) n)"] in
      let syntax = Theory.syntax qualified and scope = Theory.scope qualified in
      let name = Parser.parse_term ~scope syntax {|"d"."name"|} in
      let shown = Printer.Round_trip.string_of_term_in (Printer.options syntax) scope name in
      check_eq "a qualified name prints as written" ~show:Fun.id {|"d"."name"|} shown;
      check "and reads back" (Kernel.alpha_equal name (Parser.parse_term ~scope syntax shown));
      let refused name ~at reason command = refused_at name ~at reason (fun () -> Theory.execute local command) in
      refused "a character slot is spelled only by a scalar" ~at:"1:18"
        "wrong kind of slot c [notation.invalid]"
        "notation wrong : c:character at 1001 = char_of (numeral (binary One Bit0 Bit1 c))";
      refused "a string slot is spelled only by its characters" ~at:"1:18"
        "wrong kind of slot s [notation.invalid]"
        "notation wrong : s:string at 1001 = char_of (scalar 0 1 (numeral (binary One Bit0 Bit1 s)) s)";
      refused "a scalar's zero and one are closed" ~at:"1:56"
        "unknown constant, fixed parameter or slot c [notation.invalid]"
        "notation wrong : c:character at 1001 = char_of (scalar c 1 (numeral (binary One Bit0 Bit1 c)) c)");
  run "large generated pattern equations retain complete readable displays" (fun () ->
      let local = Theory.import ~name:(Theory_name.of_string "PrintPatterns") theory [] in
      let local, _ = Theory.execute local "open Data.List.Basic" in
      let local, _ = Theory.execute local "open Data.Boolean.Basic" in
      let pattern = String.concat " # " (List.init 40 (fun _ -> "True") @ ["rest"]) in
      let local, _ = Theory.execute local
          ("fun recognise : list bool → bool where recognise (" ^ pattern ^
           ") = True | recognise _ = False") in
      let syntax = Theory.syntax local and scope = Theory.scope local in
      let theorem = Theory.fact local (Ident.of_string "PrintPatterns.recognise.simps") in
      let equations = List.map Kernel.conclusion theorem.theorems in
      let term = List.fold_right (fun left right -> make_conjunction (left, right)) (List.tl equations) (List.hd equations) in
      let shown = Printer.string_of_term_in (Printer.options syntax) scope term in
      check "the complete generated equations use readable notation"
        (not (List.exists (contains shown)
                ["@c("; "@v("; "@ty("; "@tv("; "@abs("; "[display"]));
      check "every generated case reads back faithfully"
        (Kernel.alpha_equal term (Parser.parse_prop ~scope syntax shown)));
  run "diagnostic displays bound expanded constructors without changing serialization" (fun () ->
      let syntax = Theory.syntax theory in
      let scope = Namespace.open_namespace (Ident.of_string "Arithmetic.Natural.Basic") (Theory.scope theory) in
      let zero = Parser.parse_term ~scope syntax "Zero" in
      let successor = Parser.parse_term ~scope syntax "Suc" in
      let rec numeral n term = if n = 0 then term else numeral (n - 1) (make_application (successor, term)) in
      let term = make_equation (numeral 1000 zero, zero) in
      let shown = Printer.diagnostic_term_in (Printer.options syntax) scope term in
      check "constructor output has a fixed display bound" (String.length shown < 4200);
      check "the abbreviation is explicit" (contains shown "[display truncated]");
      check "UTF-8 is preserved" (String.is_valid_utf_8 shown);
      let unicode_name = "x" ^ String.concat "" (List.init 3000 (fun _ -> "α")) in
      let unicode = make_equation (make_variable (unicode_name, type_of zero), zero) in
      let unicode = Printer.diagnostic_term_in (Printer.options syntax) scope unicode in
      check "a cut through a multibyte identifier is valid UTF-8"
        (String.length unicode < 4200 && String.is_valid_utf_8 unicode
         && contains unicode "[display truncated]");
      let small = make_equation (zero, zero) in
      check_eq "ordinary diagnostics keep the same readable term" ~show:Fun.id
        (Printer.string_of_term_in (Printer.options syntax) scope small)
        (Printer.diagnostic_term_in (Printer.options syntax) scope small));
  run "a diagnostic display of a shared term costs its graph, not its tree" (fun () ->
      (* [x + x] nested sixty times, as the simplifier writes [2 ^ (i + 60)]:
         sixty-one distinct nodes on the [+] spine and a tree of 2^60 leaves. *)
      let syntax = Theory.syntax theory in
      let scope = Namespace.open_namespace (Ident.of_string "Arithmetic.Natural.Basic") (Theory.scope theory) in
      let leaf = Parser.parse_term ~scope syntax "(i : ℕ)" in
      let plus = operator (operator (Parser.parse_term ~scope syntax "(i : ℕ) + i")) in
      let rec doubled n term = if n = 0 then term else doubled (n - 1) (make_applications (plus, [term; term])) in
      let term = make_equation (doubled 60 leaf, leaf) in
      let shown, work = Work_budget.measured_uncharged (fun () ->
          Printer.diagnostic_term_in (Printer.options syntax) scope term) in
      check "the display is truncated at its bound" (String.length shown < 4200 && contains shown "[display truncated]");
      check (Printf.sprintf "the display does %d units of work, far below the tree's size" work) (work < 1_000_000));
  run "polymorphic induction displays retain readable case expressions" (fun () ->
      let syntax = Theory.syntax theory in
      let scope = List.fold_left (fun scope name -> Namespace.open_namespace (Ident.of_string name) scope)
          (Theory.scope theory) ["Arithmetic.Natural.Basic"; "Computability.Turing.Tape.Basic";
            "Data.List.Basic"; "Data.Maybe.Basic"; "Data.Product.Basic"; "Function.Basic"] in
      let term = Parser.parse_prop ~scope syntax
          "∀(xs : list β) (ls : list α) (b : α) (padding : nat). \
           mk_tape (Data.List.Basic.map (constant b) (reverse xs) ++ ls) b \
             (case padding of Zero ⇒ [] | Suc n ⇒ replicate n b) = \
           mk_tape (Data.List.Basic.map (constant b) (reverse xs) ++ ls) b \
             (case padding of Zero ⇒ [] | Suc n ⇒ replicate n b)" in
      let goal = Tactics.{ctx=[]; asl=[]; ambient=[]; w=term; bound=World.intuitionistic} in
      let principle = fact "Data.List.Basic.list.induct" in
      let cases, _ = Tactics.induction_tac principle goal in
      let cases = (List.hd cases).Tactics.w in
      let shown = Printer.string_of_term_in (Printer.options syntax) scope cases in
      check ("readable induction goal: " ^ shown)
        (not (List.exists (contains shown) ["@c("; "@ty("; "@abs("; "@v("]));
      check "the full induction display preserves both carrier types"
        (Kernel.alpha_equal cases (Parser.parse_prop ~scope syntax shown)));
  run "prefix notation fallback retains unrelated carrier parameters" (fun () ->
      let local = Theory.import ~name:(Theory_name.of_string "PrintPrefix") theory [] in
      let local = List.fold_left (fun local command -> fst (Theory.execute local command)) local
          ["def flag : prop where flag = ⊤";
           "def identity : prop → prop where identity p = p";
           "notation flag_symbol : \"FLAG\" at 1001 = flag";
           "notation flag_application : \"FLAG\" \"(\" p:0 \")\" at 1001 = identity p"] in
      let syntax = Theory.syntax local in
      let scope = Namespace.open_namespace (Ident.of_string "Sets.Set.Basic") (Theory.scope local) in
      let parts = List.init 10 (fun index -> Printf.sprintf "(PrintPrefix.identity p%d ⇔ p%d)" index index) in
      let term = Parser.parse_prop ~scope syntax
          ("∀(d : α). (univ : set α) = univ ∧ " ^ String.concat " ∧ " parts) in
      let shown = Printer.string_of_term_in (Printer.options syntax) scope term in
      check ("readable prefix fallback: " ^ shown)
        (not (List.exists (contains shown) ["@c("; "@v("; "@abs("; "@tv("]));
      check "the phantom carrier is preserved"
        (Kernel.alpha_equal term (Parser.parse_prop ~scope syntax shown)));
  run "qualified constants stay readable under aliased roots and binders" (fun () ->
      let syntax = Theory.syntax theory in
      let scope = set_scope |> Namespace.alias "Sets" (Ident.of_string "Sets.Set.Basic") in
      let term = Parser.parse_prop ~scope syntax
          "∀(insert : α → set α → set α). Sets.insert x A = insert x A" in
      let shown = Printer.string_of_term_in (Printer.options syntax) scope term in
      check ("qualified rather than quoted: " ^ shown) (not (contains shown "@c("));
      check "the protected constant and bound operation remain distinct"
        (Kernel.alpha_equal term (Parser.parse_prop ~scope syntax shown)));
  run "primed type parameters print without kernel escapes" (fun () ->
      let syntax = Theory.syntax theory in
      List.iter (fun name ->
          let ty = make_type_variable name in
          let shown = Printer.string_of_type_in (Printer.options syntax) set_scope ty in
          check_eq ("the generated name " ^ name ^ " is directly readable") ~show:Fun.id name shown;
          check ("the primed type " ^ name ^ " reads back") (type_equal ty (Parser.parse_type ~scope:set_scope syntax shown)))
        ["α'''"; "β''"; "ν'"]);
  run "large displays avoid combinatorial overloaded notation" (fun () ->
      let syntax = Theory.syntax theory in
      let scope = set_scope |> Namespace.open_namespace (Ident.of_string "Data.List.Basic") in
      let source = List.init 12 (fun index ->
          Printf.sprintf "Sets.Set.Basic.member (x%d : α) (A : set α)" index) |> String.concat " ∧ " in
      let term = Parser.parse_prop ~scope syntax source in
      let shown = Printer.string_of_term_in (Printer.options syntax) scope term in
      check ("the overloaded display uses readable syntax: " ^ shown)
        (not (List.exists (contains shown) ["@c("; "@v("; "@abs("]));
      check "the complete large display reads back"
        (Kernel.alpha_equal term (Parser.parse_prop ~scope syntax shown)));
  run "closed result types retain the carriers of their operands" (fun () ->
      let syntax = Theory.syntax theory in
      let scope = List.fold_left (fun scope name -> Namespace.open_namespace (Ident.of_string name) scope)
          (Theory.scope theory) ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic"; "Data.Boolean.Basic";
            "Foundations.DecidableEquality"] in
      (* An equality test returns bool regardless of its numeric carrier.
         Ascribing just that result cannot recover the erased dictionaries.
         Independent tests must retain each closed operand's carrier without
         expanding the entire statement into explicit kernel syntax. *)
      let comparisons = List.init 24 (fun index ->
          Printf.sprintf "((%d : ℕ) == %d) = False" index (index + 1)) in
      let term = Parser.parse_prop ~scope syntax (String.concat " ∧ " comparisons) in
      let shown = Printer.string_of_term_in (Printer.options syntax) scope term in
      check "closed comparison conjunctions keep readable syntax"
        (not (List.exists (contains shown) ["@c("; "@v("; "@ty("; "@tv("; "@abs("]));
      check "each operand carrier reads back faithfully"
        (Kernel.alpha_equal term (Parser.parse_prop ~scope syntax shown)));
  run "only the polymorphic values nothing determines are ascribed their types" (fun () ->
      let syntax = Theory.syntax theory in
      let scope = List.fold_left (fun scope name -> Namespace.open_namespace (Ident.of_string name) scope)
          (Theory.scope theory) ["Arithmetic.Natural.Basic"; "Data.Boolean.Basic"; "Data.List.Basic"] in
      (* The first empty list is fixed by its neighbour in the append; the
         second, the argument of a polymorphic function at a closed
         instance, is fixed by nothing, so it alone needs its type. *)
      let term = Parser.parse_prop ~scope syntax "length ([] ++ [True]) = Suc (length ([] : list bool))" in
      let shown = Printer.string_of_term_in (Printer.options syntax) scope term in
      check_eq "one ascription" ~show:Fun.id "length ([] ++ [True]) = Suc (length ([] : list bool))" shown;
      check "the display reads back" (Kernel.alpha_equal term (Parser.parse_prop ~scope syntax shown)));
  run "binder and closed-carrier annotations combine without kernel escapes" (fun () ->
      let syntax = Theory.syntax theory in
      let scope = Namespace.open_namespace (Ident.of_string "Data.List.Basic") (Theory.scope theory) in
      (* Independent clauses must preserve both their open binders' types and
         the otherwise unconstrained element types of closed empty lists. *)
      let clauses = List.init 24 (fun index ->
          Printf.sprintf "(∀(x%d : a%d). x%d = x%d) ∧ (([] : list b%d) = [])"
            index index index index index) in
      let term = Parser.parse_prop ~scope syntax (String.concat " ∧ " clauses) in
      let shown = Printer.string_of_term_in (Printer.options syntax) scope term in
      check "both independent type anchors stay readable"
        (not (List.exists (contains shown) ["@c("; "@v("; "@ty("; "@tv("; "@abs("]));
      check "open and closed type parameters survive together"
        (Kernel.alpha_equal term (Parser.parse_prop ~scope syntax shown)));
  run "many inferred type variables" (fun () ->
      let names = List.init 70 (fun i -> "x" ^ string_of_int i) in
      let tm = Parser.parse_term ~scope:set_scope (Environment.syntax environment) ("\\" ^ String.concat " " names ^ ". ⊤") in
      check "all 70 parameter types distinct" (List.length (term_type_variables tm) = 70);
      let generated = List.init 150 Notation.type_variable in
      check "all generated names distinct" (List.length (List.sort_uniq compare generated) = 150);
      List.iter (fun name -> check ("generated type name " ^ name ^ " parses") (equal_type (Parser.parse_type ~scope:set_scope (Environment.syntax environment) name) (make_type_variable name))) generated);
  run "lossless printing of arbitrary kernel syntax" (fun () ->
      let x = make_variable ("x", nat_type) and xp = make_variable ("x", prop_type) in
      let strange = make_variable ("spaces \" and\nlines", make_type_variable "%private") in
      let terms = [ Parser.parse_term ~scope:set_scope (Environment.syntax environment) "(univ:set nat)"; make_variable ("Zero", prop_type);
                    make_abstraction (x, xp); make_abstraction (xp, make_abstraction (x, xp)); strange;
                    make_equation (make_variable ("same", nat_type), zero_term) ] in
      Environment.declare environment (fun signature -> empty_type signature ("type with spaces", 0), ());
      List.iteri (fun index ty ->
          check (Printf.sprintf "round trip of type %d" index) (equal_type (Parser.parse_type ~scope:set_scope (Environment.syntax environment) ((Printer.Round_trip.string_of_type (Printer.options (Environment.syntax environment))) ty)) ty))
        [make_type_variable ""; make_type_variable "%private"; make_type_variable "nat";
         make_type (Environment.signature environment) ("type with spaces", []); make_type_variable "λ"];
      List.iter (fun unicode ->
          let options = {(Printer.options (Environment.syntax environment)) with unicode; print_types = true} in
          List.iter (fun tm ->
              let text = Printer.Round_trip.string_of_term options tm in
              check ("round trip " ^ text) (alpha_equal tm (Parser.parse_term ~scope:set_scope (Environment.syntax environment) text))) terms)
        [true; false]);
  run "the prelude prints in its display context" (fun () ->
      let show pp value = Format.asprintf "%a" pp value in
      Prelude.display Logical_syntax.initial;
      check_eq "a closed theorem in the initial syntax" ~show:Fun.id "; ⊢ ⊤ ⇔ ⊤ @ I"
        (show Prelude.pp_thm (Prelude.reflexive Prelude.truth_term));
      let zero = Parser.parse_term ~scope:set_scope (Theory.syntax theory) "Data.List.Basic.append (Data.List.Basic.Nil : Data.List.Basic.list nat) Data.List.Basic.Nil" in
      Prelude.display_theory theory;
      check_eq "a library term in its theory's syntax" ~show:Fun.id
        (Printer.string_of_term (Printer.options (Theory.syntax theory)) zero) (show Prelude.pp_term zero);
      Prelude.display Logical_syntax.initial);
  run "human display and source serialisation have separate contracts" (fun () ->
      let syntax = Theory.syntax theory and scope = Theory.scope theory in
      let options = Printer.options syntax in
      let escapes = ["@c("; "@v("; "@ty("; "@tv("; "@abs("] in
      let human label text =
        check (label ^ " contains no internal serialisation")
          (not (List.exists (contains text) escapes));
        check (label ^ " preserves UTF-8") (String.is_valid_utf_8 text) in
      let ordinary = Parser.parse_prop syntax "∀p. p ⇒ p" in
      let shown = Printer.string_of_term options ordinary in
      human "ordinary notation" shown;
      check_eq "ordinary notation is unchanged" ~show:Fun.id "∀p. p ⇒ p" shown;
      let x = make_variable ("x", nat_type) and p = make_variable ("x", prop_type) in
      let ambiguous = make_conjunction (make_equation (x, x), p) in
      let preview = Printer.string_of_term_in options scope ambiguous in
      human "same-named variables" preview;
      check "an unreadable display is not claimed as an exact source reading"
        (contains preview "[display preview:" && contains preview "variable x" && contains preview "prop");
      let annotated, occurrences = Printer.annotated_term_in options scope ambiguous in
      human "annotated preview" annotated;
      check "a preview does not link a different parsed statement" (occurrences = []);
      human "diagnostic preview" (Printer.diagnostic_term_in options scope ambiguous);
      human "theorem preview" (Printer.string_of_thm options (Conversion.assumption ambiguous));
      List.iter (fun print_types ->
          let options = {options with print_types} in
          human "pp_type" (Printer.to_string (Printer.pp_type options) (make_type_variable "%private"));
          human "pp_var" (Printer.to_string (Printer.pp_var options) (make_variable ("two words", prop_type)));
          human "pp_term" (Printer.to_string (Printer.pp_term options) ambiguous);
          human "pp_context" (Printer.to_string (Printer.pp_context options) [x; p]);
          human "pp_thm" (Printer.to_string (Printer.pp_thm options) (Conversion.assumption ambiguous));
          human "annotated typed term" (fst (Printer.annotated_term_in options scope ambiguous));
          human "annotated typed type" (fst (Printer.annotated_type_in options scope (make_type_variable "%private"))))
        [false; true];
      let strange = make_variable ("spaces and\nlines", make_type_variable "%private") in
      let display = Printer.string_of_term options strange in
      human "unusual names" display;
      check "the variable and type names remain informative"
        (contains display "spaces and" && contains display "%private");
      human "typed human abstraction"
        (Printer.string_of_term {options with print_types = true} (make_abstraction (x, x)));
      let machine = Printer.Round_trip.string_of_term {options with print_types = true} (make_abstraction (x, x)) in
      check "explicit serialisation is available only by the selected machine API" (contains machine "@abs(");
      check "selected serialisation still reads back exactly"
        (Kernel.alpha_equal (make_abstraction (x, x)) (Parser.parse_term syntax machine));
      let collision = make_type_variable "nat" in
      let shown, occurrences = Printer.annotated_type_in options scope collision in
      human "type-variable collision" shown;
      check "a type variable is not displayed as the constructor it clashes with"
        (contains shown "type variable nat" && occurrences = []);
      let machine = Printer.Round_trip.string_of_type_in options scope collision in
      check "type source escape remains lossless" (type_equal collision (Parser.parse_type syntax ~scope machine));
      let foreign = empty_type syntax.signature ("type with spaces", 0) in
      let ty = make_type foreign ("type with spaces", []) in
      let foreign, _ = new_basic_definition foreign
          (make_equation (make_variable ("constant with spaces", make_function_type (ty, prop_type)),
                          make_abstraction (make_variable ("v", ty), truth_term))) in
      let constant = make_constant foreign ("constant with spaces", []) in
      let shown = Printer.string_of_term options constant in
      human "unavailable constant and type" shown;
      check "unavailable fragments identify the actual constant and type"
        (contains shown "constant with spaces" && contains shown "type with spaces");
      let large = List.init 300 (fun _ -> ambiguous) |> List.fold_left (fun left right -> make_conjunction (left, right)) ambiguous in
      let shown = Printer.string_of_term options large in
      human "bounded fallback" shown;
      check "an unreadable large term is explicitly bounded"
        (String.length shown < 4200 && contains shown "[display truncated]"));
  run "an abbreviation whose declarations clash with a foreign term is no view of it" (fun () ->
      let syntax = Theory.syntax theory in
      let discard = "PrintingClash.discard" and twin = "PrintingClash.Twin" in
      let alpha = make_type_variable "\u{03B1}" and beta = make_type_variable "\u{03B2}" in
      let shared, _ = new_basic_definition syntax.signature
          (make_equation
             (make_variable (discard, make_function_type (beta, make_function_type (alpha, alpha))),
              make_abstraction (make_variable ("first", beta),
                                make_abstraction (make_variable ("second", alpha), make_variable ("second", alpha))))) in
      (* Two independent declarations of one type name, so that instantiating
         the abbreviation at the foreign term's type would combine them. *)
      let own = empty_type shared (twin, 0) and foreign = empty_type shared (twin, 0) in
      let own_type = make_type own (twin, []) and foreign_type = make_type foreign (twin, []) in
      let value = make_application
          (make_constant own (discard, [own_type, to_type_variable beta]), make_variable ("x", own_type)) in
      let term = make_application
          (make_constant foreign (discard, [foreign_type, to_type_variable beta; foreign_type, to_type_variable alpha]),
           make_variable ("x", foreign_type)) in
      let aliases = Term_alias.add own (Ident.of_string "PrintingClash.view") value syntax.aliases in
      let context = {syntax with Syntax_context.signature = own; aliases} in
      let shown = Printer.string_of_term (Printer.options context) term in
      check "the display writes the term without the abbreviation"
        (contains shown "PrintingClash.discard" && not (contains shown "PrintingClash.view")));
  run "an application is grouped as the operand of a postfix operator, and its argument as the operand of one" (fun () ->
      (* [⁻¹] is the prelude's inverse, at 1001 as [⁺] is, above
         application, and [ᶜ] is at 999, below it: [f p⁻¹] is [f (p⁻¹)], and
         [f pᶜ] is [(f p)ᶜ]. Each grouping prints so that it reads back. *)
      let checked = check_document theory {|theory Postfix where
instance inverse prop where
  def invert : prop → prop where invert p = ¬p
by truth
def negate_prop : prop → prop where negate_prop p = ¬p
notation raised : postfix "⁺" at 1001 = negate_prop
notation complemented : postfix "ᶜ" at 999 = negate_prop
|} |> success in
      let syntax = Theory.syntax checked.theory and scope = Theory.scope checked.theory in
      let unary = make_function_type (prop_type, prop_type) in
      let fixed = [make_variable ("f", unary); make_variable ("g", unary);
                   make_variable ("h", make_function_type (prop_type, unary));
                   make_variable ("p", prop_type); make_variable ("q", prop_type)] in
      let parse = Parser.parse_prop ~scope ~fixed syntax in
      let shows = [Printer.string_of_term_in (Printer.options syntax) scope;
                   Printer.Round_trip.string_of_term_in (Printer.options syntax) scope] in
      List.iter (fun (source, grouped) ->
          let term = parse source in
          check ("the grouping is the one intended: " ^ source) (Kernel.alpha_equal term (parse grouped));
          List.iter (fun show ->
              let printed = show term in
              check ("the display reads back: " ^ source ^ " as " ^ printed) (Kernel.alpha_equal term (parse printed))) shows)
        ["(f p)⁻¹", "invert (f p)"; "f p⁻¹", "f (invert p)"; "(h p q)⁻¹", "invert (h p q)"; "h p⁻¹ q", "h (invert p) q";
         "(f (g p))⁻¹ ∧ f (g p)⁻¹", "invert (f (g p)) ∧ f (invert (g p))";
         "(f p)⁺", "negate_prop (f p)"; "f p⁺", "f (negate_prop p)";
         "f pᶜ", "negate_prop (f p)"; "f (pᶜ)", "f (negate_prop p)"; "h (pᶜ) q", "h (negate_prop p) q"]);
  run "an atom opening with an operand is written as the source writes it" (fun () ->
      (* [T^[k](x)] is an atom, so [f T ^[k] (x)] read back as [f (T^[k](x))]
         but looked like [f T] iterated: an argument that opens with an
         operand and goes on to others is parenthesised, and the mark after
         that operand is written against it, with its brackets. A mark alone
         after an operand, as [p⁺], is no such argument. *)
      let checked = check_document theory {|theory Iterated where
def repeat_nat : ℕ → (ℕ → ℕ) → ℕ → ℕ where repeat_nat n f x = f x
def bump : ℕ → ℕ where bump n = n
notation iterated : f:1001 "^" "[" n:0 "]" "(" x:0 ")" at 1001 = repeat_nat n f x
notation bumped : postfix "⁺" at 1001 = bump
|} |> success in
      let syntax = Theory.syntax checked.theory and scope = Theory.scope checked.theory in
      let unary = make_function_type (nat_type, nat_type) in
      let fixed = [make_variable ("f", unary); make_variable ("t", unary);
                   make_variable ("h", make_function_type (nat_type, unary));
                   make_variable ("k", nat_type); make_variable ("p", nat_type); make_variable ("q", nat_type)] in
      let parse = Parser.parse_prop ~scope ~fixed syntax in
      let options = {(Printer.options syntax) with fixed} in
      List.iter (fun source ->
          let term = parse source in
          List.iter (fun (mode, show) ->
              let printed = show term in
              check_eq ("the " ^ mode ^ " is the source") ~show:Fun.id source printed;
              check ("the " ^ mode ^ " reads back: " ^ printed) (Kernel.alpha_equal term (parse printed)))
            ["display", Printer.string_of_term_in options scope; "round trip", Printer.Round_trip.string_of_term_in options scope])
        ["f (t^[k](p)) = q"; "h (t^[k](p)) q = q"; "t^[k](f p) = t^[k](t^[q](p))"; "(h p)^[k](q) = f p⁺"]);
  run "human previews reject same-named foreign identities before futile readback" (fun () ->
      let syntax = Theory.syntax theory in
      let define rhs =
        let signature, _ = new_basic_definition syntax.signature
            (make_equation (make_variable ("PrintingTwin.flag", prop_type), rhs)) in
        signature, make_constant signature ("PrintingTwin.flag", []) in
      let first, admitted = define truth_term
      and _, foreign = define falsity_term in
      let context = {syntax with Syntax_context.signature = first} in
      let options = Printer.options context in
      check "printed names coincide but actual nominal admission differs"
        (fst (destruct_constant admitted) = fst (destruct_constant foreign)
         && Signature.admits_term first admitted && not (Signature.admits_term first foreign));
      let shown = Printer.string_of_term options admitted in
      check "an admitted declaration keeps ordinary faithful rendering"
        (not (contains shown "[display preview:")
         && Kernel.alpha_equal (Parser.parse_prop context shown) admitted);
      let preview, occurrences = Printer.annotated_term_in options Namespace.empty foreign in
      check "a foreign declaration gets an explicit preview and no false source link"
        (contains preview "outside the display context" && occurrences = []);
      let large = make_conjunctions (List.init 300 (fun _ -> foreign)) in
      let observed = ref 0 in
      let shown, charged = Work_budget.with_limit ~steps:10_000 ~poll:ignore ~observe:(fun () -> incr observed)
          (fun () -> Work_budget.measured (fun () -> Printer.string_of_term options large)) in
      check "foreign previews are bounded, charge nothing and are still observed"
        (charged = 0 && !observed > 0 && String.length shown < 4250
         && contains shown "[display preview:" && contains shown "[display truncated]");
      List.iter (fun fault ->
          check "foreign display preserves caller cancellation, quota and allocation faults"
            (match Work_budget.with_limit ~steps:max_int ~poll:ignore ~observe:(fun () -> raise fault)
                (fun () -> Printer.string_of_term options foreign) with
             | _ -> false | exception error -> error == fault))
        [Control_exception.Cancelled; Control_exception.limit "display parent";
         Work_budget.Exhausted; Out_of_memory];
      let machine = Printer.Round_trip.string_of_term options admitted in
      check "the separately selected source printer still reads back to the admitted identity"
        (Kernel.alpha_equal (Parser.parse_prop context machine) admitted));
  run "displays charge nothing and stop when the work budget's scope cancels them" (fun () ->
      (* What a refusal costs to print is no part of the search that
         refused, so a display charges no budget; the scope's observation
         still runs over it, and cancels it. *)
      let syntax = Theory.syntax theory and scope = Theory.scope theory in
      let n = make_variable ("n", nat_type) in
      let options = {(Printer.options syntax) with fixed = [n]} in
      let term = make_conjunctions (List.init 400 (fun _ -> make_equation (n, n))) in
      let polled limit display =
        let polls = ref 0 in
        match Work_budget.with_limit ~steps:max_int ~poll:ignore ~observe:(fun () ->
            incr polls; if !polls > limit then raise Control_exception.Cancelled) display with
        | (_ : string) -> `Finished !polls
        | exception Control_exception.Cancelled -> `Cancelled in
      List.iter (fun (name, display) ->
          check (name ^ ": charges nothing") (snd (Work_budget.measured display) = 0);
          (* Type read-backs are cached, so the polls are counted warm. *)
          ignore (display ());
          match polled max_int display with
          | `Cancelled -> check (name ^ ": completes without cancellation") false
          | `Finished total ->
              (* Printing comes first and reading back after, so a later
                 cancellation stops the read-back. *)
              List.iter (fun limit ->
                  check (Printf.sprintf "%s: cancelled after %d of %d polls" name limit total)
                    (polled limit display = `Cancelled)) [total / 4; total / 2; 3 * total / 4; total - 1])
        ["human", (fun () -> Printer.string_of_term_in options scope term);
         "round trip", (fun () -> Printer.Round_trip.string_of_term_in options scope term);
         "type", (fun () -> Printer.Round_trip.string_of_type_in options scope (type_of (make_abstraction (n, term))))]);
  run "a human display reads back within a bounded allocation" (fun () ->
      (* A display is printed and then read back to check that it means the
         term. This one allocates about 680 thousand words in all, most of
         them reading the text back: a display that read its text
         back twice, or elaborated more readings of it, would exceed the
         bound. The type read-backs a display caches are warmed first, so
         the bound is that of one display, and the count is of words, not
         time. *)
      let syntax = Theory.syntax theory and scope = Theory.scope theory in
      let parse text = Parser.parse_term ~scope syntax text in
      let show = Printer.string_of_term_in (Printer.options syntax) scope in
      let term = parse "∀(f : ℕ → ℕ) (n : ℕ). (∃m. m + 1 = f (n + 2) ∧ m ≠ n) ∨ (∀k. k + n = f k ⇒ f (f k) = k + 1)" in
      ignore (show term);
      let before = Gc.minor_words () in
      let printed = show term in
      let allocated = Gc.minor_words () -. before in
      check "the display reads back" (Kernel.alpha_equal term (parse printed));
      check (Printf.sprintf "one display allocates at most a million words (%.0f)" allocated) (allocated < 1_000_000.));
  finish ()
