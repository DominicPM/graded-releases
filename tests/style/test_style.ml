(** Each text-style rule reports what it describes, and only that: each is
    run on a theory that breaks it and on the same theory written to it. *)
open Graded
open Check

(* A documented theory: its body begins on line 4. *)
let theory body = "/// An example.\ntheory Example where\n\n" ^ body

(* The findings for a text, as [line: message]. *)
let findings text =
  List.map (fun (line, message) -> Printf.sprintf "%d: %s" line message) (Style.check_file text)

let show = String.concat "; "

(* [broken] reports [finding] and [kept], the same written to the rule, has
   no finding at all. *)
let rule name ~finding broken kept =
  run name (fun () ->
      check (name ^ ": " ^ show (findings broken)) (List.mem finding (findings broken));
      check_eq (name ^ ", written to the rule") ~show [] (findings kept))

let () =
  rule "a method of any name alone in parentheses"
    ~finding:"5: an argument-less tactic is parenthesised"
    (theory "/// A fact.\nlemma a: shows ⊤ by (smt)\n")
    (theory "/// A fact.\nlemma a: shows ⊤ by smt\n");
  rule "a method alone in parentheses after a proof step's apply"
    ~finding:"7: an argument-less tactic is parenthesised"
    (theory "/// A fact.\nlemma a: shows ⊤\nproof -\n  apply (truth)\nqed\n")
    (theory "/// A fact.\nlemma a: shows ⊤\nproof -\n  apply truth\nqed\n");
  run "the text rules alone know a parenthesised method by its form, not its name" (fun () ->
      check "a solver" (Style.check_text "lemma a: shows ⊤ by (smt)\n" = [1, "an argument-less tactic is parenthesised"]);
      check "a function whose name ends in by" (Style.check_text "lemma a: shows nearby (x)\n" = []);
      check "a function apply" (Style.check_text "lemma a: shows apply (f)\n" = []));
  run "a parenthesised method that another method follows keeps its parentheses" (fun () ->
      let text = theory "/// A fact.\nlemma a: shows f = g\n  by (ext) (simp add: x)\n" in
      check_eq "nothing to report" ~show [] (findings text);
      check_eq "nothing to fix" ~show:Fun.id text (Result.get_ok (Style.fix text)));
  run "a parenthesised method in a comment, or with arguments, is as it should be" (fun () ->
      check_eq "a comment" ~show [] (findings (theory "/// A fact.\nlemma a: shows ⊤ by truth // not by (simp)\n"));
      check_eq "arguments" ~show [] (findings (theory "/// A fact.\nlemma a: shows ⊤ by (simp add: refl)\n")));
  rule "documentation set off before every kind of declaration, a codata among them"
    ~finding:"6: documentation is not preceded by a blank line"
    (theory "/// A fact.\nlemma a: shows ⊤ by truth\n/// A stream.\ncodata stream α where\n  /// The first element.\n  head : α,\n  /// The rest.\n  tail : stream α\n")
    (theory "/// A fact.\nlemma a: shows ⊤ by truth\n\n/// A stream.\ncodata stream α where\n  /// The first element.\n  head : α,\n  /// The rest.\n  tail : stream α\n");
  rule "documentation attached to what it documents, within and after the block"
    ~finding:"5: a blank line separates documentation from what it documents"
    (theory "/// A fact,\n\n/// stated twice.\n\nlemma a: shows ⊤ by truth\n")
    (theory "/// A fact,\n/// stated twice.\n// A remark.\nlemma a: shows ⊤ by truth\n");
  run "fixing attaches detached documentation, keeping the comments between" (fun () ->
      let broken = theory "/// A fact,\n\n\n/// stated twice.\n// A remark.\n\nlemma a: shows ⊤ by truth\n" in
      let fixed = theory "/// A fact,\n/// stated twice.\n// A remark.\nlemma a: shows ⊤ by truth\n" in
      check_eq "fixed" ~show:Fun.id fixed (Result.get_ok (Style.fix broken));
      check_eq "fixed once" ~show:Fun.id fixed (Result.get_ok (Style.fix fixed)));
  rule "an and of a local claim right-aligned with its group's head"
    ~finding:"8: a local clause is not right-aligned"
    (theory "/// A fact.\nlemma a: shows ⊤\nproof -\n  have ⊤ if ⊤\n     and ⊤\n    by truth\n  show ⊤\n    by truth\nqed\n")
    (theory "/// A fact.\nlemma a: shows ⊤\nproof -\n  have ⊤ if ⊤\n        and ⊤\n    by truth\n  show ⊤\n    by truth\nqed\n");
  run "fixing splits clauses sharing a line under their group's head, moving what continues them" (fun () ->
      let lemma body = theory ("/// A fact.\nlemma a:\n    fixes p q r : prop\n" ^ body
                               ^ "using assms by auto\n") in
      let fixes ~expected broken =
        check_eq "fixed" ~show:Fun.id expected (Result.get_ok (Style.fix broken));
        check_eq "fixed once" ~show:Fun.id expected (Result.get_ok (Style.fix expected)) in
      fixes ~expected:(lemma "  assumes p\n      and q\n      and r\n    shows p\n")
        (lemma "  assumes p and q and r\n    shows p\n");
      let claim body = theory ("/// A fact.\nlemma a:\n    fixes p q r : prop\n  assumes p\n    shows p\nproof -\n"
                               ^ body ^ "  show p\n    using assms by auto\nqed\n") in
      fixes ~expected:(claim "  have p if p\n        and q\n        and r\n    using that by auto\n")
        (claim "  have p if p and q and r\n    using that by auto\n");
      fixes ~expected:(claim "  obtain s where s = p\n             and s = q\n             and s = r\n    by auto\n")
        (claim "  obtain s where s = p and s = q and s = r\n    by auto\n");
      (* An [and] already beginning a line at another column joins the group. *)
      fixes ~expected:(claim "  have p if p\n        and q\n        and r\n    using that by auto\n")
        (claim "  have p if p\n     and q and r\n    using that by auto\n");
      fixes ~expected:(claim "  have q if q for x y :: prop\n              and z :: nat\n    using that by auto\n")
        (claim "  have q if q for x y :: prop\n             and z :: nat\n    using that by auto\n");
      fixes ~expected:(claim "  obtain s where s = p\n             and s =\n               q\n    by auto\n")
        (claim "  obtain s where s = p\n       and s =\n         q\n    by auto\n");
      (* A continuation at the step's own indentation stays, while the
         clause it continues moves to its group's head, which splitting the
         fixed group before it has moved. *)
      fixes ~expected:(claim "  obtain s :: prop\n     and t :: nat where s = p\n                    and s =\n    q\n    by auto\n")
        (claim "  obtain s :: prop and t :: nat where s = p and s =\n    q\n    by auto\n"));
  rule "a premise stated in the conclusion"
    ~finding:"7: a premise is stated in the conclusion; state it as an assumption"
    (theory "/// A fact.\nlemma a:\n    fixes p q : prop\n    shows p ⇒ p ∨ q\nby auto\n")
    (theory "/// A fact.\nlemma a:\n    fixes p q : prop\n  assumes p\n    shows p ∨ q\nusing assms by auto\n");
  run "fixing makes the premises of a conclusion assumptions, chained into the proof" (fun () ->
      let lemma body = theory ("/// A fact.\nlemma a:\n    fixes p q r : prop\n" ^ body) in
      let fixes ~expected broken =
        check_eq "fixed" ~show:Fun.id expected (Result.get_ok (Style.fix broken));
        check_eq "fixed once" ~show:Fun.id expected (Result.get_ok (Style.fix expected)) in
      fixes ~expected:(lemma "  assumes p\n      and q\n    shows p ∧ q\nusing assms by auto\n")
        (lemma "    shows p ⇒ q ⇒ p ∧ q\nby auto\n");
      fixes ~expected:(lemma "  assumes r\n      and p\n    shows p ∧ r\nusing assms ‹p› by auto\n")
        (lemma "  assumes r\n    shows p ⇒ p ∧ r\nusing assms by auto\n");
      (* Brackets enclosing the conclusion go, unless an implication within
         them would then read as more premises. *)
      fixes ~expected:(lemma "  assumes p\n    shows q ∨ p\nusing assms by auto\n")
        (lemma "    shows p ⇒ (q ∨ p)\nby auto\n");
      fixes ~expected:(lemma "  assumes p\n    shows (q ⇒ p)\nusing assms by auto\n")
        (lemma "    shows p ⇒ (q ⇒ p)\nby auto\n");
      fixes ~expected:(lemma "  assumes p\n    shows p\nusing assms proof (induct p)\nqed\n")
        (lemma "    shows p ⇒ p\nproof (induct p)\nqed\n");
      let unchanged text = check_eq "not a premise of the whole conclusion" ~show []
          (findings (theory ("/// A fact.\nlemma a:\n  fixes p q r : prop\n  shows " ^ text ^ "\nby auto\n"))) in
      unchanged "∀x : prop. x ⇒ x";
      unchanged "(p ⇒ q) ∧ r";
      unchanged "(p ⇔ q) ⇔ (p ⇒ q)";
      unchanged "h: p ⇒ q ∨ p");
  rule "a label never used"
    ~finding:"10: the label unused is never used; leave the fact unnamed"
    (theory "/// A fact.\nlemma a:\n    fixes p q r : prop\n  assumes p\n    shows p\nproof -\n  have unused: p\n\
             \    using assms by auto\n  show p\n    using assms by auto\nqed\n")
    (theory "/// A fact.\nlemma a:\n    fixes p q r : prop\n  assumes p\n    shows p\nproof -\n  have p\n\
             \    using assms by auto\n  show p\n    using assms by auto\nqed\n");
  run "fixing leaves unnamed a fact whose label is never used" (fun () ->
      let claim body = theory ("/// A fact.\nlemma a:\n    fixes p q r : prop\n  assumes p\n    shows p\nproof -\n"
                               ^ body ^ "  show p\n    using assms by auto\nqed\n") in
      let fixes ~expected broken =
        check_eq "fixed" ~show:Fun.id expected (Result.get_ok (Style.fix broken));
        check_eq "fixed once" ~show:Fun.id expected (Result.get_ok (Style.fix expected)) in
      fixes ~expected:(claim "  assume q\n") (claim "  assume h: q\n");
      fixes ~expected:(claim "  assume q\n     and r\n") (claim "  assume h: q and k: r\n");
      fixes ~expected:(claim "  assume q\n     and k: r\n  have r\n    using k by auto\n")
        (claim "  assume h: q\n     and k: r\n  have r\n    using k by auto\n");
      fixes ~expected:(claim "  have p if q\n        and r\n    using that by auto\n")
        (claim "  have p if h: q and k: r\n    using that by auto\n");
      fixes ~expected:(claim "  obtain s where s = p\n    by auto\n") (claim "  obtain s where h: s = p\n    by auto\n");
      fixes ~expected:(claim "  have p\n  proof -\n    have q\n      by auto\n    show p\n      by auto\n  qed\n")
        (claim "  have outer: p\n  proof -\n    have inner: q\n      by auto\n    show p\n      by auto\n  qed\n");
      let used = claim "  have used: q\n    by auto\n  have p\n    using used by auto\n" in
      check_eq "a label cited later stays" ~show [] (findings used));
  run "a step after the brace that opens its scope stands at its own column" (fun () ->
      let text = theory "/// A fact.\nlemma a:\n    fixes p : prop\n  assumes p\n    shows p\nproof -\n  { assume p\n    then have p\n      by auto }\n  then show p\n    using assms by auto\nqed\n" in
      check_eq "nothing to report" ~show [] (findings text);
      check_eq "nothing to fix" ~show:Fun.id text (Result.get_ok (Style.fix text)));
  rule "documentation spelt the British way"
    ~finding:"4: documentation spells normalized the American way; write normalised"
    (theory "/// A normalized fact.\nlemma a: shows ⊤ by truth\n")
    (theory "/// A normalised fact.\nlemma a: shows ⊤ by truth\n");
  run "fixing respells documentation prose alone" (fun () ->
      let documented text = theory (text ^ "lemma a: shows ⊤ by truth\n") in
      let broken = documented "/// The `normalize` map, $\\text{color}$, [a link](http://x.org/color),\n\
                               /// a color, normalize_all, Gray's code.\n/// ```\n/// color\n/// ```\n\
                               /// \\node[fill=gray, anchor=center] {a color};\n/// a color \\centering here.\n\
                               /// [labeled, color] a color.\n" in
      let fixed = documented "/// The `normalize` map, $\\text{color}$, [a link](http://x.org/color),\n\
                              /// a colour, normalize_all, Gray's code.\n/// ```\n/// color\n/// ```\n\
                              /// \\node[fill=gray, anchor=center] {a color};\n/// a color \\centering here.\n\
                              /// [labeled, color] a color.\n" in
      check_eq "fixed" ~show:Fun.id fixed (Result.get_ok (Style.fix broken));
      check_eq "a capitalised word, which may be a name, is left" ~show [] (findings fixed));
  rule "a long qualifier written again and again"
    ~finding:"5: the qualifier Sets.ZFC.Pairs is written three times or more; open its namespace or give it an alias"
    (theory "/// A fact.\nlemma a: shows Sets.ZFC.Pairs.pair = Sets.ZFC.Pairs.pair ∧ Sets.ZFC.Pairs.left = Sets.ZFC.Pairs.left by auto\n")
    (theory "/// A fact.\nlemma a: shows Pairs.pair = Pairs.pair ∧ Pairs.left = Sets.ZFC.Pairs.left by auto\n");
  run "advice on long lines, long citations and deep transformations" (fun () ->
      let text = theory ("/// A fact.\nlemma a: shows p\n  using f1 f2 f3 f4 f5 f6 f7 f8 f9 g[OF h[OF i[OF j]]]\n  by (simp; auto; blast; simp)\n"
                         ^ "/// " ^ String.make 130 'x' ^ "\nlemma b: shows p by (simp add: a b c d e f g h i j k)\n") in
      check_eq "advice" ~show
        ["6: [OF] transformations nest three deep; name the intermediate facts";
         "6: the step cites 10 facts; group them or prove an intermediate fact";
         "7: the method script combines 4 methods; give the proof structure";
         "8: the line is 134 characters long; break it at a natural point";
         "9: the method is given 11 facts; group them in a named collection or prove a lemma"]
        (List.map (fun (line, message) -> Printf.sprintf "%d: %s" line message) (Style.advice text));
      check_eq "advice is no finding" ~show [] (findings text |> List.filter (fun finding ->
          Graded.Text.contains finding "facts" || Graded.Text.contains finding "characters")));
  run "advice on deep nesting counts blocks once per proof" (fun () ->
      (* [levels] blocks, each but the innermost proving its thesis by a
         nested block, every block also closing a step by a terminal [by]. *)
      let nested levels =
        let pad depth = String.make (2 * depth) ' ' in
        let rec block depth =
          if depth = levels then [pad depth ^ "show p by simp"]
          else [pad depth ^ "have p by simp"; pad depth ^ "show p"; pad depth ^ "proof -"] @ block (depth + 1) @ [pad depth ^ "qed"] in
        theory ("/// A fact.\nlemma a: shows p\nproof -\n" ^ String.concat "\n" (block 1) ^ "\nqed\n") in
      let deep = List.filter (fun (_, message) -> Graded.Text.contains message "nest") in
      check_eq "five blocks are not deep" ~show [] (List.map snd (deep (Style.advice (nested 5))));
      check_eq "six blocks are reported once, at the sixth" ~show
        ["21: proofs nest six deep here; move the inner argument into a lemma"]
        (List.map (fun (line, message) -> Printf.sprintf "%d: %s" line message) (deep (Style.advice (nested 7)))));
  rule "a block that only shows its thesis"
    ~finding:"9: a one-method proof is wrapped in a redundant proof block"
    (theory "/// A fact.\nlemma a:\n    fixes p : prop\n  assumes p\n    shows p\nproof -\n  show ?thesis\n    using assms by auto\nqed\n")
    (theory "/// A fact.\nlemma a:\n    fixes p : prop\n  assumes p\n    shows p\nusing assms by auto\n");
  run "fixing replaces a block that only shows its thesis by the show's justification" (fun () ->
      let lemma ?(shows = "p ∨ q") body =
        theory ("/// A fact.\nlemma a:\n    fixes p q : prop\n  assumes p\n    shows " ^ shows ^ "\n" ^ body) in
      let fixes ~expected broken =
        check_eq "fixed" ~show:Fun.id expected (Result.get_ok (Style.fix broken));
        check_eq "fixed once" ~show:Fun.id expected (Result.get_ok (Style.fix expected)) in
      fixes ~expected:(lemma "using assms\nby auto\n") (lemma "proof -\n  from assms show ?thesis\n    by auto\nqed\n");
      fixes ~expected:(lemma "using assms\nby auto\n") (lemma "proof -\n  show p ∨ q\n    using assms by auto\nqed\n");
      fixes ~expected:(lemma "proof (rule x)\n  show p\n    using assms by auto\nqed\n")
        (lemma "proof -\n  show ?thesis\n  proof (rule x)\n    show p\n      using assms by auto\n  qed\nqed\n");
      let kept text = check_eq "kept" ~show:Fun.id text (Result.get_ok (Style.fix text)) in
      (* Another statement, or a claim whose goal its premises change. *)
      kept (lemma "proof -\n  show q ∨ p\n    using assms by auto\nqed\n");
      kept (lemma ~shows:"p" "proof -\n  have p if p\n  proof -\n    show p\n      using that by auto\n  qed\n  then show p\n    by auto\nqed\n"));
  rule "every case shown by the same method"
    ~finding:"7: every case is shown by the same method; follow the proof method with it"
    (theory "/// A fact.\nlemma a:\n  shows P n\nproof (induct n)\n  case Zero\n  then show ?case\n    by simp\nnext\n  case (Suc n)\n  then show ?case\n    by simp\nqed\n")
    (theory "/// A fact.\nlemma a:\n  shows P n\nby (induct n) simp\n");
  run "cases shown by different methods or facts keep their proof" (fun () ->
      let kept text = check_eq "kept" ~show:Fun.id text (Result.get_ok (Style.fix text)) in
      kept (theory "/// A fact.\nlemma a:\n  shows P n\nproof (induct n)\n  case Zero\n  then show ?case\n    by simp\nnext\n  case (Suc n)\n  then show ?case\n    by auto\nqed\n");
      kept (theory "/// A fact.\nlemma a:\n  shows P n\nproof (induct n)\n  case Zero\n  then show ?case\n    by simp\nnext\n  case (Suc n)\n  show ?case\n    using Suc by simp\nqed\n"));
  rule "an assumption cited by its position"
    ~finding:"10: an assumption is cited by its position, as assms(1); cite it by its label or its statement"
    (theory "/// A fact.\nlemma a:\n    fixes p q : prop\n  assumes h: p\n      and q\n    shows p\nusing assms(1) by auto\n")
    (theory "/// A fact.\nlemma a:\n    fixes p q : prop\n  assumes h: p\n      and q\n    shows p\nusing h by auto\n");
  run "fixing cites an assumption by its label, as assms alone, or by its statement" (fun () ->
      let lemma assumptions proof = theory ("/// A fact.\nlemma a:\n    fixes p q : prop\n" ^ assumptions
                                            ^ "    shows p\n" ^ proof) in
      let fixes ~expected broken =
        check_eq "fixed" ~show:Fun.id expected (Result.get_ok (Style.fix broken));
        check_eq "fixed once" ~show:Fun.id expected (Result.get_ok (Style.fix expected)) in
      fixes ~expected:(lemma "  assumes h: p\n      and q\n" "using h by auto\n")
        (lemma "  assumes h: p\n      and q\n" "using assms(1) by auto\n");
      fixes ~expected:(lemma "  assumes p\n" "using assms by auto\n") (lemma "  assumes p\n" "using assms(1) by auto\n");
      fixes ~expected:(lemma "  assumes p ∧\n          q\n      and q\n" "using ‹p ∧ q› by auto\n")
        (lemma "  assumes p ∧\n          q\n      and q\n" "using assms(1) by auto\n");
      (* A label the proof binds again names something else there. *)
      let rebound = "proof -\n  have h: q\n    using assms(2) by auto\n  show p\n    using assms(1) by auto\nqed\n" in
      fixes ~expected:(lemma "  assumes h: p\n      and q\n"
                         "proof -\n  have h: q\n    using ‹q› by auto\n  show p\n    using ‹p› by auto\nqed\n")
        (lemma "  assumes h: p\n      and q\n" rebound);
      let attributed = lemma "  assumes p\n      and q\n" "by (simp add: assms(1)[symmetric])\n" in
      check_eq "an unlabelled assumption with an attribute is reported and left" ~show:Fun.id attributed
        (Result.get_ok (Style.fix attributed));
      (* Cited with an attribute once, the position is left everywhere. *)
      let mixed = lemma "  assumes p\n      and q\n"
          "proof -\n  have q\n    by (simp add: assms(1)[symmetric])\n  show p\n    using assms(1) by auto\nqed\n" in
      check_eq "a position cited once with an attribute is left wherever it is cited" ~show:Fun.id mixed
        (Result.get_ok (Style.fix mixed));
      let beyond = lemma "  assumes p\n      and q\n" "using assms(3) by auto\n" in
      check_eq "a position past the assumptions is reported and left" ~show:Fun.id beyond (Result.get_ok (Style.fix beyond)));
  rule "imports one to a line"
    ~finding:"4: imports share a line"
    (theory "import Alpha import Beta\n")
    (theory "import Alpha\nimport Beta\n");
  rule "imports without blank lines between them"
    ~finding:"6: imports are separated by a blank line"
    (theory "import Alpha\n\nimport Beta\n")
    (theory "import Alpha\nimport Beta\n");
  rule "a blank line after the theory header"
    ~finding:"3: the theory header is not followed by a blank line"
    "/// An example.\ntheory Example where\n/// A fact.\nlemma a: shows ⊤ by truth\n"
    (theory "/// A fact.\nlemma a: shows ⊤ by truth\n");
  rule "statement clauses right-aligned"
    ~finding:"7: a statement clause is not right-aligned"
    (theory "/// A fact.\nlemma a:\n  fixes p : prop\n   shows p ⟶ p\nby auto\n")
    (theory "/// A fact.\nlemma a:\n  fixes p : prop\n  shows p ⟶ p\nby auto\n");
  rule "one assumption to a clause line"
    ~finding:"7: assumptions share a clause line"
    (theory "/// A fact.\nlemma a:\n    fixes p q : prop\n  assumes p and q\n    shows p\nusing assms by auto\n")
    (theory "/// A fact.\nlemma a:\n    fixes p q : prop\n  assumes p\n      and q\n    shows p\nusing assms by auto\n");
  rule "a step's justification on the next line"
    ~finding:"7: a step and its justification share a line"
    (theory "/// A fact.\nlemma a: shows ⊤\nproof -\n  have ⊤ by truth\n  then show ?thesis\n    by assumption\nqed\n")
    (theory "/// A fact.\nlemma a: shows ⊤\nproof -\n  have ⊤\n    by truth\n  then show ?thesis\n    by assumption\nqed\n");
  rule "trailing whitespace on code and line comments, not inside a block comment"
    ~finding:"4: trailing whitespace"
    (theory "// A remark. \n/* A note \n   over lines. */\n\n/// A fact.\nlemma a: shows ⊤ by truth\n")
    (theory "// A remark.\n/* A note \n   over lines. */\n\n/// A fact.\nlemma a: shows ⊤ by truth\n");
  rule "a documentation exemption on its own line, beside comments only"
    ~finding:"7: a documentation exemption is not on its own line"
    (theory "/// A fact.\nlemma a: shows ⊤ by truth\n\n#[allow(missing_documentation)] lemma b: shows ⊤ by truth\n")
    (theory "/// A fact.\nlemma a: shows ⊤ by truth\n\n/* An aside. */ #[allow(missing_documentation)] // Unremarkable.\nlemma b: shows ⊤ by truth\n");
  run "fixing corrects layout, changes nothing else, and is done once" (fun () ->
      let broken =
        "/// An example.\ntheory Example where\nimport Alpha\n\nimport Beta\n/// A fact.\nlemma a:\n  fixes p q : prop\n\
         \  assumes p and q\n    shows p   \nproof -\n    have p using assms by auto\n  then show ?thesis\n    by assumption\n\
         qed\n\n\n/// Another.\nlemma b:\n  fixes s : string\n    shows s = \"one\n  two\"\nby auto\n" in
      let fixed =
        "/// An example.\ntheory Example where\n\nimport Alpha\nimport Beta\n\n/// A fact.\nlemma a:\n    fixes p q : prop\n\
         \  assumes p\n      and q\n    shows p\nproof -\n  have p\n    using assms\n    by auto\n  then show ?thesis\n\
         \    by assumption\nqed\n\n/// Another.\nlemma b:\n  fixes s : string\n  shows s = \"one\n  two\"\nby auto\n" in
      check "the text is broken" (findings broken <> []);
      check_eq "fixed" ~show:Fun.id fixed (Result.get_ok (Style.fix broken));
      check_eq "nothing remains" ~show [] (findings fixed);
      check_eq "fixed once" ~show:Fun.id fixed (Result.get_ok (Style.fix fixed)));
  run "fixing rewrites what the source determines and keeps the parsed theory" (fun () ->
      let broken = "/// An example.\ntheory A.Example where\n\nopen import Prelude.Nat\nimport Beta\n\
         import Alpha\n\nsection \"Facts\"\n\n/// A fact.\nlemma a:\n  fixes x : nat\n\
         \    and y : nat\n  shows p\nproof -\n  show ?thesis\n    by (simp)\nqed\n\n/// Another.\n\
         lemma b:\n  shows p\nproof -\n  fix u : nat\n  fix v : nat\n  assume a: P\n  assume Q\n\
         \  have q\n    by simp add: a\n  then show ?thesis\n    by (assumption)\nqed\n" in
      let fixed = "/// An example.\ntheory A.Example where\n\nimport Alpha\nimport Beta\n\nsection Facts\n\n\
         /// A fact.\nlemma a:\n  fixes x y : nat\n  shows p\nby simp\n\n/// Another.\nlemma b:\n\
         \  shows p\nproof -\n     fix u v : nat\n  assume a: P\n     and Q\n  have q\n\
         \    by (simp add: a)\n  then show ?thesis\n    by assumption\nqed\n" in
      check_eq "fixed" ~show:Fun.id fixed (Result.get_ok (Style.fix broken));
      check_eq "nothing remains" ~show [] (findings fixed);
      check_eq "fixed once" ~show:Fun.id fixed (Result.get_ok (Style.fix fixed)));
  run "fixing puts a documentation exemption on its own line" (fun () ->
      let text = theory "/// A fact.\nlemma a: shows p by simp\n\n#[allow(missing_documentation)] lemma b: shows p by simp\n" in
      check_eq "fixed" ~show:Fun.id
        (theory "/// A fact.\nlemma a: shows p by simp\n\n#[allow(missing_documentation)]\nlemma b: shows p by simp\n")
        (Result.get_ok (Style.fix text)));
  run "locale clauses after a parent line up with the first clause" (fun () ->
      let locale ands = theory ("/// A pair.\nlocale Pair =\n    Left: Basic x\n  + fixes x : nat\n" ^ ands ^ "and y : int\n") in
      check_eq "aligned" ~show [] (findings (locale "      "));
      check_eq "fixed" ~show:Fun.id (locale "      ") (Result.get_ok (Style.fix (locale "    "))));
  run "an end that shares a line moves to its own" (fun () ->
      let text = theory "namespace N where\n  /// A fact.\n  lemma a: shows p by simp  end\n" in
      check_eq "fixed" ~show:Fun.id (theory "namespace N where\n  /// A fact.\n  lemma a: shows p by simp\nend\n")
        (Result.get_ok (Style.fix text)));
  run "a repeated step after one of the other kind is left to be reported" (fun () ->
      let text = theory "/// A fact.\nlemma a:\n  shows p\nproof -\n     fix u : nat\n  assume P\n     fix v : nat\n  show ?thesis\n    by assumption\nqed\n" in
      check_eq "unchanged" ~show:Fun.id text (Result.get_ok (Style.fix text));
      check_eq "reported" ~show ["10: repeat fix in a local parameter or assumption group; use and"] (findings text));
  finish ()
