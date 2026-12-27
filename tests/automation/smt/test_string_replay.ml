(** The engine route proves goals about memberships of source words in the
    languages of extended expressions, through a strings interface, by
    replaying the engine's unfoldings of those memberships with the
    interface's membership laws: the language of no word, of the empty
    word, a class of letters by its letters in the alphabet, and an
    expression by its derivatives. A clause by derivatives, whose first
    letter and rest are the engine's own nodes, is replayed at the source
    terms those nodes denote. The first clause of a denied membership in a
    class or a compound expression is refused before replay, since a source
    word may hold a character beyond SMT-LIB's alphabet. *)
open Graded
open Check
open Kernel

let regex = "Computability.FormalLanguage.Regular.Expression.Extended.Basic"
let classes = "Computability.FormalLanguage.Regular.Expression.Extended.Classes"
let unfolding = "Computability.FormalLanguage.Regular.Expression.Extended.Unfolding"
let correctness = "Computability.FormalLanguage.Regular.Expression.Extended.Correctness"
let reglan = "Logic.SMT.Strings.Theory.RegLan"
let imports =
    ["Algebra.Monoid"; "Algebra.OrderedSemiring"; "Algebra.Semiring";
     "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra"; "Arithmetic.Natural.Basic";
     "Arithmetic.Natural.Bounds"; "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Decision";
     "Arithmetic.Natural.Subtraction";
     "Computability.FormalLanguage.Alphabet"; regex; unfolding;
     "Data.Boolean.Basic"; "Data.Char.Basic"; "Data.Char.Equality";
     "Data.List.Basic"; "Data.List.Equality"; "Data.List.Prefix"; "Data.Nat.Equality"; "Data.String.Basic";
     "Foundations.DecidableEquality";
     "Logic.SMT.Strings.Reflection"; "Order.Linear"; "Sets.Set.Basic"]
module Fixture = Fixture.Make (struct let theories = imports @ [classes; correctness; reglan] end)

let theory = (success (check_document Fixture.theory
    ("theory StringReplayFixture where\n"
     ^ String.concat "" (List.map (fun name -> "open import " ^ name ^ "\n") imports)
     ^ String.concat "" (List.map (fun name -> "import " ^ name ^ "\n") [classes; correctness; reglan])))).theory
let signature = Theory.signature theory
let syntax = Theory.syntax theory
let parse text = Parser.parse_term syntax ~scope:(Theory.scope theory) text
let typed text ty = parse ("(" ^ text ^ " : " ^ ty ^ ")")
let fact name = List.hd (Theory.fact theory (Ident.of_string name)).theorems
let control () = Search_control.start {Search_control.default with max_steps = 10_000_000}
let show = Printer.string_of_term (Printer.options syntax)

let roles =
  List.map (fun (role, (text, ty)) -> role, typed text ty)
    (["source_append", ("Data.List.Basic.append", "string → string → string");
      "source_length", ("Data.List.Basic.length", "string → ℕ");
      "empty_word", ("Data.List.Basic.Nil", "string");
      "source_take", ("Data.List.Basic.take", "ℕ → string → string");
      "source_drop", ("Data.List.Basic.drop", "ℕ → string → string");
      "coding", (reglan ^ ".unicode_coding", regex ^ ".coding char");
      "word_cons", ("Data.List.Basic.Cons", "char → string → string");
      "character", ("Data.Char.Basic.char_of", "ℕ → char");
      "regex_language", (regex ^ ".regex_language", regex ^ ".coding char → " ^ regex ^ ".regex → set string");
      "word_member", ("Sets.Set.Basic.member", "string → set string → prop")])

(* The membership laws, by role, as the strings interface binds them. *)
let laws =
  List.map (fun (role, name) -> role, fact name)
    (["regex_language_word_over", regex ^ ".regex_language_word_over";
      "nullable_language", regex ^ ".nullable_language";
      "char_of_code", "Data.Char.Basic.char_of_code";
      "pair_injective", "Prelude.Product.pair_inj_eq"]
     @ List.map (fun law -> law, unfolding ^ "." ^ law)
         ["empty_language"; "epsilon_language"; "no_characters_language"; "characters_letters_language";
          "characters_append_language"; "interval_halves_language"; "interval_point_language"; "outside_language";
          "derivatives_cover_word"; "derivatives_step_word"; "accepts_every_word_language"]
     @ List.map (fun law -> law, correctness ^ "." ^ law)
         ["everything_member"; "intersection_language"; "witness_no_word_language"])

let entry ?(laws = laws) () =
  Reflection_registry.entry signature ~name:(Ident.of_string "StringReplayFixture.words") ~handler:"string"
    ~carrier:(type_of (parse "(\"\" : string)"))
    ~checker:(parse "Logic.SMT.Strings.Reflection.checked")
    ~interpretation:(parse "Logic.SMT.Strings.Reflection.valid")
    ~soundness:(fact "Logic.SMT.Strings.Reflection.soundness")
    ~terms:roles
    ~facts:(["take_drop", fact "Data.List.Basic.take_drop";
             "take_append_length", fact "Data.List.Prefix.take_append_length";
             "drop_append_length", fact "Data.List.Prefix.drop_append_length"] @ laws) ()

let interfaces ?laws () = Reflection_registry.register Reflection_registry.empty (entry ?laws ())

let goal premises conclusion =
  let premises = List.map parse premises and w = parse conclusion in
  let ctx = List.sort_uniq alpha_compare (List.concat_map free_variables (w :: premises)) in
  {Tactics.ctx; asl = List.map (fun premise -> "", Conversion.assumption premise) premises;
   ambient = []; w; bound = World.intuitionistic}

let environments control =
  let arithmetic = Theory.algebra theory ~control ~show in
  arithmetic, Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) arithmetic

let prove premises conclusion =
  let control = control () in
  let arithmetic, computation = environments control in
  let goal = goal premises conclusion in
  goal, Smt_route.prove ~control ~signature ~arithmetic ~computation ~interfaces:(interfaces ())
    ~datatypes:syntax.datatypes ~search:(Smt_route.engine ~control ?work:None ()) [] goal

let member w r = "(" ^ w ^ " : string) ∈ regex_language " ^ reglan ^ ".unicode_coding (" ^ r ^ ")"
let interval lo hi = classes ^ ".Interval " ^ string_of_int lo ^ " " ^ string_of_int hi
let letters intervals =
  "Characters [" ^ String.concat "; " (List.map (fun (lo, hi) -> interval lo hi) intervals) ^ "]"
let a = letters [97, 97]

let proved name premises conclusion =
  run name (fun () ->
      match prove premises conclusion with
      | goal, Smt_route.Proved theorem ->
          check "the theorem concludes the goal" (alpha_equal (Kernel.conclusion theorem) goal.w);
          check "it rests on the goal's premises alone"
            (List.for_all (fun h -> List.exists (fun (_, p) -> alpha_equal h (Kernel.conclusion p)) goal.asl)
               (hypotheses theorem));
          check "the grade is I" (World.leq (grade theorem) World.intuitionistic)
      | _, Classical _ -> failwith "the route used reductio"
      | _, (Refused reason | Defect reason) -> failwith reason)

module Engine = Graded_solvers.Smt_engine
module SMT = Engine.Logic.SMT
module Basic = SMT.Certificate.Basic
module LRAT = Engine.Logic.Propositional.CNF.Proof.LRAT
module Strings = SMT.Strings.Theory.Certificate

let number = Graded_rational.natural_of_small
let no_blast = {SMT.BitVector.Theory.Blast.Certificate.entries = []; links = []; wire_bound = number 0}

(* Falsity from the assertions given, by replay of the certificate that
   [refutation] builds from the assertions' positions and the arguments of
   the node at each position. *)
let replay_with assertions refutation =
  let control = control () in
  let arithmetic, computation = environments control in
  let atoms = List.map parse assertions in
  let context = List.sort_uniq alpha_compare (List.concat_map free_variables atoms) in
  let carrier ty = Result.to_option
      (Linear_arithmetic.ordered_carrier arithmetic ~context ~bound:World.intuitionistic ty) in
  let quotation = Smt_terms.create ~control ~signature ~carrier ~datatypes:syntax.datatypes
      ~strings:(Reflective_strings.create signature (entry ())) () in
  let positions = List.map (Smt_terms.quote quotation) atoms in
  let arguments position = (Smt_terms.node quotation position).arguments in
  let theorem = Certificate_replay.replay ~control ~signature ~context ~bound:World.intuitionistic ~computation
      quotation ~assertions:(List.map2 (fun position atom -> position, Conversion.assumption atom) positions atoms)
      (refutation positions arguments) in
  check "the conclusion is falsity" (alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
  check "it rests on the assertions alone"
    (List.for_all (fun h -> List.exists (alpha_equal h) atoms) (hypotheses theorem));
  check "the grade is I" (World.leq (grade theorem) World.intuitionistic)

(* [replay_with] given the position of the argument of each denial among
   the assertions, and its own position for any other assertion. *)
let replay assertions refutation =
  replay_with assertions (fun positions arguments ->
      refutation positions (List.map (fun position -> match arguments position with
          | [argument] -> Smt_terms.index argument
          | _ -> position) positions))

let definition at = Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number at, number 0))
let positive k = Engine.Positive (number k) and negative k = Engine.Negative (number k)
let lemma id literals leaf = LRAT.Lemma (number id, literals, leaf)
let unfold_denied m k = Basic.String (Strings.UnfoldNegated (number m, number k))

(* The denial of [x ∈ a*] and [x = ε], the variables 0 and 1, refuted by
   the clause [m; ¬(x = ε)] of the denial, the variable 2, of a closure,
   which accepts the empty word: its third, after the cover and the one
   step by the class [a] whose derivative is not empty. *)
let ending positions denied =
  let m = List.nth denied 0 in
  Basic.Refutation ([], [Some (number m)], no_blast,
    [lemma 2 [positive 2; negative 1] (unfold_denied m 2);
     lemma 3 [negative 0; negative 2] (definition (List.nth positions 0));
     LRAT.Add (number 4, [], [number 0; number 1; number 3; number 2])])

(* The denial of [x ∈ a], [ℓ(x) = 1] and the denial of [x ∈ Σ ∖ a]
   refuted by the outside clause
   [m; ¬(ℓ(x) = 1); x ∈ Σ ∖ a] over the memberships, the variables after
   the assertions. *)
let outside positions denied =
  let n = List.length positions in
  let m = List.nth denied 0 and rest = List.nth denied 2 in
  Basic.Refutation ([], [Some (number m); Some (number rest)], no_blast,
    [lemma n [positive n; negative 1; positive (n + 1)] (unfold_denied m 0);
     lemma (n + 1) [negative 0; negative n] (definition (List.nth positions 0));
     lemma (n + 2) [negative 2; negative (n + 1)] (definition (List.nth positions 2));
     LRAT.Add (number (n + 3), [], [number 0; number 1; number 2; number (n + 1); number (n + 2); number n])])

(* The denial of a membership in an expression that accepts every word
   refuted by its clause [m]. *)
let every positions denied =
  let n = List.length positions and m = List.nth denied 0 in
  Basic.Refutation ([], [Some (number m)], no_blast,
    [lemma n [positive n] (unfold_denied m 0);
     lemma (n + 1) [negative 0; negative n] (definition (List.nth positions 0));
     LRAT.Add (number (n + 2), [], [number 0; number (n + 1); number n])])

(* The refutation of the assertions by the clause of
   [NoCommonWord x ms 2000] for the memberships asserted at the indices
   [ms], at their truths, [x] being the word of the first: a true
   membership is asserted as itself, and a denied one as its denial, whose
   definition gives the membership's variable after the assertions. The
   clause denies each at its truth, and the equation of each other word
   with [x], asserted at the index [equation] when one is given. *)
let no_common_word ?equation ms positions arguments =
  let n = List.length positions in
  let denied = List.filter (fun (_, truth) -> not truth) ms in
  let denials = List.length denied in
  let membership (at, truth) =
    let position = List.nth positions at in
    if truth then number position
    else match arguments position with
      | [m] -> m
      | _ -> failwith "a denied membership is asserted as no denial" in
  let x = match ms with
    | first :: _ ->
        (match arguments (Smt_terms.index (membership first)) with
         | w :: _ -> w
         | [] -> failwith "a membership has no word")
    | [] -> failwith "a combination names no membership" in
  let variable at =
    let rec find j = function
      | (a, _) :: rest -> if a = at then n + j else find (j + 1) rest
      | [] -> failwith "a membership is not denied" in
    find 0 denied in
  let literal (at, truth) = if truth then negative at else positive (variable at) in
  let definitions = List.mapi (fun j (at, _) ->
      lemma (n + 1 + j) [negative at; negative (n + j)] (definition (List.nth positions at))) denied in
  Basic.Refutation ([], List.map (fun m -> Some (membership m)) denied, no_blast,
    lemma n (List.map literal ms @ Option.to_list (Option.map negative equation))
      (Basic.String (Strings.NoCommonWord
                       (x, List.map (fun m -> membership m, snd m) ms, number 2000)))
    :: definitions
    @ [LRAT.Add (number (n + 1 + denials), [],
                 List.map (fun (at, _) -> number at) ms @ Option.to_list (Option.map number equation)
                 @ List.init denials (fun j -> number (n + 1 + j)) @ [number n])])

(* [refused] over the arguments of the assertions' nodes ([replay_with]). *)
let refused_with name assertions refutation expected =
  run name (fun () ->
      match replay_with assertions refutation with
      | () -> failwith "the clause replayed"
      | exception Refusal.Refused {reason = message; _} -> check ("refused: " ^ message) (contains message expected))

let refused name assertions refutation expected =
  refused_with name assertions (fun positions arguments ->
      refutation positions (List.map (fun position -> match arguments position with
          | [argument] -> Smt_terms.index argument
          | _ -> position) positions)) expected

(* Falsity from the hypotheses of a clause of the unfolding [k] of the
   membership [m], of the truth given, whose literals are the atoms given
   with their signs: the clauses by derivatives, whose first letters and
   rests the engine introduces as its own nodes, are read at the source
   terms those nodes denote. *)
let unfolded ~truth m k literals =
  let control = control () in
  let arithmetic, computation = environments control in
  let literals = List.map (fun (sign, text) -> {Clause.sign; atom = parse text}) literals in
  let atoms = List.map (fun (literal : Clause.literal) -> literal.atom) literals in
  let context = List.sort_uniq alpha_compare (List.concat_map free_variables atoms) in
  let carrier ty = Result.to_option
      (Linear_arithmetic.ordered_carrier arithmetic ~context ~bound:World.intuitionistic ty) in
  let strings = Reflective_strings.create signature (entry ()) in
  let quotation = Smt_terms.create ~control ~signature ~carrier ~datatypes:syntax.datatypes ~strings () in
  let m = Smt_terms.quote quotation (parse m) in
  let replay = String_replay.create ~control ~computation ~context ~bound:World.intuitionistic strings in
  let theorem = String_replay.unfold replay ~term:(Smt_terms.term quotation) ~node:(Smt_terms.node quotation)
      ~truth (number m) (number k) literals in
  check "the conclusion is falsity" (alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
  check "it rests on the clause's hypotheses alone"
    (List.for_all (fun h -> List.exists (fun literal -> alpha_equal h (Clause.hypothesis literal)) literals)
       (hypotheses theorem));
  check "the grade is I" (World.leq (grade theorem) World.intuitionistic)

let () =
  proved "no word is in the language of no word" [] ("¬" ^ member "x" "Empty");
  proved "a word in the language of the empty word is empty" [member "x" "Epsilon"; "¬((x : string) = [])"] "⊥";
  proved "a word of a class of one code is its letter" [member "x" a; "¬((x : string) = \"a\")"] "⊥";
  proved "a word of a class is one of its letters, by halves"
    [member "x" (letters [97, 98]); "¬((x : string) = \"a\")"; "¬((x : string) = \"b\")"] "⊥";
  proved "a word of a class of two intervals is in one of them, by its first interval and the rest"
    [member "x" (letters [97, 97; 99, 99]); "¬((x : string) = \"a\")"; "¬((x : string) = \"c\")"] "⊥";
  proved "a class of codes beyond the alphabet accepts no word" [] ("¬" ^ member "x" (letters [0x30000, 0x30001]));
  run "the empty word is in the language of a closure" (fun () ->
      replay ["¬" ^ member "x" ("Star (" ^ a ^ ")"); "(x : string) = []"] ending);
  let closure = member "x" ("Star (" ^ a ^ ")") and others = letters [0, 96; 98, 0x2FFFF] in
  run "the first letter of a nonempty word of a closure lies in a class of its derivatives" (fun () ->
      unfolded ~truth:true closure 0
        [false, closure; true, "(x : string) = []"; true, member "take 1 x" a; true, member "take 1 x" others]);
  let tail = member "drop 1 x" ("Star (" ^ a ^ ")") in
  run "a word of a closure whose first letter is in a class has its rest in the derivative" (fun () ->
      unfolded ~truth:true closure 1
        [false, closure; true, "(x : string) = []"; false, member "take 1 x" a; true, tail]);
  run "so does a word outside it, outside the derivative" (fun () ->
      unfolded ~truth:false closure 1
        [true, closure; true, "(x : string) = []"; false, member "take 1 x" a; false, tail]);
  let pair = member "x" ("Concatenate (" ^ a ^ ") (" ^ a ^ ")") in
  run "a word of an expression that rejects the empty word is not empty" (fun () ->
      unfolded ~truth:true pair 3 [false, pair; false, "(x : string) = []"]);
  let outside_of = ["¬" ^ member "x" a; "length (x : string) = 1"; "¬" ^ member "x" others] in
  refused "the outside clause of a denied class is refused, since a source letter may lie beyond the alphabet"
    outside_of outside "a source word may hold a character beyond U+2FFFF";
  refused "so is the clause of a denied membership in an expression that accepts every word"
    ["¬" ^ member "x" "Complement Empty"] every "a source word may hold a character beyond U+2FFFF";
  let b = letters [98, 98] in
  run "one word in the language of no word has no word in common" (fun () ->
      replay_with [member "x" "Empty"] (no_common_word [0, true]));
  run "nor one in a class of codes beyond the alphabet" (fun () ->
      replay_with [member "x" (letters [0x30000, 0x30001])] (no_common_word [0, true]));
  run "two classes of different letters have no word in common" (fun () ->
      replay_with [member "x" a; member "x" b] (no_common_word [0, true; 1, true]));
  run "nor have the classes of two words that are equal" (fun () ->
      replay_with [member "x" a; member "y" b; "(x : string) = y"] (no_common_word ~equation:2 [0, true; 1, true]));
  refused_with "a combination of denied memberships is refused, since a source word may lie beyond the alphabet"
    ["¬" ^ member "x" "Complement Empty"] (no_common_word [0, false]) "a source word may hold a character beyond U+2FFFF";
  proved "a word of two classes of different letters is in neither" [member "x" a; member "x" b] "⊥";
  finish ()
