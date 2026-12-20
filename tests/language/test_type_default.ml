(** Defaults a declaration gives its constant's type variables: taken where
    nothing else determines the variable, and never where something does. *)
open Graded
open Check

let base = Foundation.create (Bootstrap.create ())
let theory name = Theory.import ~name:(Theory_name.of_string name) base []
let execute theory text = fst (Theory.execute theory text)
let term theory text = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory) text
let ty theory text = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) text

(* [join] concatenates as a word's [∥] does: its result type is free, and
   by default the one its arguments' types build. *)
let joining = lazy (match check_theory (theory "Joining") "Joining" {|class chosen α where choice : α
def chosen_value : (chosen β) ⇒ β where chosen_value = choice
instance chosen prop where
  def choice : prop where
    choice = ⊤
by truth
instance chosen nat where
  def choice : nat where
    choice = Zero
by truth
instance chosen β ⇒ chosen (α → β) where
  def choice : α → β where
    choice = λx. chosen_value
by truth
def join : (chosen γ) ⇒ α → β → γ default γ = α → β where join x y = choice|} with
  | Ok checked -> checked.Theory_document.theory
  | Error diagnostic -> failwith (Diagnostic.to_string diagnostic))

let () =
  run "a default is taken where nothing determines the variable" (fun () ->
      let t = Lazy.force joining in
      check "one use" (Kernel.type_equal (Kernel.type_of (term t "join (a : nat) (b : prop)")) (ty t "nat → prop"));
      (* In a chain each use's result is the next one's argument, so the
         inner defaults determine the outer one's. *)
      check "a chain" (Kernel.type_equal (Kernel.type_of (term t "join (join (a : nat) (b : prop)) (c : nat)")) (ty t "(nat → prop) → nat"));
      check "a chain on the right"
        (Kernel.type_equal (Kernel.type_of (term t "join (a : nat) (join (b : prop) (c : nat))")) (ty t "nat → prop → nat")));
  run "a context that determines the variable wins over its default" (fun () ->
      let t = Lazy.force joining in
      check "an ascription" (Kernel.type_equal (Kernel.type_of (term t "(join (a : nat) (b : prop) : prop)")) Kernel.prop_type);
      (* The outer result is fixed by the ascription; the inner one, which
         nothing fixes, still takes its default. *)
      let chained = term t "(join (join (a : nat) (b : prop)) (c : nat) : prop)" in
      check "the outer use of a chain" (Kernel.type_equal (Kernel.type_of chained) Kernel.prop_type);
      let inner = match chained with
        | Kernel.Application (Kernel.Application (_, inner, _), _, _) -> Kernel.type_of inner
        | _ -> Kernel.prop_type in
      check "while the inner use takes its default" (Kernel.type_equal inner (ty t "nat → prop"));
      check "an argument position"
        (Kernel.type_equal (Kernel.type_of (term t "(λx : prop. x) (join (a : nat) (b : prop))")) Kernel.prop_type));
  run "statement clauses jointly determine types before defaults" (fun () ->
      let t = execute (theory "JointDefaults") "def identity : α → α default α = nat where identity x = x" in
      let parse text = Parser.parse_lemma (Theory.syntax t) ~scope:(Theory.scope t) text in
      let lemma = parse "assumes identity x = x shows (x : prop) = x" in
      let x = List.find (fun v -> fst (Syntax.destruct_variable v) = "x") lemma.fixed in
      check "the conclusion determines the assumption's type" (Kernel.type_equal (Kernel.type_of x) Kernel.prop_type);
      let defaulted = parse "assumes identity x = x shows x = x" in
      let x = List.find (fun v -> fst (Syntax.destruct_variable v) = "x") defaulted.fixed in
      check "an undetermined shared variable takes its default" (Kernel.type_equal (Kernel.type_of x) Syntax.nat_type);
      let later = parse "assumes identity x = x and (x : prop) = x shows x = x" in
      let x = List.find (fun v -> fst (Syntax.destruct_variable v) = "x") later.fixed in
      check "a later assumption determines the type" (Kernel.type_equal (Kernel.type_of x) Kernel.prop_type);
      let obtained = parse "assumes identity x = x obtains y where y = (x : prop)" in
      let x = List.find (fun v -> fst (Syntax.destruct_variable v) = "x") obtained.fixed in
      check "an obtains condition determines the type" (Kernel.type_equal (Kernel.type_of x) Kernel.prop_type));
  run "a guard default is applied before its scrutinee is materialised" (fun () ->
      (* A guard reads the two-valued enumeration as truth values; the
         synthetic prelude's numerals number it. *)
      let guarded = Theory.import ~name:(Theory_name.of_string "GuardDefaults") (Numeral_prelude.over base) [] in
      let t = List.fold_left execute guarded [
          "data flag = True | False";
          "def test : α → flag default α = nat where test x = True";
        ] in
      let parsed = term t "case x of y when test y ⇒ y | _ ⇒ x" in
      let x = List.find (fun v -> fst (Syntax.destruct_variable v) = "x") (Kernel.free_variables parsed) in
      check "the guard's default reaches the scrutinee" (Kernel.type_equal (Kernel.type_of x) Syntax.nat_type));
  run "a default that leaves the variable undetermined is an error" (fun () ->
      (* With a class on the result, a default written in an argument's type
         that nothing determines leaves the dictionary without a type. *)
      let t = execute (theory "Picking") "class chosen α where choice : α" in
      let t = execute t "def pick : (chosen γ) ⇒ α → γ default γ = α where pick x = choice" in
      match Parser.parse_term_range (Theory.syntax t) ~scope:(Theory.scope t)
              (Source.whole (Source.make ~uri:"file:///Picking.grd" ~version:1 "pick x")) with
      | Ok _ -> check "the term is rejected" false
      | Error diagnostic ->
          check_eq "the message" ~show:Fun.id "the type at which chosen is needed is undetermined; annotate it"
            diagnostic.message;
          check "a note names the default"
            (List.exists (function
                 | Diagnostic.Explanation note -> note = "pick's default γ = α was taken, and leaves this type undetermined"
                 | _ -> false) diagnostic.details));
  run "a discarded notation reading contributes no default note" (fun () ->
      let t = List.fold_left execute (theory "DefaultReadings") [
          "class chosen α where choice : α";
          "def pick : (chosen γ) ⇒ α → γ default γ = α where pick x = choice";
          "def other : (chosen γ) ⇒ α → γ where other x = choice";
          "notation first : prefix \"♢\" at 50 = pick";
          "notation second : prefix \"♢\" at 50 preferred = other";
        ] in
      let input = Source.make ~uri:"file:///DefaultReadings.grd" ~version:1 "♢ x" in
      match Parser.parse_term_range (Theory.syntax t) ~scope:(Theory.scope t) (Source.whole input) with
      | Ok _ -> check "the unresolved dictionary is rejected" false
      | Error diagnostic ->
          check_eq "the chosen reading reports its unresolved dictionary" ~show:Fun.id
            "the type at which chosen is needed is undetermined; annotate it" diagnostic.message;
          check "the other reading's default is absent"
            (not (List.exists (function Diagnostic.Explanation note -> String.starts_with ~prefix:"pick's default" note
                                | _ -> false) diagnostic.details)));
  run "an inapplicable circular default is not reported as taken" (fun () ->
      let t = execute (theory "CircularUse") "class chosen α where choice : α" in
      let t = execute t "def pick : (chosen γ) ⇒ α → γ default γ = α → α where pick x = choice" in
      let input = Source.make ~uri:"file:///CircularUse.grd" ~version:1 "pick x = x" in
      match Parser.parse_term_range (Theory.syntax t) ~scope:(Theory.scope t) (Source.whole input) with
      | Ok _ -> check "the unresolved dictionary is rejected" false
      | Error diagnostic ->
          check_eq "the unresolved dictionary is reported" ~show:Fun.id
            "the type at which chosen is needed is undetermined; annotate it" diagnostic.message;
          check "the failed default has no explanation"
            (not (List.exists (function Diagnostic.Explanation note -> String.starts_with ~prefix:"pick's default" note
                                | _ -> false) diagnostic.details)));
  run "a default is checked against the constant's type" (fun () ->
      let t = execute (theory "Checked") "class chosen α where choice : α" in
      List.iter (fun (source, message) -> refused_reporting source message (fun () -> execute t source))
        [ "def first : (chosen β) ⇒ α → β default δ = α where first x = choice", "δ is not a type variable of the constant's type";
          "def second : (chosen β) ⇒ α → β default β = β where second x = choice", "the default of β mentions β itself";
          "def third : (chosen β) ⇒ α → β default β = δ where third x = choice", "the default of β mentions δ, which is not a type variable of the constant's type";
          "def fourth : (chosen β) ⇒ α → β default β = α, β = α where fourth x = choice", "β is given a default twice";
          "def fifth : (chosen β) ⇒ α → β default α = β, β = α where fifth x = choice", "depend on one another" ]);
  run "large default lists are checked in declaration order" (fun () ->
      let names = Array.init 10000 (fun index -> "v" ^ string_of_int index) in
      let ty = Array.fold_right (fun name result ->
          Syntax.make_function_type (Kernel.make_type_variable name, result)) names Kernel.prop_type in
      let defaults = Array.to_list (Array.map (fun variable -> Type_default.{variable; value = Kernel.prop_type}) names) in
      Type_default.check ty defaults;
      check "large validation observes the work budget"
        (try Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> Type_default.check ty defaults); false
         with Work_budget.Exhausted -> true);
      let a = Type_default.{variable = names.(0); value = Kernel.prop_type} in
      let b = Type_default.{variable = names.(1); value = Kernel.prop_type} in
      refused_with "the first repeated declaration is reported" "v0 is given a default twice"
        (fun () -> Type_default.check ty [a; b; b; a]));

  run "default registries reject foreign types and incompatible joins" (fun () ->
      let t = execute (theory "Registry") "def identity : α → α where identity x = x" in
      let signature = Theory.signature t and name = "Registry.identity" in
      let foreign = Check.empty_type signature ("Foreign", 0) in
      let foreign_type = Kernel.make_type foreign ("Foreign", []) in
      let default value = [Type_default.{variable = "α"; value}] in
      refused_with "a default's type belongs to its signature" "type default belongs to another signature"
        (fun () -> Type_default.add signature name (default foreign_type) Type_default.empty);
      let table value = Type_default.add signature name (default value) Type_default.empty in
      let natural = table Syntax.nat_type and proposition = table Kernel.prop_type in
      let joined = Type_default.merge [natural; natural] in
      check "identical defaults join" (List.length (Type_default.find joined name) = 1);
      List.iter (fun tables ->
          conflicts_with "conflicting defaults cannot depend on import order"
            "conflicting imported type defaults for Registry.identity"
            (fun () -> Type_default.merge tables)) [[natural; proposition]; [proposition; natural]];
      let branch branch_name value =
        Theory.import ~name:(Theory_name.of_string branch_name) base [t]
        |> fun theory -> Theory.register_type_defaults theory (Ident.of_string name) (default value) in
      let left = branch "Left" Syntax.nat_type and right = branch "Right" Kernel.prop_type in
      List.iter (fun imports ->
          refused_reporting "a theory join rejects conflicting defaults" "conflicting imported type defaults"
            (fun () -> Theory.import ~name:(Theory_name.of_string "Join") base imports)) [[left; right]; [right; left]]);
  run "shared default dependencies are checked without revisiting every path" (fun () ->
      let names = Array.init 28 (fun i -> Printf.sprintf "v%d" i) in
      let variable i = Kernel.make_type_variable names.(i) in
      let signature = Array.fold_right (fun name result ->
          Syntax.make_function_type (Kernel.make_type_variable name, result)) names Kernel.prop_type in
      let defaults = List.init 26 (fun i -> Type_default.{variable = names.(i);
          value = Syntax.make_function_type (variable (i + 1), variable (i + 2))}) in
      check "a branching acyclic dependency graph stays within bounded work"
        (try Work_budget.with_limit ~steps:100_000 ~poll:ignore (fun () -> Type_default.check signature defaults); true
         with Work_budget.Exhausted -> false);
      let cycle = defaults @ [Type_default.{variable = names.(26); value = variable 27};
                              {variable = names.(27); value = variable 26}] in
      let path = String.concat ", " (Array.to_list names) in
      refused_with "a cycle beyond shared dependencies is still rejected"
        ("the defaults of " ^ path ^ " depend on one another")
        (fun () -> Type_default.check signature cycle));
  finish ()
