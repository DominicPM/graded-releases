open Graded
(** Rich matches exercise parsing, checked computation and publication. *)

open Check

module Fixture = Fixture.Make (struct
  let theories =
    [
      "Data.List.Basic";
      "Data.Boolean.Basic";
      "Data.Boolean.Equality";
      "Foundations.DecidableEquality";
      "Arithmetic.Natural.Basic";
      "Arithmetic.Natural.WellFounded";
      "Arithmetic.Natural.Comparison";
    ]
end)

let initial = Theory.import ~name:(Theory_name.of_string "Patterns") Fixture.theory []

let preamble =
  {|open Data.List.Basic
open Data.Boolean.Basic
open Arithmetic.Natural.Basic
open Arithmetic.Natural.WellFounded
open Arithmetic.Natural.Comparison
|}

let good ?(bounded = false) name source =
  run name (fun () ->
      let check_source () = check_theory initial "Patterns" (preamble ^ source) in
      let checked = if bounded then Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) check_source
        else check_source () in
      match checked with
      | Error d -> check (Diagnostic.to_string d) false
      | Ok checked ->
          List.iter
            (fun name ->
              let fact = Theory.fact checked.theory (Ident.of_string name) in
              List.iter
                (fun th ->
                  check (name ^ " is closed") (Kernel.hypotheses th = [] && Kernel.free_variables (Kernel.conclusion th) = []);
                  if bounded then check (name ^ " is constructive") (closed_constructive th))
                fact.theorems)
            [ "sample.simps"; "sample.cases"; "sample.induct" ])

let bad name fragment source =
  run name (fun () ->
      match check_theory initial "Patterns" (preamble ^ source) with
      | Ok _ -> check (name ^ " was accepted") false
      | Error d ->
          let contains text part =
            let n = String.length part in
            let rec loop i = i + n <= String.length text && (String.sub text i n = part || loop (i + 1)) in
            loop 0
          in
          check (Diagnostic.to_string d) (contains d.message fragment && d.code <> Diagnostic.Internal_exception))

let () =
  good ~bounded:true "polymorphic structure patterns preserve independent result types"
    {|
structure box α = payload : α
fun sample : (α → β) → box α → box β where
  sample f (mk_box x) = mk_box (f x)
lemma compute: shows sample f (mk_box x) = mk_box (f x) by simp
|};
  good ~bounded:true "structure case expressions preserve independent result types"
    {|
structure box γ = payload : γ
fun sample : (γ → δ) → box γ → δ where
  sample f (mk_box input) = (case mk_box input of mk_box x ⇒ f x)
lemma compute: shows sample f (mk_box x) = f x by simp
|};
  bad "ordinary functions are not structure constructors" "a pattern is a variable or a constructor"
    {|
structure box = payload : ℕ
def fake : ℕ → box where fake n = mk_box n
fun sample : box → ℕ where sample (fake n) = n
|};
  bad "structure patterns remain linear" "more than once"
    {|
structure pair_box = first : ℕ, second : ℕ
fun sample : pair_box → ℕ where sample (mk_pair_box x x) = x
|};
  (* Lists and streams share [#]: each pattern is elaborated reading by
     reading, binders renamed away from the ambient [x] in each. *)
  good "patterns through a constructor notation two datatypes share"
    {|
data stream α = Ends | More α (stream α)
notation more : infixr "#" at 7 = More
fun sample : ℕ → stream ℕ → ℕ where
  sample x Ends = x |
  sample x (y # ys) = (case ys of Ends ⇒ x | x # rest ⇒ x)
lemma compute: shows sample w (More y (More z Ends)) = z by simp
|};
  good "nested guards"
    {|
fun sample : list bool → bool where
  sample ((b when b) # xs) = False |
  sample _ = True
lemma compute: shows sample [True] = False by simp
|};
  (* [pattern] begins a command only in its declaration form, so it also
     names a variable, even at the start of a list in a proof's let. *)
  good "a variable named pattern"
    {|
pattern Nonempty x xs : list α = x # xs
fun sample : list α → list α where
  sample (Nonempty x xs) = xs |
  sample [] = []
lemma named:
  fixes x : bool
  shows sample [pattern; x] = [x]
proof -
  let ?xs = [pattern; x]
  show sample ?xs = [x]
    by simp
qed
|};
  good "case variable pattern and ambient capture"
    {|
fun sample : list α → list α where
  sample [] = [] |
  sample (x # xs) = (case xs of rest ⇒ x # rest)
lemma compute: shows sample [x] = [x] by simp
|};
  good "outer guard commits its alternative"
    {|
fun sample : bool × bool → bool where
  sample ((x, _) | (_, x)) when x = True |
  sample _ = False
lemma commits: shows sample (False, True) = False by simp
lemma accepts: shows sample (True, False) = True by simp
|};
  good "inner guard retries its alternative"
    {|
fun sample : bool × bool → bool where
  sample (((x when x), _) | (_, (x when x))) = True |
  sample _ = False
lemma retries: shows sample (False, True) = True by simp
|};
  good "nested guards precede later constructor refinement"
    {|
fun sample : bool → list bool → bool where
  sample b ((x when x) # []) when b = False |
  sample _ _ = True
lemma computes: shows sample True [True] = False by simp
|};
  good "guarded recursion"
    {|
fun sample : list bool → list bool where
  sample [] = [] |
  sample (b # bs) when b = sample bs |
  sample (b # bs) = b # sample bs
lemma computes: shows sample [True; False] = [False] by simp
lemma induction: shows sample xs = sample xs by (induct xs rule: sample.induct) auto
|};
  good "alias argument patterns and captured predicate"
    {|
pattern Accepted b : bool = b when b
fun sample : list bool → bool where
  sample ((Accepted (True | False)) # _) = True |
  sample _ = False
lemma computes: shows sample [True] = True by simp
lemma rejects: shows sample [False] = False by simp
|};
  good "well-founded guarded matching"
    {|
fun sample : list bool → list bool where
  sample [] = [] |
  sample (b # bs) when b = sample bs |
  sample (b # bs) = b # sample bs
termination relation (measure length)
by (auto intro: measure_well_founded le_suc)
lemma computes: shows sample [True; False] = [False] by simp
lemma induction: shows sample xs = sample xs by (induct xs rule: sample.induct) auto
|};
  good "pattern arguments at alias as-binding positions"
    {|
pattern Present whole : list α = (_ # _) as whole
fun sample : list α → bool where
  sample (Present [_]) = True |
  sample _ = False
lemma singleton: shows sample [x] = True by simp
lemma longer: shows sample [x; y] = False by simp
|};
  good "aliases are polymorphic and namespace-qualified"
    {|
namespace Aliases where
  pattern Nonempty x xs : list α = x # xs
end
fun sample : list α → list α where
  sample (Aliases.Nonempty x xs) = x # xs |
  sample [] = []
lemma polymorphic: shows sample [True] = [True] ∧ sample [[]] = [[]] by simp
|};
  good "well-founded guards with conditional recursive calls"
    {|
fun sample : list bool → bool where
  sample [] = False |
  sample (b # bs) when (if b then sample bs else False) = b |
  sample _ = True
termination relation (measure length)
by (auto intro: measure_well_founded le_suc)
lemma computes: shows sample [False] = True by simp
|};
  run "guarded computation facts have the exact conditional statements" (fun () ->
      match
        check_theory initial "Patterns"
          (preamble ^ {|
fun sample : bool → bool where
  sample b when b = False |
  sample _ = True
|})
      with
      | Error d -> check (Diagnostic.to_string d) false
      | Ok checked ->
          let theory = checked.theory in
          let parse = Parser.parse_prop (Theory.syntax theory) ~scope:(Theory.scope theory) in
          let expected = parse "(∀b. b = True ⇒ sample b = False) ∧ (∀b. b = False ⇒ sample b = True)" in
          let th = List.hd (Theory.fact theory (Ident.of_string "sample.simps")).theorems in
          check "conditional equations" (Kernel.alpha_equal expected (Kernel.conclusion th));
          check "constructive guard equations" (World.equal (Kernel.grade th) World.intuitionistic);
          let cases = List.hd (Theory.fact theory (Ident.of_string "sample.cases")).theorems in
          check "case conditions"
            (Kernel.alpha_equal
               (parse "∀b thesis. (b = True ⇒ thesis) ⇒ (b = False ⇒ thesis) ⇒ thesis")
               (Kernel.conclusion cases)));
  bad "alternative binder mismatch" "same names"
    {|
fun sample : list α → list α where sample ([] | x # xs) = [] | sample _ = []
|};
  bad "duplicate as binding" "more than once"
    {|
fun sample : list α → list α where sample ((x # xs) as xs) = xs | sample [] = []
|};
  bad "proposition-valued guard" "Boolean test"
    {|
fun sample : bool → bool where sample b when ⊤ = b | sample _ = False
|};
  bad "nested guard cannot capture its sibling" "unbound pattern variable"
    {|
fun sample : bool → list bool → bool where
  sample b ((x when b) # xs) = x | sample _ _ = False
|};
  bad "guarded match needs coverage" "do not cover"
    {|
fun sample : bool → bool where sample b when b = False
|};
  bad "unreachable clause" "unreachable"
    {|
fun sample : bool → bool where sample b when True = b | sample _ = False
|};
  bad "alias has no free captures" "uncaptured variable" {|
pattern Bad x : bool = x when unknown x
|};
  bad "alias parameter must be bound" "each declared parameter" {|
pattern Bad x : list α = []
|};
  bad "alias cycles cannot be declared" "unknown pattern alias" {|
pattern Loop x : list α = Loop x
|};
  bad "rich patterns stay out of terms" "match positions"
    {|
def bad : list α → list α where bad xs = (([] | [_]))
|};
  bad "recursive guard cannot call the original argument" "immediate subterm"
    {|
fun sample : list bool → bool where
  sample [] = False | sample ((b # bs) as whole) when sample whole = b | sample _ = False
|};
  good "guard compiler does not introduce source-name collisions"
    {|
fun sample : bool → bool → bool where
  sample x _guard when _guard = x |
  sample _ _ = False
lemma computes: shows sample True False = False by simp
|};
  bad "underscore-prefixed names are real alternative bindings" "same names"
    {|
fun sample : list α → α → α where
  sample ((x # _xs) | (x # _)) fallback = x | sample [] fallback = fallback
|};
  good "hiding a pattern is lexical"
    {|
pattern Nonempty x xs : list α = x # xs
namespace Local where
  hide pattern Nonempty
end
fun sample : list α → list α where
  sample (Nonempty x xs) = x # xs | sample [] = []
lemma computes: shows sample [x] = [x] by simp
|};
  bad "a hidden pattern cannot be applied" "unknown pattern alias"
    {|
pattern Nonempty x xs : list α = x # xs
hide pattern Nonempty
fun sample : list α → list α where sample (Nonempty x xs) = x # xs | sample [] = []
|};
  good "a hidden pattern leaves its name to a constructor"
    {|
pattern Single x : list α = [x]
hide pattern Single
data shape = Single | Other
fun sample : shape → prop where
  sample Single = ⊤ |
  sample _ = ⊥
lemma single: shows sample Single by simp
|};
  good "recursive guards can reconstruct a matched immediate subterm"
    {|
fun sample : list bool → bool where
  sample [] = False |
  sample (b # []) = b |
  sample (b # ((c # cs) as rest)) when sample (c # cs) = b |
  sample _ = True
lemma computes: shows sample [False; True] = False by simp
|};
  run "ambient names share inference across case arms" (fun () ->
      let syntax = Theory.syntax initial in
      let scope =
        List.fold_left
          (fun scope name -> Namespace.open_namespace (Ident.of_string name) scope)
          (Theory.scope initial)
          [ "Data.Boolean.Basic"; "Data.List.Basic" ]
      in
      let term = Parser.parse_term syntax ~scope "case b of True ⇒ f x | False ⇒ f y" in
      let fs = Kernel.free_variables term |> List.filter (fun v -> fst (Syntax.destruct_variable v) = "f") in
      check "one ambient function variable" (List.length fs = 1));
  good "nested guards preserve lexical variables shadowed by siblings"
    {|
fun sample : bool → bool × bool → bool where
  sample outer (a, b) = (case (a, b) of ((x when outer), outer) ⇒ x | _ ⇒ False)
lemma preserves_outer: shows sample True (True, False) = True by simp
lemma rejects_outer: shows sample False (True, True) = False by simp
|};
  run "failed rich matching is transactional and does not reserve names" (fun () ->
      let scope = Namespace.open_namespace (Ident.of_string "Data.Boolean.Basic") (Theory.scope initial) in
      let syntax = Theory.syntax initial in
      let partial =
        Parser.parse_function syntax ~scope "fun transaction : bool → bool where transaction b when b = True"
      in
      let environment = Environment.create (Theory.environment initial) in
      let before = Environment.snapshot environment in
      (match Definition.define_match_function environment partial with
      | _ -> check "partial definition was accepted" false
      | exception Refusal.Refused _ ->
          check "failed match left the environment intact" (Environment.snapshot environment == before));
      let total =
        Parser.parse_function syntax ~scope
          "fun transaction : bool → bool where transaction b when b = True | transaction _ = False"
      in
      ignore (Definition.define_match_function environment total));
  run "direct match APIs reject inconsistent arities before inspecting columns" (fun () ->
      let scope = Namespace.open_namespace (Ident.of_string "Data.Boolean.Basic") (Theory.scope initial) in
      let rich =
        Parser.parse_function (Theory.syntax initial) ~scope
          "fun malformed : bool → bool where malformed True = True | malformed False = False"
      in
      let environment = Environment.create (Theory.environment initial) in
      let before = Environment.snapshot environment in
      let rejected define =
        match define () with
        | _ -> check "inconsistent arities were accepted" false
        | exception Refusal.Refused _ ->
            check "invalid arity left the environment intact" (Environment.snapshot environment == before)
      in
      let first = List.hd rich.clauses and second = List.nth rich.clauses 1 in
      let rich = { rich with clauses = [ first; { second with arguments = [] } ] } in
      rejected (fun () -> Definition.define_match_function environment rich);
      rejected (fun () -> Definition.define_function environment (Match_spec.metadata rich)));
  run "deep alternatives stop at a resource boundary before publication" (fun () ->
      let scope = Namespace.open_namespace (Ident.of_string "Data.Boolean.Basic") (Theory.scope initial) in
      let spec =
        Parser.parse_function (Theory.syntax initial) ~scope "fun bounded : bool → bool where bounded b = b"
      in
      let first = List.hd spec.clauses in
      let atom = List.hd first.arguments in
      let rec nested n = if n = 0 then atom else Match_spec.Or (atom, nested (n - 1)) in
      let spec = { spec with clauses = [ { first with arguments = [ nested 600 ] } ] } in
      let environment = Environment.create (Theory.environment initial) in
      let before = Environment.snapshot environment in
      match Definition.define_match_function environment spec with
      | _ -> check "deep alternatives were accepted" false
      | exception Search_control.Resource_limit _ ->
          check "resource failure is transactional" (Environment.snapshot environment == before));
  good "guard-only constrained functions close their dictionaries"
    {|
open Foundations.DecidableEquality
fun sample : eq α ⇒ α → α → bool where
  sample x y when x == y = True |
  sample _ _ = False
lemma computes: shows sample True True = True by simp
|};
  bad "pattern names cannot be redeclared" "already declared"
    {|
pattern Present x : list α = [x]
pattern Present x : list α = [x]
|};
  finish ()
