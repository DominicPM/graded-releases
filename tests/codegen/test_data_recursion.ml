(** The library's own structural functions over trees, lists, optional values
    and sums export natively: recursion on a datatype argument in any
    position, function parameters passed through unchanged, accumulators,
    including one a Boolean case tests, a Boolean test on a recursive call's
    branch, and a call on a field an as-pattern names. *)
open Graded
open Graded_codegen
open Check
let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "DataClient" ({|theory DataClient where
import Data.List.Basic
import Data.List.Interleave
import Data.Maybe.Basic
import Data.Sum.Basic
import Data.Tree.Basic
|} ^ Presentations.imports ^ {|import Language.Extraction.Recursion
|})
(* Four of the roots share the name map; each theory's definitions are
   placed by default in a module named after it. *)
let roots = ["Data.Tree.Basic.map"; "Data.List.Basic.map"; "Data.List.Basic.filter"; "Data.List.Basic.foldr";
             "Data.List.Basic.foldl"; "Data.List.Basic.last"; "Data.List.Basic.butlast";
             "Data.List.Interleave.alternate"; "Data.Maybe.Basic.map"; "Data.Sum.Basic.map"]
let build ?(client = (theory, contexts)) ?(presentations = [Presentations.boolean; Presentations.option]) roots backend =
  let theory, contexts = client in
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let mappings = if presentations = [] then Mapping.empty else Presentations.mappings ~backend theory presentations in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let target = chosen (Profile.parse (Source.make ~uri:"memory:///data.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["DataClient"]
roots = ["Data.Tree.Basic.map"]
[targets.test]
profile = %S
|} profile))) |> fun configuration -> List.hd configuration.targets in
  Generation.build ~registry:Backend.defaults ~target theory plan
let generate backend =
  let generated = build roots backend in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate
let source (candidate : Native.candidate) =
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents
let contains text part =
  let rec find index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || find (index + 1)) in find 0
let () =
  (* A recursive call under two case splits, the inner one on the value an
     optional result carries: the certificate's induction step meets a
     conjunction from the split of the option and two split facts about the
     same scrutinee. *)
  run "recursion under nested splits of an optional value" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "NestedClient" ({|theory NestedClient where
open import Arithmetic.Natural.Basic
open import Data.Boolean.Basic
open import Data.List.Basic
open import Data.Maybe.Basic
import Language.Extraction.Recursion
|} ^ Presentations.imports ^ {|
def look : ℕ → maybe ℕ where
  look x = (case x of Zero ⇒ Nothing | Suc k ⇒ Just k)

fun zero_test : ℕ → bool where
  zero_test Zero = True |
  zero_test (Suc k) = False

fun probe : list ℕ → ℕ where
  probe [] = Zero |
  probe (x # xs) = (case look x of Nothing ⇒ Zero | Just k ⇒ (if zero_test k then Suc Zero else probe xs))

data verdict α = Holds | Fails | Forces α | Open

data sign α = Plus (index : α) | Minus (index : α)

fun sign_value : (α → maybe bool) → sign α → maybe bool where
  sign_value a (Plus x) = a x |
  sign_value a (Minus x) = (case a x of Nothing ⇒ Nothing | Just b ⇒ Just (negate b))

fun scrutinised : (α → maybe bool) → list (sign α) → verdict (sign α) where
  scrutinised a [] = Fails |
  scrutinised a (l # ls) =
    (case sign_value a l of
       Nothing ⇒
         (case scrutinised a ls of
            Holds ⇒ Holds
          | Fails ⇒ Forces l
          | Forces k ⇒ Open
          | Open ⇒ Open)
     | Just b ⇒ (if b then Holds else scrutinised a ls))

fun keep : sign ℕ → maybe (list (sign ℕ)) → maybe (list (sign ℕ)) where
  keep l Nothing = Nothing |
  keep l (Just []) = Just [l] |
  keep l (Just (k # rest)) = Just (k # l # rest)

fun first_watch : (ℕ → maybe bool) → sign ℕ → list (sign ℕ) → maybe (list (sign ℕ)) where
  first_watch a f [] = Nothing |
  first_watch a f (l # ls) =
    (case sign_value a l of
       Nothing ⇒ Just (l # f # ls)
     | Just b ⇒ (if b then Just (l # f # ls) else keep l (first_watch a f ls)))

fun follow : (ℕ → maybe bool) → (ℕ → maybe ℕ) → ℕ → maybe ℕ → maybe ℕ where
  follow look next Zero c = Nothing |
  follow look next (Suc f) Nothing = Nothing |
  follow look next (Suc f) (Just x) =
    (case look x of
       Nothing ⇒ Just x
     | Just b ⇒ follow look next f (next x))

fun pick_from : (ℕ → maybe bool) → (ℕ → maybe ℕ) → ℕ → maybe ℕ → maybe ℕ where
  pick_from look next fuel Nothing = Nothing |
  pick_from look next Zero (Just x) = Nothing |
  pick_from look next (Suc fuel) (Just x) =
    (case look x of
       Nothing ⇒ Just x
     | Just b ⇒ pick_from look next fuel (next x))
|}) in
      let certified root =
        let result = build ~client ~presentations:[Presentations.boolean; Presentations.option] [root] "rust" in
        (Generation.successful result, String.concat "; " (List.map Problem.text result.problems)) in
      let certified_probe, problems = certified "NestedClient.probe" in
      check ("the recursion is certified: " ^ problems) certified_probe;
      (* A recursive call as the scrutinee of a nested case, and as the
         argument of a helper defined by cases, each under a Boolean field
         of an optional value: the field is split although it is fresh. *)
      List.iter (fun root ->
          let certified_root, problems = certified root in
          check (root ^ " is certified: " ^ problems) certified_root)
        ["NestedClient.scrutinised"; "NestedClient.first_watch";
         (* A recursive call under a case on a computed optional Boolean,
            within a case on an optional number, as in the decision
            queue's search of the SAT solver: the two instances of the
            option's split rule are each applied at their own type. *)
         "NestedClient.follow";
         (* The same search with its clauses in the SAT solver's order,
            whose first clause leaves the fuel a variable that the
            function's equations take apart. *)
         "NestedClient.pick_from"]);
  (* A recursive call under a case on a triple, whose pattern takes apart
     a pair within a pair: the inner pair is a field of the outer, fresh
     to the certificate's proof, as in the theory search of the SAT
     solver. *)
  run "recursion under a split of a nested tuple" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "TupleClient" ({|theory TupleClient where
open import Arithmetic.Natural.Basic
open import Data.Maybe.Basic
import Language.Extraction.Recursion
|} ^ Presentations.imports ^ {|
def split_two : ℕ → ℕ × ℕ where
  split_two n = (n, Suc n)

def split_three : ℕ → ℕ × ℕ × ℕ where
  split_three n = (n, Suc n, n)

fun two : ℕ → ℕ → ℕ where
  two Zero n = n |
  two (Suc fuel) n = (case split_two n of (a, b) ⇒ two fuel b)

fun three : ℕ → ℕ → ℕ where
  three Zero n = n |
  three (Suc fuel) n = (case split_three n of (a, b, c) ⇒ three fuel b)

fun three_all : ℕ → ℕ → ℕ → ℕ → ℕ where
  three_all Zero n m k = n |
  three_all (Suc fuel) n m k = (case split_three n of (a, b, c) ⇒ three_all fuel a b c)

fun checked_three : (ℕ → maybe ℕ) → ℕ → ℕ → ℕ where
  checked_three check Zero n = n |
  checked_three check (Suc fuel) n =
    (case check n of
       Nothing ⇒ n
     | Just x ⇒ (case split_three x of (a, b, c) ⇒ checked_three check fuel b))
|}) in
      List.iter (fun root ->
          let result = build ~client [root] "rust" in
          check (root ^ " is certified: " ^ String.concat "; " (List.map Problem.text result.problems))
            (Generation.successful result))
        ["TupleClient.two"; "TupleClient.three"; "TupleClient.three_all"; "TupleClient.checked_three"]);
  (* A record holding a list, taken apart by a clause that also takes the
     list apart, as the propagation of a congruence closure takes apart
     its pending queue: the certificate splits the list the record's split
     found, though not the list's tail. *)
  run "recursion over a record holding a list" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "BoxClient" ({|theory BoxClient where
open import Arithmetic.Natural.Basic
open import Data.List.Basic
import Language.Extraction.Recursion
|} ^ Presentations.imports ^ {|
data box = Box ℕ (list (ℕ × ℕ × ℕ))

def step_box : box → ℕ → box where
  step_box b a = b

fun flat : ℕ → box → ℕ where
  flat Zero b = Zero |
  flat (Suc fuel) (Box c []) = c |
  flat (Suc fuel) (Box c (t # rest)) = flat fuel (step_box (Box c rest) c)

fun triple : ℕ → box → ℕ where
  triple Zero b = Zero |
  triple (Suc fuel) (Box c []) = c |
  triple (Suc fuel) (Box c ((a, x, w) # rest)) = triple fuel (step_box (Box c rest) a)

fun direct : ℕ → box → ℕ where
  direct Zero b = Zero |
  direct (Suc fuel) (Box c []) = c |
  direct (Suc fuel) (Box c ((a, x, w) # rest)) = direct fuel (Box a rest)
|}) in
      List.iter (fun root ->
          let result = build ~client [root] "rust" in
          check (root ^ " is certified: " ^ String.concat "; " (List.map Problem.text result.problems))
            (Generation.successful result))
        ["BoxClient.flat"; "BoxClient.triple"; "BoxClient.direct"]);
  (* One generic declaration at two instances, one of them at types that
     no single theory declares together: a refutation whose lemmas are
     congruence proofs. Both instances are the one declaration, with its
     one documentation. *)
  run "a generic datatype at an instance no theory declares together" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "LemmaClient" ({|theory LemmaClient where
open import Arithmetic.Natural.Basic
open import Data.List.Basic
open import Logic.Congruence.Proof
open import Logic.Propositional.SAT.Certify
|} ^ Presentations.imports ^ {|
def undecided : answer ℕ ℕ where
  undecided = Unknown

def refuted : answer ℕ (list step) where
  refuted = Unsat []
|}) in
      let result = build ~client ["LemmaClient.undecided"; "LemmaClient.refuted"] "rust" in
      check ("both instances share one declaration: " ^ String.concat "; " (List.map Problem.text result.problems))
        (Generation.successful result));
  (* The last equation holds only apart from the recursive constructors, so
     the certificate's steps refute equations of constructions of an
     instance of a datatype whose distinctness is derived from an index:
     its procedure decides them, and no rule is listed. *)
  run "structural recursion decides constructor inequalities without listing a datatype's distinctness" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "DialClient" ({|theory DialClient where
open import Arithmetic.Natural.Basic
import Language.Extraction.Recursion
|} ^ Presentations.imports ^ {|
data dial α = Off | Low α | Mid α | High α | Peak α | Hold (dial α) | Turn α (dial α) | Spin

fun depth : dial ℕ → ℕ where
  depth (Hold inner) = Suc (depth inner) |
  depth (Turn value inner) = depth inner |
  depth other = Zero
|}) in
      let dial = Datatype_registry.datatype (Environment.datatypes (Environment.create (Theory.environment (fst client))))
          (Ident.of_string "DialClient.dial") in
      let undistinguished () = match dial.shape with
        | Indexed {distinct; _} -> Option.is_none (Deferred.peek distinct)
        | Enumeration _ | General _ -> false in
      check "checking the theory derived no distinctness rule of the indexed datatype" (undistinguished ());
      let result = build ~client ["DialClient.depth"] "ocaml" in
      check ("the recursion is certified: " ^ String.concat "; " (List.map Problem.text result.problems))
        (Generation.successful result);
      check "certifying the recursion derived no distinctness rule" (undistinguished ()));
  (* A merge, whose self calls shrink the first list in one branch and the
     second in the other, as the sum of two sparse forms does: neither
     argument alone decreases, and the certificate rests on the function's
     own induction rule. *)
  run "a merge shrinking one argument or the other" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "MergeClient" ({|theory MergeClient where
import Arithmetic.Natural.Decision
open import Data.Boolean.Basic
open import Data.List.Basic
import Language.Extraction.Recursion
open import Order.Linear
|} ^ Presentations.imports ^ {|
fun merge : list ℕ → list ℕ → list ℕ where
  merge [] q = q |
  merge p [] = p |
  merge (i # p) (j # q) = (if i ≤? j then i # merge p (j # q) else j # merge (i # p) q)
|}) in
      let result = build ~client ["MergeClient.merge"] "rust" in
      check ("the merge is certified: " ^ String.concat "; " (List.map Problem.text result.problems))
        (Generation.successful result));
  (* The sum of two sparse forms, merging terms by a three-way comparison
     of their variables: a self call shrinks the first list, the second, or
     both, and the unshrunk list is the input as matched. Its induction
     rule fixes the class dictionaries before its predicate, which the
     generic function and its instance at ℕ supply differently. *)
  run "a merge of sorted terms shrinking either list or both" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "SparseClient" ({|theory SparseClient where
open import Algebra.Semiring
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
import Arithmetic.Natural.Decision
open import Data.List.Basic
import Language.Extraction.Recursion
open import Order.Comparison
open import Order.Linear
|} ^ Presentations.imports ^ {|
fun plus_terms : (decidable_order κ, plus α) ⇒ list (κ × α) → list (κ × α) → list (κ × α) where
  plus_terms [] q = q |
  plus_terms p [] = p |
  plus_terms (((i, a) # p) as left) (((j, b) # q) as right) =
    (case i ⋚ j of
       Less ⇒ (i, a) # plus_terms p right
     | Equal ⇒ (i, a + b) # plus_terms p q
     | Greater ⇒ (j, b) # plus_terms left q)

def plus_natural : list (ℕ × ℕ) → list (ℕ × ℕ) → list (ℕ × ℕ) where plus_natural p q = plus_terms p q
|}) in
      let result = build ~client ["SparseClient.plus_terms"; "SparseClient.plus_natural"] "rust" in
      check ("the sum of terms is certified: " ^ String.concat "; " (List.map Problem.text result.problems))
        (Generation.successful result));
  run "OCaml and Rust run a halving recursion whose last case halves a successor" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "BitClient" ({|theory BitClient where
import Arithmetic.Natural.Bitwise
import Language.Extraction.Recursion
|} ^ Presentations.imports) in
      let candidate backend =
        let result = build ~client ["Arithmetic.Natural.Bitwise.digitwise"] backend in
        if not (Generation.successful result) then
          failwith ("digitwise is not exported: " ^ String.concat "; " (List.map Problem.text result.problems));
        Option.get result.candidate in
      (* Exclusive or, conjunction and disjunction, with either input
         exhausted first, and an equivalence that pads with ones. *)
      Native_client.ocaml ~client:{|let rec nat n = if n = 0 then Zero else Suc (nat (n - 1))
let rec value = function Zero -> 0 | Suc n -> 1 + value n
let () =
  assert (value (digitwise (fun a b -> a <> b) (nat 6) (nat 3)) = 5);
  assert (value (digitwise (&&) (nat 6) (nat 3)) = 2);
  assert (value (digitwise (||) (nat 12) (nat 10)) = 14);
  assert (value (digitwise (||) (nat 0) (nat 5)) = 5);
  assert (value (digitwise (=) (nat 2) (nat 1)) = 4);
  assert (value (digitwise (=) (nat 0) (nat 2)) = 1)|} (candidate "ocaml");
      Native_client.rust ~client:{|fn nat(n: u32) -> Nat { if n == 0 { Nat::Zero } else { Nat::Suc(link::Link::new(nat(n - 1))) } }
fn value(n: &Nat) -> u32 { match n { Nat::Zero => 0, Nat::Suc(m) => 1 + value(m) } }
fn main() {
    assert_eq!(value(&digitwise(&|a: bool, b: bool| a != b, nat(6), nat(3))), 5);
    assert_eq!(value(&digitwise(&|a: bool, b: bool| a && b, nat(6), nat(3))), 2);
    assert_eq!(value(&digitwise(&|a: bool, b: bool| a || b, nat(12), nat(10))), 14);
    assert_eq!(value(&digitwise(&|a: bool, b: bool| a || b, nat(0), nat(5))), 5);
    assert_eq!(value(&digitwise(&|a: bool, b: bool| a == b, nat(2), nat(1))), 4);
    assert_eq!(value(&digitwise(&|a: bool, b: bool| a == b, nat(0), nat(2))), 1);
}|} (candidate "rust"));
  (* Two recursive calls on the halves of a list under a measure: merge
     sort binds the second call's result inside the continuation of the
     first, and [halves] adds the two results directly. The certificate's
     induction step meets one evaluation hypothesis for each call, and
     each result is substituted from the induction hypothesis it settles. *)
  run "OCaml and Rust run a measured recursion on both halves of a list" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "HalvesClient" ({|theory HalvesClient where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Comparison
open import Arithmetic.Natural.Division
import Arithmetic.Natural.Subtraction
open import Arithmetic.Natural.WellFounded
open import Data.List.Basic
import Data.List.Sort.Merge
import Language.Extraction.Recursion
|} ^ Presentations.imports ^ {|
fun halves : list ℕ → ℕ where
  halves [] = Zero |
  halves [x] = x |
  halves ((x # y # zs) as xs) = halves (take (Suc (length zs div 2)) xs) + halves (drop (Suc (length zs div 2)) xs)
termination relation (measure length)
by (auto intro: measure_well_founded le_trans[OF length_take_le div_le_self])
|}) in
      let candidate backend =
        let result = build ~client ["Data.List.Sort.Merge.merge_sort"; "HalvesClient.halves"] backend in
        if not (Generation.successful result) then
          failwith ("merge sort is not exported: " ^ String.concat "; " (List.map Problem.text result.problems));
        Option.get result.candidate in
      Native_client.ocaml ~client:{|let rec nat n = if n = 0 then Zero else Suc (nat (n - 1))
let rec value = function Zero -> 0 | Suc n -> 1 + value n
let rec list = function [] -> Nil | x :: rest -> Cons (x, list rest)
let rec items = function Nil -> [] | Cons (x, rest) -> x :: items rest
let rec answer = function Leaf result -> result | Node (Pair (a, b), next) -> answer (next (a <= b))
let () =
  assert (items (answer (Data.List.Sort.Merge.merge_sort (list [5; 3; 9; 1; 4; 1]))) = [1; 1; 3; 4; 5; 9]);
  assert (items (answer (Data.List.Sort.Merge.merge_sort (list []))) = []);
  assert (value (HalvesClient.halves (list (List.map nat [4; 1; 3; 2; 5]))) = 15);
  assert (value (HalvesClient.halves (list [])) = 0)|} (candidate "ocaml");
      Native_client.rust ~client:{|fn nat(n: u32) -> Nat { if n == 0 { Nat::Zero } else { Nat::Suc(link::Link::new(nat(n - 1))) } }
fn value(n: &Nat) -> u32 { match n { Nat::Zero => 0, Nat::Suc(m) => 1 + value(m) } }
fn list<T: Clone>(items: &[T]) -> List<T> {
    items.iter().rev().fold(List::Nil, |rest, item| List::Cons(item.clone(), link::Link::new(rest)))
}
fn items(list: List<i32>) -> Vec<i32> {
    match list { List::Nil => vec![], List::Cons(head, tail) => [vec![head], items(tail.into_inner())].concat() }
}
fn answer(tree: Tree<List<i32>, Product<i32, i32>, bool>) -> List<i32> {
    match tree { Tree::Leaf(result) => result, Tree::Node(Product::Pair(a, b), next) => answer(next(a <= b)) }
}
fn main() {
    assert_eq!(items(answer(data::list::sort::merge::merge_sort(list(&[5, 3, 9, 1, 4, 1])))), vec![1, 1, 3, 4, 5, 9]);
    assert_eq!(items(answer(data::list::sort::merge::merge_sort(list(&[])))), Vec::<i32>::new());
    assert_eq!(value(&halves_client::halves(list(&[nat(4), nat(1), nat(3), nat(2), nat(5)]))), 15);
    assert_eq!(value(&halves_client::halves(list(&[]))), 0);
}|} (candidate "rust"));
  (* A connective the selected Boolean binds by its short-circuit law is the
     target's own operator: the right operand, exponential here, is not
     evaluated when the left decides. Were it evaluated before the call,
     either export would not finish. *)
  run "OCaml and Rust evaluate a connective's right operand only when the left does not decide" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "ShortClient" ({|theory ShortClient where
open import Arithmetic.Natural.Basic
open import Data.Boolean.Basic
import Language.Extraction.Recursion
|} ^ Presentations.imports ^ {|
fun explode : ℕ → bool where
  explode Zero = True |
  explode (Suc n) = (explode n && explode n)

def both : bool → ℕ → bool where both flag n = (flag && explode n)

def either : bool → ℕ → bool where either flag n = (flag || explode n)
|}) in
      let candidate backend =
        let result = build ~client ["ShortClient.both"; "ShortClient.either"] backend in
        if not (Generation.successful result) then
          failwith ("the connectives are not exported: " ^ String.concat "; " (List.map Problem.text result.problems));
        Option.get result.candidate in
      let ocaml = candidate "ocaml" and rust = candidate "rust" in
      check "OCaml runs the bound connectives as its own operators"
        (contains (source ocaml) "flag && explode" && contains (source ocaml) "flag || explode");
      check "Rust runs the bound connectives as its own operators"
        (contains (source rust) "flag && explode" && contains (source rust) "flag || explode");
      Native_client.ocaml ~client:{|let rec nat n = if n = 0 then Zero else Suc (nat (n - 1))
let () =
  assert (not (both false (nat 62)));
  assert (either true (nat 62));
  assert (both true (nat 3));
  assert (either false (nat 3))|} ocaml;
      Native_client.rust ~client:{|fn nat(n: u32) -> Nat { if n == 0 { Nat::Zero } else { Nat::Suc(link::Link::new(nat(n - 1))) } }
fn main() {
    assert!(!both(false, nat(62)));
    assert!(either(true, nat(62)));
    assert!(both(true, nat(3)));
    assert!(either(false, nat(3)));
}|} rust);
  (* OCaml leaves the order of a call's operands unspecified, so of a
     call's computed operands all but the last are evaluated first, in
     source order, through local definitions, one of which here ends the
     conjunction. Before the later disjunct the conjunction keeps its
     parentheses; otherwise the definition's body would take the disjunct
     in. *)
  run "OCaml keeps a conjunction ending in a local definition apart from a later disjunct" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "StrictClient" ({|theory StrictClient where
open import Arithmetic.Natural.Basic
open import Data.Boolean.Basic
import Language.Extraction.Recursion
|} ^ Presentations.imports ^ {|
def either_strict : bool → (ℕ → ℕ → bool) → (ℕ → ℕ) → ℕ → ℕ → bool → bool where
  either_strict first less scale low high second = ((first && less (scale low) (scale high)) || second)
|}) in
      let result = build ~client ["StrictClient.either_strict"] "ocaml" in
      if not (Generation.successful result) then
        failwith ("the connective is not exported: " ^ String.concat "; " (List.map Problem.text result.problems));
      let ocaml = Option.get result.candidate in
      (* As ocamlformat lays it out. *)
      check "the conjunction ending in a local definition is parenthesized"
        (contains (source ocaml) "  (first\n  &&\n  let operand = scale low in\n  less operand (scale high))\n  || second");
      Native_client.ocaml ~client:{|let () =
  let never _ _ = false and always _ _ = true and same value = value in
  assert (either_strict false never same Zero Zero true);
  assert (either_strict true never same Zero Zero true);
  assert (either_strict true always same Zero Zero false);
  assert (not (either_strict true never same Zero Zero false));
  assert (not (either_strict false always same Zero Zero false))|} ocaml);
  run "Rust runs the library's tree, list, option and sum functions" (fun () ->
      let candidate = generate "rust" in
      let text = source candidate in
      check "a recursive function receives its forwarded callback by reference"
        (contains text "pub fn map<T, U, F: Fn(T) -> U>(f: &F, ");
      check "a Boolean case recovered as a native conditional leaves no helper" (not (contains text "fn case"));
      check "filter tests each element with a native conditional" (contains text "if p(");
      check "same-named definitions of different theories take no collision suffix" (not (contains text "map_1"));
      Native_client.rust ~client:{|fn list(items: &[i32]) -> List<i32> {
    items.iter().rev().fold(List::Nil, |rest, &item| List::Cons(item, link::Link::new(rest)))
}
fn items(list: List<i32>) -> Vec<i32> {
    match list { List::Nil => vec![], List::Cons(head, tail) => [vec![head], items(tail.into_inner())].concat() }
}
fn labels(tree: Tree<i32>) -> Vec<i32> {
    match tree {
        Tree::Leaf => vec![],
        Tree::Node(left, label, right) => [labels(left.into_inner()), vec![label], labels(right.into_inner())].concat(),
    }
}
fn main() {
    let tree = Tree::Node(link::Link::new(Tree::Node(link::Link::new(Tree::Leaf), 1, link::Link::new(Tree::Leaf))), 2, link::Link::new(Tree::Leaf));
    assert_eq!(labels(data::tree::basic::map(&|x: i32| x * 10, tree)), vec![10, 20]);
    assert_eq!(items(data::list::basic::map(&|x: i32| x + 1, list(&[1, 2, 3]))), vec![2, 3, 4]);
    assert_eq!(items(data::list::basic::filter(&|x: &i32| x % 2 == 1, list(&[1, 2, 3, 4, 5]))), vec![1, 3, 5]);
    assert_eq!(data::list::basic::foldr(&|x: i32, rest: i32| x - rest, 0, list(&[1, 2, 3])), 2);
    assert_eq!(data::list::basic::foldl(&|total: i32, x: i32| total * 10 + x, 0, list(&[1, 2, 3])), 123);
    assert_eq!(data::list::basic::last(list(&[1, 2, 3])), Some(3));
    assert_eq!(data::list::basic::last(list(&[])), None);
    assert_eq!(items(data::list::basic::butlast(list(&[1, 2, 3]))), vec![1, 2]);
    assert_eq!(items(data::list::interleave::alternate(false, list(&[1, 2, 3, 4, 5]))), vec![1, 3, 5]);
    assert_eq!(items(data::list::interleave::alternate(true, list(&[1, 2, 3, 4, 5]))), vec![2, 4]);
    assert_eq!(data::maybe::basic::map(|x: i32| x * 2, Some(4)), Some(8));
    assert_eq!(data::maybe::basic::map(|x: i32| x * 2, None), None);
    match data::sum::basic::map(|x: i32| x + 1, |y: bool| !y, Sum::Inl(1)) { Sum::Inl(2) => (), _ => panic!("left") }
    match data::sum::basic::map(|x: i32| x + 1, |y: bool| !y, Sum::Inr(true)) { Sum::Inr(false) => (), _ => panic!("right") }
}
|} candidate);
  run "OCaml runs the library's tree, list, option and sum functions" (fun () ->
      let candidate = generate "ocaml" in
      let text = source candidate in
      check "filter tests each element with a native conditional" (contains text "if p h then");
      check "same-named definitions of different theories take no collision suffix" (not (contains text "map_1"));
      check "a Boolean case recovered as a native conditional leaves no helper" (not (contains text "let case"));
      Native_client.ocaml ~client:{|let rec of_list = function [] -> Nil | item :: rest -> Cons (item, of_list rest)
let rec to_list = function Nil -> [] | Cons (head, tail) -> head :: to_list tail
let rec labels = function Leaf -> [] | Node (left, label, right) -> labels left @ [label] @ labels right
let () =
  let tree = Node (Node (Leaf, 1, Leaf), 2, Leaf) in
  assert (labels (Data.Tree.Basic.map (fun x -> x * 10) tree) = [10; 20]);
  assert (to_list (Data.List.Basic.map (fun x -> x + 1) (of_list [1; 2; 3])) = [2; 3; 4]);
  assert (to_list (Data.List.Basic.filter (fun x -> x mod 2 = 1) (of_list [1; 2; 3; 4; 5])) = [1; 3; 5]);
  assert (Data.List.Basic.foldr (fun x rest -> x - rest) 0 (of_list [1; 2; 3]) = 2);
  assert (Data.List.Basic.foldl (fun total x -> total * 10 + x) 0 (of_list [1; 2; 3]) = 123);
  assert (Data.List.Basic.last (of_list [1; 2; 3]) = Some 3);
  assert (Data.List.Basic.last (of_list []) = None);
  assert (to_list (Data.List.Basic.butlast (of_list [1; 2; 3])) = [1; 2]);
  assert (to_list (Data.List.Interleave.alternate false (of_list [1; 2; 3; 4; 5])) = [1; 3; 5]);
  assert (to_list (Data.List.Interleave.alternate true (of_list [1; 2; 3; 4; 5])) = [2; 4]);
  assert (Data.Maybe.Basic.map (fun x -> x * 2) (Some 4) = Some 8);
  assert (Data.Maybe.Basic.map (fun x -> x * 2) None = None);
  assert (Data.Sum.Basic.map (fun x -> x + 1) not (Inl 1) = Inl 2);
  assert (Data.Sum.Basic.map (fun x -> x + 1) not (Inr true) = Inr false)
|} candidate);
  run "length computes with registered natural constructors" (fun () ->
      let candidate backend =
        let result = build ["Data.List.Basic.length"] backend in
        if not (Generation.successful result) then
          failwith (String.concat "\n" (List.map Problem.text result.problems));
        Option.get result.candidate in
      Native_client.ocaml ~client:{|let () =
  match length (Cons (1, Cons (2, Nil))) with
  | Suc (Suc Zero) -> () | _ -> failwith "length"|} (candidate "ocaml");
      Native_client.rust ~client:{|fn main() {
    let list = List::Cons(1, link::Link::new(List::Cons(2, link::Link::new(List::Nil))));
    let count = length(list);
    assert!(matches!(&count, Nat::Suc(a) if matches!(&**a, Nat::Suc(b) if matches!(&**b, Nat::Zero))));
}|} (candidate "rust"));
  run "Rust forwards stored functions to recursive callbacks" (fun () ->
      let client = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "CallbackClient" ({|theory CallbackClient where
open import Data.Boolean.Basic
open import Data.List.Basic
import Language.Extraction.Recursion
|} ^ Presentations.imports ^ {|
data callbackbox = CallbackBox (bool → bool)
fun transform : callbackbox → list bool → list bool where
  transform (CallbackBox operation) values = map operation values
|}) in
      let result = build ~client ~presentations:[Presentations.boolean] ["CallbackClient.transform"] "rust" in
      if not (Generation.successful result) then
        failwith (String.concat "\n" (List.map Problem.text result.problems));
      Native_client.rust ~client:{|fn main() {
    let callback = Callbackbox::CallbackBox(std::rc::Rc::new(|value: bool| !value));
    let values = List::Cons(true, link::Link::new(List::Cons(false, link::Link::new(List::Nil))));
    match transform(callback, values) {
      List::Cons(false, tail) => assert!(matches!(*tail, List::Cons(true, _))),
      _ => panic!("callback was not forwarded"),
    }
}|} (Option.get result.candidate));
  run "support theories in the profile move no root" (fun () ->
      (* Every root is declared in Data.List.Basic, the one exported theory,
         whether the export theory imports only the recursion model it needs
         or also mapping and presentation support and selects mappings from
         it. *)
      let bare = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "ListClient" {|theory ListClient where
import Data.List.Basic
import Language.Extraction.Recursion
|} in
      let roots = ["Data.List.Basic.foldr"; "Data.List.Basic.foldl"; "Data.List.Basic.append"] in
      let paths generated = List.map (fun root ->
          List.find_map (fun (binding : Layout.binding) ->
              if String.equal (Symbol_reference.name binding.constant) root then
                Some (binding.destination.file, binding.destination.modules, binding.destination.name)
              else None) generated.Generation.bindings) roots in
      List.iter (fun backend ->
          let alone = paths (build ~client:bare ~presentations:[] roots backend)
          and supported = paths (build roots backend) in
          check (backend ^ " places the single exported theory's roots at the root")
            (List.for_all (function Some (_, [], _) -> true | _ -> false) alone);
          check (backend ^ " keeps every root's path when support theories are added") (alone = supported))
        ["rust"; "ocaml"]);
  finish ()
