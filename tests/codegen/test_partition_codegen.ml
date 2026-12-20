(** Native clients for the library list partition and composition. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "PartitionClient" {|theory PartitionClient where
open import Data.Boolean.Basic
open import Data.List.Basic
open import Data.Maybe.Basic
open import Language.Extraction.Recursion

/// Split a list by a Boolean test.
def split : (α → bool) → list α → (list α × list α) where split p xs = partition p xs

/// Separate the two coordinates of a list of pairs.
def separate : list (α × β) → (list α × list β) where separate xs = unzip xs

/// Apply a list-valued computation and concatenate the results.
def expand : list α → (α → list β) → list β where expand xs f = Data.List.Basic.bind xs f

/// Decompose a list into an optional head and tail.
def first_parts : list α → maybe (α × list α) where first_parts xs = uncons xs

/// Combine pairs of entries until either input is exhausted.
def zip_apply : (α → β → γ) → list α → list β → list γ where
  zip_apply operation xs ys = zip_with operation xs ys
|}

let generate backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let roots = ["PartitionClient.split"; "PartitionClient.separate"; "PartitionClient.expand"; "PartitionClient.first_parts"; "PartitionClient.zip_apply"] in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///partition.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["PartitionClient"]
roots = ["PartitionClient.split", "PartitionClient.separate", "PartitionClient.expand", "PartitionClient.first_parts", "PartitionClient.zip_apply"]
[targets.test]
profile = %S
|} profile))) in
  let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd parsed.targets) theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let () =
  run "library partition preserves both sublist orders" (fun () ->
      Native_client.ocaml ~client:{|let rec list = function [] -> Nil | x :: xs -> Cons (x, list xs)
let rec items = function Nil -> [] | Cons (x, xs) -> x :: items xs
let () =
  let Pair (yes, no) = split (fun n -> if n mod 2 = 0 then True else False) (list [1; 2; 3; 4]) in
  assert (items yes = [2; 4]); assert (items no = [1; 3]);
  let Pair (yes, no) = split (fun _ -> failwith "called") Nil in
  assert (items yes = []); assert (items no = []);
  let Pair (left, right) = separate (list [Pair (1, "a"); Pair (2, "b")]) in
  assert (items left = [1; 2]); assert (items right = ["a"; "b"]);
  assert (items (expand (list [1; 2]) (fun n -> list [n; n + 10])) = [1; 11; 2; 12]);
  assert (first_parts Nil = Nothing);
  (match first_parts (list [1; 2]) with
   | Just (Pair (head, tail)) -> assert (head = 1 && items tail = [2])
   | Nothing -> failwith "missing head");
  assert (items (zip_apply (fun a b -> a + b) (list [1; 2; 3]) (list [10; 20])) = [11; 22]);
  assert (items (zip_apply (fun _ _ -> failwith "called") Nil (list [1])) = [])|} (generate "ocaml");
      Native_client.rust ~external_client:true ~client:{|fn list(xs: &[i32]) -> List<i32> {
    xs.iter().rev().fold(List::Nil, |tail, &x| List::Cons(x, link::Link::new(tail)))
}
fn items(xs: List<i32>) -> Vec<i32> {
    match xs { List::Nil => vec![], List::Cons(x, tail) => [vec![x], items(tail.into_inner())].concat() }
}
fn main() {
    let Product::Pair(yes, no) = split(|n| if n % 2 == 0 { Bool::True } else { Bool::False }, list(&[1, 2, 3, 4]));
    assert_eq!(items(yes), [2, 4]); assert_eq!(items(no), [1, 3]);
    let Product::Pair(yes, no) = split(|_: &i32| panic!("called"), List::Nil);
    assert!(items(yes).is_empty()); assert!(items(no).is_empty());
    let pairs = List::Cons(Product::Pair(1, String::from("a")), link::Link::new(List::Cons(Product::Pair(2, String::from("b")), link::Link::new(List::Nil))));
    let Product::Pair(left, right) = separate(pairs);
    assert_eq!(items(left), [1, 2]);
    match right { List::Cons(a, tail) => { assert_eq!(a, "a"); match tail.into_inner() { List::Cons(b, _) => assert_eq!(b, "b"), _ => panic!() } }, _ => panic!() }
    assert_eq!(items(expand(list(&[1, 2]), |n| list(&[n, n + 10]))), [1, 11, 2, 12]);
    assert!(matches!(first_parts(List::<i32>::Nil), Maybe::Nothing));
    match first_parts(list(&[1, 2])) {
        Maybe::Just(Product::Pair(head, tail)) => { assert_eq!(head, 1); assert_eq!(items(tail), [2]); }
        Maybe::Nothing => panic!("missing head"),
    }
    assert_eq!(items(zip_apply(&|a, b| a + b, list(&[1, 2, 3]), list(&[10, 20]))), [11, 22]);
    assert!(items(zip_apply(&|_: i32, _: i32| -> i32 { panic!("called") }, List::Nil, list(&[1]))).is_empty());
}|} (generate "rust"));
  finish ()
