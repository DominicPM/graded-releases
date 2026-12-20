(** Native clients for the library comparison-based insertion sort. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "SortClient" {|theory SortClient where
open import Data.Boolean.Basic
open import Data.List.Basic
open import Data.List.Sort.By
open import Language.Extraction.Recursion

def sort_list : (α → α → bool) → list α → list α where sort_list p xs = sort_by p xs
|}

let generate backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let roots = ["SortClient.sort_list"] in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///sort.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["SortClient"]
roots = ["SortClient.sort_list"]
[targets.test]
profile = %S
|} profile))) in
  let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd parsed.targets) theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let () =
  run "library comparator sort runs on native targets" (fun () ->
      Native_client.ocaml ~client:{|let rec list = function [] -> Nil | x :: xs -> Cons (x, list xs)
let rec items = function Nil -> [] | Cons (x, xs) -> x :: items xs
let le a b = if a <= b then True else False
let () =
  assert (items (sort_list le (list [3; 1; 2; 1])) = [1; 1; 2; 3]);
  assert (items (sort_list (fun _ _ -> failwith "called") Nil) = [])|} (generate "ocaml");
      Native_client.rust ~external_client:true ~client:{|fn list(xs: &[i32]) -> List<i32> {
    xs.iter().rev().fold(List::Nil, |tail, &x| List::Cons(x, link::Link::new(tail)))
}
fn items(xs: List<i32>) -> Vec<i32> {
    match xs { List::Nil => vec![], List::Cons(x, tail) => [vec![x], items(tail.into_inner())].concat() }
}
fn main() {
    assert_eq!(items(sort_list(&|a: &i32, b: &i32| if a <= b { Bool::True } else { Bool::False }, list(&[3, 1, 2, 1]))), [1, 1, 2, 3]);
    assert!(items(sort_list(&|_: &i32, _: &i32| -> Bool { panic!("called") }, List::Nil)).is_empty());
}|} (generate "rust"));
  finish ()
