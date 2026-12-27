(** Native ordered-list presentation for actual library operations. *)
open Graded
open Graded_codegen
open Check
open Codegen_check


let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "NativeListClient" {|theory NativeListClient where
open import Data.Boolean.Basic
open import Data.List.Basic
import Data.Maybe.Basic as Maybe
import Language.Extraction.Mappings.List
open import Language.Extraction.Recursion

/// A two-field value for testing ordinary constructor capture.
data duo α = Duo α α

/// A retained list transformation.
data list_slot α = ListSlot (list α → list α)

/// Retain a callback in a value.
def keep_list_callback : (list α → list α) → list_slot α where
  keep_list_callback operation = ListSlot (λxs : list α. operation xs)

/// Retain a partially applied list constructor.
def stored_cons : α → list_slot α where
  stored_cons x = keep_list_callback (Cons x)

/// Retain a closure that appends a captured suffix.
def stored_append : list α → list_slot α where
  stored_append suffix = keep_list_callback (λxs : list α. append xs suffix)

/// Retain a closure that maps a captured transformation.
def stored_map : (α → α) → list_slot α where
  stored_map f = keep_list_callback (λxs : list α. map f xs)

/// Append finite lists in order.
def concatenate : list α → list α → list α where concatenate xs ys = append xs ys

/// Map a function over a list.
def transform : (α → β) → list α → list β where transform f xs = map f xs

/// Fold a list from the right with a supplied callback.
def fold_right : (α → β → β) → β → list α → β where fold_right f initial xs = foldr f initial xs

/// Fold while updating the recursive initial value at each step.
fun fold_changing : (α → α → α) → α → list α → α where
  fold_changing f initial [] = initial |
  fold_changing f initial (x # xs) = f x (fold_changing f (f initial x) xs)

/// Return the first entry or a supplied fallback.
fun first_or : α → list α → α where
  first_or fallback [] = fallback |
  first_or fallback (argument # argument_1) = argument

/// Construct a list from two computed components.
def computed_cons : (α → α) → (α → list α) → α → list α where
  computed_cons first rest x = Cons (first x) (rest x)

/// Prepend the same element to each list in a list of lists.
def prepend_all : α → list (list α) → list (list α) where prepend_all x xs = map (Cons x) xs

/// Compute the element once before mapping the resulting constructor.
def prepend_computed : (α → α) → α → list (list α) → list (list α) where
  prepend_computed f x xs = map (Cons (f x)) xs

/// Return a partially applied list constructor after computing its head.
def constructor_after : (α → α) → α → (list α → list α) where
  constructor_after f x = Cons (f x)

/// Compute both fields of an ordinary constructor.
def both_computed : (α → α) → (α → α) → α → duo α where
  both_computed first second x = Duo (first x) (second x)

/// Form a two-field value using a named helper.
def make_duo : α → α → duo α where make_duo x y = Duo x y

/// Compute the arguments of a helper.
def helper_computed : (α → α) → (α → α) → α → duo α where
  helper_computed first second x = make_duo (first x) (second x)

/// Compute a curried callback's second argument before calling it.
def invoke_curried : (α → α → α) → (α → α) → α → α where
  invoke_curried operation next x = operation x (next x)

/// A mark that a list may contain.
data mark = Plain | Marked

/// Whether a list contains a mark, reading it front to back.
fun any_marked : list mark → mark where
  any_marked [] = Plain |
  any_marked (m # ms) = (case m of Plain ⇒ any_marked ms | Marked ⇒ Marked)

/// Read a list twice.
def marked_twice : list mark → duo mark where
  marked_twice ms = Duo (any_marked ms) (any_marked ms)

/// The entries of a list while they pass the test, the first failing one
/// replaced by the fallback and nothing after it, or nothing once two fail:
/// the two self calls are mapped under closures of their own.
fun tagged_entries : (α → bool) → α → bool → list α → Maybe.maybe (list α) where
  tagged_entries p fallback failed [] = Maybe.Just [] |
  tagged_entries p fallback failed (x # xs) =
    if p x then Maybe.map (Cons x) (tagged_entries p fallback failed xs)
    else if failed then Maybe.Nothing
    else Maybe.map (Cons fallback) (tagged_entries p fallback True xs)

/// The value combined onto itself once for each entry of the list: the
/// callback takes the value that the self call is also passed.
fun combined_onto : (α → α → α) → α → list β → α where
  combined_onto f a [] = a |
  combined_onto f a (x # xs) = f a (combined_onto f a xs)

/// Each entry's code followed by a separating False, as a unary code is
/// written: the self call is the tail of a cons that an append resumes.
fun separated : (α → list bool) → list α → list bool where
  separated f [] = [] |
  separated f (x # xs) = f x ++ False # separated f xs

/// Pair each entry with one computed value.
def pair_computed : (α → α) → α → list α → list (duo α) where
  pair_computed f x xs = map (Duo (f x)) xs

/// Whether every entry is true.
fun all_true : list bool → bool where
  all_true [] = True |
  all_true (b # bs) = (if b then all_true bs else False)

/// Whether every entry of a list, and the list with an entry in front, is
/// true: the longer list, built as a block, is the sole argument a call
/// borrows.
def all_true_with : bool → list bool → bool where
  all_true_with b bs = (if all_true (b # bs) then all_true bs else False)

/// Combine each entry, from the last, with two values computed before the
/// self call from the entry and the initial value, which wait on a stack as
/// a frame of two.
fun combine_steps : (α → α → α → α) → (α → α → α → α) → α → list α → α where
  combine_steps combine step_value initial_value [] = initial_value |
  combine_steps combine step_value initial_value (x # xs) =
    combine (step_value x initial_value initial_value) (step_value initial_value x x)
      (combine_steps combine step_value initial_value xs)

/// Retain a closure that drops the first entry of a list, or gives a
/// fallback for the empty list. Its parameter is named so that the shared
/// closure's first line is 60 columns wide, the widest that overflows its
/// call.
def stored_case : list α → list_slot α where
  stored_case fallback =
    keep_list_callback (λlists_whose_first_entry_the_slot_drops : list α.
      case lists_whose_first_entry_the_slot_drops of [] ⇒ fallback | x # rest ⇒ rest)
|}

let generate backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let roots = ["NativeListClient.concatenate"; "NativeListClient.transform"; "NativeListClient.computed_cons"; "NativeListClient.first_or"; "NativeListClient.prepend_all"; "NativeListClient.prepend_computed"; "NativeListClient.fold_right"; "NativeListClient.fold_changing"] @
      List.map (( ^ ) "NativeListClient.")
        (if backend = "ocaml" then ["pair_computed"; "both_computed"; "helper_computed"; "invoke_curried"]
         else ["constructor_after"; "marked_twice"; "stored_cons"; "stored_append"; "stored_map"; "tagged_entries";
               "combined_onto"; "separated"; "all_true_with"; "combine_steps"; "stored_case"]) in
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///native-list.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["NativeListClient"]
roots = [%s]
[targets.test]
profile = %S
|} (String.concat ", " (List.map (Printf.sprintf "%S") roots)) profile))) in
  let target = List.hd parsed.targets in
  let mappings, target = Presentations.assemble ~backend theory target ["Language.Extraction.Mappings.List.list"] in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let () =
  run "OCaml uses native lists for library recursion" (fun () ->
      Native_client.ocaml ~client:{|let () =
  assert (concatenate [1; 2] [3] = [1; 2; 3]);
  let order = ref [] in
  let first x = order := !order @ [1]; x in
  let rest x = order := !order @ [2]; [x + 1] in
  assert (computed_cons first rest 7 = [7; 8]);
  assert (!order = [1; 2]);
  order := [];
  assert (both_computed first (fun x -> order := !order @ [2]; x + 1) 7 = Duo (7, 8));
  assert (!order = [1; 2]);
  order := [];
  assert (helper_computed first (fun x -> order := !order @ [2]; x + 1) 7 = Duo (7, 8));
  assert (!order = [1; 2]);
  order := [];
  let operation x = order := !order @ [1]; fun y -> x + y in
  let next x = order := !order @ [2]; x + 1 in
  assert (invoke_curried operation next 3 = 7);
  assert (!order = [2; 1]);
  assert (concatenate [] [1] = [1]);
  assert (transform (fun x -> x + 1) [1; 2] = [2; 3]);
  assert (transform (fun _ -> failwith "called") [] = []);
  assert (prepend_all 9 [[1]; []] = [[9; 1]; [9]]);
  let calls = ref 0 in
  assert (prepend_computed (fun x -> incr calls; x + 1) 4 [] = []);
  assert (!calls = 1);
  assert (prepend_computed (fun x -> incr calls; x + 1) 4 [[1]; []] = [[5; 1]; [5]]);
  assert (!calls = 2);
  assert (pair_computed (fun x -> incr calls; x + 1) 4 [] = []);
  assert (!calls = 3);
  assert (pair_computed (fun x -> incr calls; x + 1) 4 [1; 2] = [Duo (5, 1); Duo (5, 2)]);
  assert (!calls = 4)|} (generate "ocaml"));
  run "Rust uses native deques for library recursion" (fun () ->
      let candidate = generate "rust" in
      let text = (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents in
      check "a list only read is borrowed" (contains text "pub fn marked_twice(ms: &VecDeque<Mark>)");
      check "a loop walks a borrowed list with for" (contains text "for m in list {");
      check "closures saved by two self calls share their stack boxed"
        (contains text "Vec<Box<dyn FnOnce(_) -> _>>");
      check "a self call bound before its consumer is resumed from a stack of clones"
        (contains text "pending.push(a.clone());" && contains text "result = f(&frame, result);");
      check "a list read twice is not copied" (not (List.exists (fun (clone : Native.clone) ->
          contains clone.item "marked") candidate.clones));
      (* A borrowed block as a sole argument, a frame of several values
         pushed as a tuple, and a shared closure up to 60 columns wide on
         its first line, overflow their calls. *)
      Native_client.rust_formatted text;
      Native_client.rust ~external_client:true ~client:{|use std::collections::VecDeque;
fn main() {
    let marks = VecDeque::from([Mark::Plain, Mark::Marked]);
    assert!(matches!(marked_twice(&marks), Duo(Mark::Marked, Mark::Marked)));
    assert!(matches!(marked_twice(&VecDeque::from([Mark::Plain])), Duo(Mark::Plain, Mark::Plain)));
    assert_eq!(marks.len(), 2);
    assert_eq!(fold_changing(&|x, y| x - y, 0, VecDeque::from([1, 2])), -4);
    let order = std::cell::RefCell::new(Vec::new());
    let combine = |x, y| { order.borrow_mut().push(x); x - y };
    assert_eq!(fold_right(&combine, 0, VecDeque::from([1, 2, 3])), 2);
    assert_eq!(*order.borrow(), [3, 2, 1]);
    assert_eq!(fold_right(&|x, y| x + y, 0, std::iter::repeat_n(1, 100_000).collect()), 100_000);
    let first = VecDeque::from([1, 2]);
    let second = VecDeque::from([3]);
    assert_eq!(concatenate(first, second), VecDeque::from([1, 2, 3]));
    assert_eq!(concatenate(VecDeque::new(), VecDeque::from([1])), VecDeque::from([1]));
    assert_eq!(transform(&|x| x + 1, VecDeque::from([1, 2])), VecDeque::from([2, 3]));
    assert_eq!(transform(&|_: i32| -> i32 { panic!("called") }, VecDeque::new()), VecDeque::new());
    let nested = VecDeque::from([VecDeque::from([1, 2]), VecDeque::new()]);
    assert_eq!(transform(&|xs| xs, nested), VecDeque::from([VecDeque::from([1, 2]), VecDeque::new()]));
    struct MoveOnly(i32);
    let output = concatenate(VecDeque::from([MoveOnly(1)]), VecDeque::from([MoveOnly(2)]));
    assert_eq!(output.into_iter().map(|x| x.0).collect::<Vec<_>>(), [1, 2]);
    assert_eq!(prepend_all(9, VecDeque::from([VecDeque::from([1]), VecDeque::new()])),
        VecDeque::from([VecDeque::from([9, 1]), VecDeque::from([9])]));
    let calls = std::cell::Cell::new(0);
    let compute = |x| { calls.set(calls.get() + 1); x + 1 };
    assert_eq!(prepend_computed(compute, 4, VecDeque::new()), VecDeque::new());
    assert_eq!(calls.get(), 1);
    assert_eq!(prepend_computed(compute, 4, VecDeque::from([VecDeque::from([1]), VecDeque::new()])),
        VecDeque::from([VecDeque::from([5, 1]), VecDeque::from([5])]));
    assert_eq!(calls.get(), 2);
    let calls = std::cell::Cell::new(0);
    let constructor = constructor_after(|x: String| { calls.set(calls.get() + 1); x + "1" }, String::from("a"));
    assert_eq!(calls.get(), 1);
    assert_eq!(constructor(VecDeque::from([String::from("b")])), VecDeque::from([String::from("a1"), String::from("b")]));
    assert_eq!(constructor(VecDeque::new()), VecDeque::from([String::from("a1")]));
    assert_eq!(calls.get(), 1);
    let ListSlot(stored) = stored_cons(String::from("z"));
    assert_eq!(stored(VecDeque::new()), VecDeque::from([String::from("z")]));
    assert_eq!(stored(VecDeque::from([String::from("q")])), VecDeque::from([String::from("z"), String::from("q")]));
    let ListSlot(append_suffix) = stored_append(VecDeque::from([String::from("end")]));
    assert_eq!(append_suffix(VecDeque::from([String::from("a")])), VecDeque::from([String::from("a"), String::from("end")]));
    assert_eq!(append_suffix(VecDeque::new()), VecDeque::from([String::from("end")]));
    let suffix = String::from("!");
    let ListSlot(map_owned) = stored_map(move |x: String| x + &suffix);
    assert_eq!(map_owned(VecDeque::from([String::from("a")])), VecDeque::from([String::from("a!")]));
    assert_eq!(map_owned(VecDeque::from([String::from("b")])), VecDeque::from([String::from("b!")]));
    let events = std::cell::RefCell::new(Vec::new());
    let first = |x: &i32| { events.borrow_mut().push(1); *x };
    let rest = |x: &i32| { events.borrow_mut().push(2); VecDeque::from([x + 1]) };
    assert_eq!(computed_cons(first, rest, &7), VecDeque::from([7, 8]));
    assert_eq!(*events.borrow(), [1, 2]);
    assert_eq!(first_or(0, VecDeque::from([4, 5])), 4);
    assert_eq!(first_or(9, VecDeque::<i32>::new()), 9);
    let positive = |x: &i32| if *x > 0 { Bool::True } else { Bool::False };
    let tagged = tagged_entries(&positive, 0, Bool::False, VecDeque::from([1, -2, 3]));
    assert!(matches!(tagged, Maybe::Just(xs) if xs == VecDeque::from([1, 0, 3])));
    assert!(matches!(tagged_entries(&positive, 0, Bool::False, VecDeque::from([-1, -2])), Maybe::Nothing));
    assert_eq!(combined_onto(&|x: &i32, y| x + y, 1, &VecDeque::from([(), ()])), 3);
    let units: VecDeque<()> = std::iter::repeat_n((), 1_000_000).collect();
    assert_eq!(combined_onto(&|x: &u64, y| x + y, 1, &units), 1_000_001);
    let long: VecDeque<i32> = std::iter::repeat_n(1, 100_000).collect();
    assert!(matches!(tagged_entries(&positive, 0, Bool::False, long), Maybe::Just(xs) if xs.len() == 100_000));
    let ones = |n: u32| (0..n).map(|_| Bool::True).collect::<VecDeque<_>>();
    let code = separated(&ones, VecDeque::from([2, 0, 1]));
    assert!(code.into_iter().map(|bit| matches!(bit, Bool::True)).eq([true, true, false, false, true, false]));
}|} candidate);
  finish ()
