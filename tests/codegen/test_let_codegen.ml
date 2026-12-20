(** Native clients for source local definitions and their evaluation order. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "LetClient" {|theory LetClient where
open import Data.Boolean.Basic
open import Function.Basic

/// Compute a value once and use it twice.
def duplicate : (α → α) → α → (α × α) where
  duplicate f x = let value = f x in (value, value)

/// Keep the original input after computing a value.
def retain : (α → α) → α → (α × α) where
  retain f x = let value = f x in (x, value)

/// Capture a locally bound value in a returned function.
def local_closure : α → (bool → α) where
  local_closure x = let value = x in (λignored : bool. value)

/// Apply a locally constructed function after evaluating its bound value.
def applied : (α → α) → (α → bool) → α → α where
  applied make test x = (let value = make x in (λignored : bool. value)) (test x)

/// Evaluate a local definition only in the selected branch.
def branch : bool → (α → α) → α → α where
  branch condition f x = if condition then (let value = f x in value) else x

/// Evaluate a local definition even when its value is unused.
def unused : (α → α) → α → α where
  unused f x = let value = f x in x

/// A value that may carry a Boolean.
data choice = Absent | Present bool

/// Rebuild exactly the constructor and bound field of the input.
fun rebuild : choice → choice where
  rebuild Absent = Absent |
  rebuild (Present value) = Present value

/// A changed field must still run its supplied computation.
def rebuild_effect : (bool → bool) → choice → choice where
  rebuild_effect f c = case c of Absent ⇒ Absent | Present value ⇒ Present (f value)

/// An otherwise unchanged field does not justify dropping a strict effect.
def rebuild_unused_effect : (bool → bool) → choice → choice where
  rebuild_unused_effect f c =
    case c of Absent ⇒ Absent | Present value ⇒ (let ignored = f value in Present value)

/// A computed scrutinee must be evaluated exactly once.
def rebuild_computed : (choice → choice) → choice → choice where
  rebuild_computed f c = case f c of Absent ⇒ Absent | Present value ⇒ Present value

/// Nested reconstruction must reuse the corresponding inner value.
def rebuild_nested : choice → choice → choice where
  rebuild_nested outer inner =
    case outer of Absent ⇒ inner |
      Present first ⇒ (case inner of Absent ⇒ outer | Present second ⇒ Present second)

/// A recursive constructor allows the field to shadow its scrutinee's name.
data chain = Stop | Link chain

/// Rebuilding a shadowed constructor must not return its inner field.
def rebuild_shadowed : chain → chain where
  rebuild_shadowed value = case value of Stop ⇒ Stop | Link value ⇒ Link value

/// Distinct ordered fields of a native algebraic constructor.
data duo = Together bool bool

/// Permuting fields is not reconstruction of the matched value.
def swap_fields : duo → duo where
  swap_fields value = case value of Together first second ⇒ Together second first

/// The parameter is absent from the actual constructor fields.
data tagged α = Tagged bool

/// Equal constructor fields may still inhabit a different result type.
def retag : tagged α → tagged β where
  retag value = case value of Tagged bit ⇒ Tagged bit

/// A saturated case-helper application inside a condition, which evaluates
/// only the handler its scrutinee selects.
def direct_case : (bool → bool) → bool → choice → bool where
  direct_case f x c = if choice.case (f x) (λy. y) c then True else False

/// A recovered source case evaluates only its selected branch.
def branch_case : (bool → bool) → bool → choice → bool where
  branch_case f x c = case c of Absent ⇒ f x | Present y ⇒ y

/// Apply an arbitrary supplied selector, retaining ordinary strict operands.
def apply_case : (bool → (bool → bool) → choice → bool) → bool → (bool → bool) → choice → bool where
  apply_case selector fallback handler c = selector fallback handler c

/// Passing the case helper as a first-class value remains strict.
def first_class_case : (bool → bool) → bool → choice → bool where
  first_class_case f x c = apply_case choice.case (f x) (λy. y) c

/// A handler captures an outer variable distinct from its constructor field.
def capture_case : bool → choice → bool where
  capture_case value c = if choice.case value (λfield. value) c then True else False

/// A partial selector evaluates its supplied fallback before returning.
def partial_case : (bool → bool) → bool → (bool → bool) → choice → bool where
  partial_case f x = choice.case (f x)

/// A constructor's handler body runs only when that constructor is selected.
def handler_case : (bool → bool) → bool → choice → bool where
  handler_case f x c = if choice.case x (λy. f y) c then True else False

/// A direct selector computes its scrutinee, then only the selected handler.
def ordered_case : (bool → bool) → (bool → bool → bool) → (bool → choice) → bool → bool where
  ordered_case fallback handler scrutinee x =
    if choice.case (fallback x) (handler x) (scrutinee x) then True else False
|}

let generate ?(step = false) ?roots backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let roots = match roots with Some roots -> roots | None ->
    ["LetClient.duplicate"; "LetClient.retain"; "LetClient.unused"; "LetClient.branch"; "LetClient.local_closure"; "LetClient.applied"] @
    (if backend = "ocaml" then ["LetClient.direct_case"; "LetClient.branch_case"; "LetClient.first_class_case"; "LetClient.capture_case"; "LetClient.partial_case"; "LetClient.handler_case"; "LetClient.ordered_case"] else []) in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///let.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["LetClient"]
roots = [%s]
[targets.test]
profile = %S
%s|} (String.concat ", " (List.map (Printf.sprintf "%S") roots)) profile
        (if step then "[targets.test.options]\nstep = [\"Budget\", \"tick\"]\n" else "")))) in
  let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd parsed.targets) theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let () =
  run "exact native constructor reconstruction retains its matched value" (fun () ->
      let roots = ["LetClient.rebuild"; "LetClient.rebuild_effect"; "LetClient.rebuild_unused_effect";
          "LetClient.rebuild_computed"; "LetClient.rebuild_nested"; "LetClient.rebuild_shadowed";
          "LetClient.swap_fields"; "LetClient.retag"] in
      Native_client.ocaml ~client:{|let () =
  let original = Present True in
  assert (rebuild original == original);
  let calls = ref 0 in
  assert (rebuild_effect (fun _ -> incr calls; False) original = Present False);
  assert (!calls = 1);
  assert (rebuild_unused_effect (fun x -> incr calls; x) original = original);
  assert (!calls = 2);
  assert (rebuild_computed (fun x -> incr calls; x) original = original);
  assert (!calls = 3);
  let inner = Present False in
  assert (rebuild_nested original inner == inner);
  assert (rebuild_nested original Absent == original);
  assert (rebuild_nested Absent inner == inner);
  assert (rebuild_shadowed (Link Stop) = Link Stop);
  assert (swap_fields (Together (True, False)) = Together (False, True));
  let retagged : chain tagged = retag (Tagged True : choice tagged) in
  assert (retagged = Tagged True)
|} (generate ~roots "ocaml"));
  run "inlined private selectors compile with unused declarations as errors" (fun () ->
      let candidate = generate ~roots:["LetClient.direct_case"] "ocaml" in
      let artifacts = List.map (fun (artifact : Native.artifact) ->
          if artifact.role = Native.Source then
            {artifact with contents = "[@@@warning \"+32\"]\n[@@@warnerror \"+32\"]\n" ^ artifact.contents}
          else artifact) candidate.artifacts in
      Native_client.ocaml ~client:{|let () =
  assert (direct_case (fun x -> x) True (Present False) = False);
  assert (direct_case (fun x -> x) True Absent = True)
|} {candidate with artifacts});
  run "local definitions evaluate once and retain scope" (fun () ->
      Native_client.ocaml ~client:{|let () =
  let calls = ref 0 in
  let next value = incr calls; value ^ "!" in
  let Pair (a, b) = duplicate next "x" in
  assert (a = "x!" && b = "x!" && !calls = 1);
  let Pair (a, b) = retain next "y" in
  assert (a = "y" && b = "y!" && !calls = 2);
  assert (unused next "z" = "z" && !calls = 3);
  assert (branch False next "a" = "a" && !calls = 3);
  assert (branch True next "a" = "a!" && !calls = 4);
  let f = local_closure "captured" in
  assert (f True = "captured" && f False = "captured");
  let events = ref [] in
  let make value = events := !events @ [1]; value in
  let test _ = events := !events @ [2]; True in
  assert (applied make test "a" = "a");
  assert (List.sort compare !events = [1; 2])|} (generate "ocaml");
      Native_client.rust ~external_client:true ~client:{|fn main() {
    let calls = std::cell::Cell::new(0);
    let next = |value: String| { calls.set(calls.get() + 1); value + "!" };
    let next_lent = |value: &String| next(value.clone());
    let Product::Pair(a, b) = duplicate(next, String::from("x"));
    assert_eq!((a, b), (String::from("x!"), String::from("x!")));
    assert_eq!(calls.get(), 1);
    let Product::Pair(a, b) = retain(next_lent, String::from("y"));
    assert_eq!((a, b), (String::from("y"), String::from("y!")));
    assert_eq!(calls.get(), 2);
    assert_eq!(unused(next_lent, String::from("z")), "z");
    assert_eq!(calls.get(), 3);
    assert_eq!(branch(Bool::False, next, String::from("a")), "a");
    assert_eq!(calls.get(), 3);
    assert_eq!(branch(Bool::True, next, String::from("a")), "a!");
    assert_eq!(calls.get(), 4);
    let f = local_closure(String::from("captured"));
    assert_eq!(f(Bool::True), "captured");
    assert_eq!(f(Bool::False), "captured");
    let events = std::cell::RefCell::new(Vec::new());
    let make = |value: &String| { events.borrow_mut().push(1); value.clone() };
    let test = |_: &String| { events.borrow_mut().push(2); Bool::True };
    assert_eq!(applied(make, test, &String::from("a")), "a");
    assert_eq!(*events.borrow(), [1, 2]);
}|} (generate "rust"));
  run "direct cases evaluate only the selected handler, first-class and partial ones their operands" (fun () ->
      Native_client.ocaml ~client:{|let () =
  let calls = ref 0 in
  let throwing _ = incr calls; raise Exit in
  assert (branch_case throwing True (Present False) = False && !calls = 0);
  assert (direct_case throwing True (Present False) = False && !calls = 0);
  (try ignore (direct_case throwing True Absent); assert false with Exit -> ());
  assert (!calls = 1);
  (try ignore (first_class_case throwing True (Present False)); assert false with Exit -> ());
  assert (!calls = 2);
  let identity x = incr calls; x in
  assert (direct_case identity True (Present False) = False && !calls = 2);
  assert (direct_case identity True Absent = True && !calls = 3);
  assert (capture_case True (Present False) = True);
  assert (capture_case False (Present True) = False);
  let created = ref false in
  (try
     let partial = partial_case throwing True in
     created := true;
     ignore (partial (fun x -> x) Absent);
     assert false
   with Exit -> ());
  assert (!calls = 4 && not !created);
  assert (handler_case throwing True Absent = True && !calls = 4);
  (try ignore (handler_case throwing True (Present False)); assert false with Exit -> ());
  assert (!calls = 5);
  let events = ref [] in
  let mark event = events := !events @ [event] in
  let fallback x = mark "fallback"; x in
  let handler _ = mark "handler"; fun y -> mark "selected"; y in
  let scrutinee x = mark "scrutinee"; Present x in
  assert (ordered_case fallback handler scrutinee True = True);
  assert (!events = ["scrutinee"; "handler"; "selected"])
|} (generate "ocaml"));
  run "direct cases charge no work hook" (fun () ->
      let support = ["budget", {|exception Exhausted
val reset : int -> unit
val tick : unit -> unit|}, {|exception Exhausted
let remaining = ref 0
let reset count = remaining := count
let tick () = if !remaining = 0 then raise Exhausted else decr remaining|}] in
      Native_client.ocaml ~support ~client:{|let () =
  let calls = ref 0 in
  let counted x = incr calls; x in
  Budget.reset 0;
  assert (direct_case counted True (Present False) = False && !calls = 0);
  assert (direct_case counted True Absent = True && !calls = 1)
|} (generate ~step:true "ocaml"));
  finish ()
