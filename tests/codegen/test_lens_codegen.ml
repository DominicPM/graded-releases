(** Real library lenses exercise higher-order constructors and callbacks on
    both native targets. Generated execution is an empirical check, not a proof
    of native semantics. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "LensClient" {|theory LensClient where
open import Data.Boolean.Basic
open import Data.Lens.Basic

/// A stored read callback retains its input; writes leave the state unchanged.
def constant_lens : α → lens bool α where
  constant_lens value = mk_lens (λstate : bool. value) (λnew : α. λstate : bool. state)

/// Return a lens reader as a stored callable.
def reader : lens bool α → (bool → α) where reader focus = read focus

/// Read an actual stored lens.
def observe : lens bool α → bool → α where observe focus state = read focus state

/// Read from a lens produced by a callback.
def ordered : (bool → lens bool α) → (bool → bool) → bool → α where
  ordered make convert value = read (make value) (convert value)

/// Evaluate both computed arguments of a curried callback before calling it.
def ordered_apply : (bool → bool → bool) → (bool → bool) → (bool → bool) → bool → bool where
  ordered_apply f first second value = f (first value) (second value)

/// Call a curried callback after both inputs have been supplied.
def call_pair : (bool → bool → bool) → bool → bool → bool where
  call_pair f first second = f first second

/// Compute the final argument before invoking the generated helper.
def ordered_helper : (bool → bool → bool) → (bool → bool) → bool → bool where
  ordered_helper f second value = call_pair f value (second value)

/// Compute two callback results as operands of a generated helper.
def ordered_calls : (bool → bool → bool) → (bool → bool) → (bool → bool) → bool → bool where
  ordered_calls f first second value = call_pair f (first value) (second value)

/// Pass an input through a callback, then give the reader of a lens holding
/// what the callback gave.
def tagged : (bool → bool) → bool → bool → bool where tagged f x = read (constant_lens (f x))

/// Evaluate the later input of a helper returning a callable before calling
/// the helper, which applies its callback.
def tagged_order : (bool → bool) → (bool → bool) → bool → bool where
  tagged_order f g value = tagged f value (g value)

/// Conjoin two Booleans without applying any callback.
def conjoin_flags : bool → bool → bool where conjoin_flags a b = if a then b else False

/// Two calls of the callback-free helper as operands of a third.
def pure_operands : bool → bool → bool where
  pure_operands x y = conjoin_flags (conjoin_flags x y) (conjoin_flags y x)

/// Read the same lens again when the first reading is true.
def reread : lens bool bool → bool → bool where
  reread focus state = if read focus state then read focus state else False

/// Apply a callback to an argument.
def apply : (bool → α) → bool → α where apply f value = f value

/// Pass a partially applied accessor to another callback consumer.
def pass_reader : lens bool α → bool → α where
  pass_reader focus value = apply (read focus) value

/// Write an actual stored lens.
def replace : lens bool α → α → bool → bool where replace focus value state = write focus value state
|}

let generate ?(extra = []) backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let roots = ["LensClient.constant_lens"; "LensClient.observe"; "LensClient.replace"; "LensClient.reader"; "LensClient.ordered"; "LensClient.ordered_apply"; "LensClient.ordered_helper"; "LensClient.ordered_calls"; "LensClient.pure_operands"; "LensClient.reread"; "LensClient.tagged_order"] @ extra in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///lens.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["LensClient"]
roots = [%s]
[targets.test]
profile = %S
|} (String.concat ", " (List.map (Printf.sprintf "%S") roots)) profile))) in
  let target = List.hd parsed.targets in
  let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let () =
  run "library lenses retain generic data in stored closures" (fun () ->
      let ocaml = generate "ocaml" in
      let source = List.find (fun (artifact : Native.artifact) -> artifact.role = Source) ocaml.artifacts in
      check "generated helper calls do not bind inert partial applications"
        (contains source.contents "call_pair f value (second value)");
      check "operands of callback-free helpers need no sequencing"
        (contains source.contents "conjoin_flags (conjoin_flags x y) (conjoin_flags y x)");
      check "callback results passed to a generated helper are sequenced"
        (contains source.contents "let operand = first value in");
      Native_client.ocaml ~client:{|let () =
  let lens = constant_lens "value" in
  assert (observe lens True = "value");
  assert (observe lens False = "value");
  let get = reader lens in
  assert (get True = "value");
  assert (get False = "value");
  assert (replace lens "ignored" True = True);
  assert (reread (constant_lens True) True = True);
  assert (reread (constant_lens False) True = False);
  let events = ref [] in
  let make _ = events := !events @ [1]; constant_lens "ordered" in
  let convert x = events := !events @ [2]; x in
  assert (ordered make convert True = "ordered");
  assert (!events = [1; 2]);
  events := [];
  let first x = events := !events @ [1]; x in
  let f x = events := !events @ [2]; fun y -> events := !events @ [4]; if x = y then True else False in
  let second x = events := !events @ [3]; x in
  assert (ordered_apply f first second True = True);
  assert (!events = [1; 3; 2; 4]);
  events := [];
  assert (ordered_helper f second True = True);
  assert (!events = [3; 2; 4]);
  events := [];
  assert (ordered_calls f first second True = True);
  assert (!events = [1; 3; 2; 4]);
  events := [];
  assert (tagged_order first second True = True);
  assert (!events = [3; 1])|} ocaml;
      Native_client.rust ~client:{|fn main() {
    let lens = constant_lens(String::from("value"));
    assert_eq!(observe(lens.clone(), Bool::True), "value");
    assert_eq!(observe(lens.clone(), Bool::False), "value");
    let get = reader(lens.clone());
    assert_eq!(get(Bool::True), "value");
    assert_eq!(get(Bool::False), "value");
    assert!(matches!(replace(lens, String::from("ignored"), Bool::True), Bool::True));
    assert!(matches!(reread(constant_lens(Bool::True), Bool::True), Bool::True));
    assert!(matches!(reread(constant_lens(Bool::False), Bool::True), Bool::False));
    let events = std::cell::RefCell::new(Vec::new());
    let make = |_| { events.borrow_mut().push(1); constant_lens(String::from("ordered")) };
    let convert = |x| { events.borrow_mut().push(2); x };
    assert_eq!(ordered(make, convert, Bool::True), "ordered");
    assert_eq!(*events.borrow(), [1, 2]);
    events.borrow_mut().clear();
    let first = |x| { events.borrow_mut().push(1); x };
    let second = |x| { events.borrow_mut().push(3); x };
    assert!(matches!(tagged_order(first, second, Bool::True), Bool::True));
    assert_eq!(*events.borrow(), [3, 1]);
}|} (generate "rust"));
  run "callable-return partial callbacks preserve lens reads in Rust" (fun () ->
      Native_client.rust ~client:{|fn main() {
    assert_eq!(pass_reader(constant_lens(String::from("value")), Bool::True), "value");
}|} (generate ~extra:["LensClient.pass_reader"] "rust"));
  finish ()
