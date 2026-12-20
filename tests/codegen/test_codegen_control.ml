(** Native work hooks must stop recursive search and array traversals without
    changing ordinary exports or the values of completed computations. *)
open Graded
open Graded_codegen
open Check

let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "WorkHook" {|theory WorkHook where
import Language.Extraction.Recursion

data chain = Stop | Next chain
data parity = Even | Odd

fun copy : chain → chain where
  copy Stop = Stop |
  copy (Next rest) = Next (copy rest)

fun even : chain → parity and odd : chain → parity where
  even Stop = Even |
  even (Next rest) = odd rest |
  odd Stop = Odd |
  odd (Next rest) = even rest

def wrapped : chain → chain where
  wrapped value = copy value

def stored : chain where
  stored = copy (Next Stop)

def use_stored : chain → chain where
  use_stored ignored = stored

def pass : α → α where
  pass value = value

def use_identity : chain → chain where
  use_identity value = pass value

def use_identity_alias : chain → chain where
  use_identity_alias value = use_identity value

def use_computed_identity : chain → chain where
  use_computed_identity value = pass (copy value)

def use_callback_identity : (chain → chain) → chain → chain where
  use_callback_identity callback value = pass callback value

def identity_value : chain → chain where
  identity_value = pass

def stored_lambda : α → α where
  stored_lambda = pass (λ value. value)

def stored_function : α → α where
  stored_function = pass pass
|}

let generate ?(placement = "") ?(roots = ["WorkHook.wrapped"; "WorkHook.even"]) options =
  let configuration = chosen (Profile.parse (Source.make ~uri:"memory:///work-hook.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["WorkHook"]
roots = [%s]
[targets.test]
profile = "ocaml-5.5-v1"
%s%s|} (String.concat ", " (List.map (Printf.sprintf "%S") roots)) options placement))) in
  let target = List.hd configuration.targets in
  let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts theory roots in
  let generation = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful generation) then
    failwith (String.concat "\n" (List.map Problem.text generation.problems));
  Option.get generation.candidate

let support = ["budget", {|module Work : sig
  exception Cancelled
  exception Exhausted
  val reset : int -> unit
  val cancel : unit -> unit
  val calls : unit -> int
  val tick : unit -> unit
end|}, {|module Work = struct
  exception Cancelled
  exception Exhausted
  let left = ref max_int
  let stopped = ref false
  let count = ref 0
  let reset allowance = left := allowance; stopped := false; count := 0
  let cancel () = stopped := true
  let calls () = !count
  let tick () =
    if !stopped then raise Cancelled;
    if !left <= 0 then raise Exhausted;
    decr left; incr count
end|}]

let source (candidate : Native.candidate) =
  (List.find (fun artifact -> artifact.Native.role = Source) candidate.artifacts).contents

let () =
  run "work hook paths are explicit absolute OCaml values" (fun () ->
      let path parts = ["step", Graded_wire.Json.Array (List.map (fun part -> Graded_wire.Json.String part) parts)] in
      List.iter (fun parts -> check "a malformed hook path is rejected"
          (Result.is_error (Ocaml_backend.settings (path parts))))
        [[]; ["tick"]; ["budget"; "tick"]; ["Budget"; "Tick"]; ["Budget"; "let"];
         ["Budget"; "land"]; ["Budget"; "mod"]; ["Budget"; "bad.path"]; ["Budget"; "tick ()"]];
      check "a hook path cannot contain non-string components"
        (Result.is_error (Ocaml_backend.settings ["step", Graded_wire.Json.Array
              [Graded_wire.Json.String "Budget"; Graded_wire.Json.Bool true]]));
      check "a hook option cannot be supplied twice"
        (Result.is_error (Ocaml_backend.settings (path ["Budget"; "tick"] @ path ["Budget"; "tick"])));
      check "a nested module path is accepted"
        ((chosen (Ocaml_backend.settings (path ["Budget"; "Work"; "tick"]))).step
         = Some ["Budget"; "Work"; "tick"]);
      check "ordinary settings carry no hook" ((chosen (Ocaml_backend.settings [])).step = None));

  run "every self and mutual recursive entry charges native work" (fun () ->
      let ordinary = generate "" in
      check "ordinary output has no hook dependency" (not (contains (source ordinary) "Budget.Work.tick"));
      let candidate = generate "[targets.test.options]\nstep = [\"Budget\", \"Work\", \"tick\"]\n" in
      check "monitoring preserves the public interface"
        ((List.find (fun a -> a.Native.role = Interface) ordinary.artifacts).contents
         = (List.find (fun a -> a.Native.role = Interface) candidate.artifacts).contents);
      Native_client.ocaml ~support ~client:{|let make size =
  let rec loop value = function 0 -> value | size -> loop (Next value) (size - 1) in
  loop Stop size
let () =
  Budget.Work.reset 100;
  assert (wrapped (make 20) = make 20);
  assert (Budget.Work.calls () >= 21);
  Budget.Work.reset 100;
  assert (even (make 20) = Even);
  assert (Budget.Work.calls () = 21);
  Budget.Work.reset 3;
  (match wrapped (make 20) with _ -> assert false | exception Budget.Work.Exhausted -> ());
  Budget.Work.reset 3;
  (match even (make 20) with _ -> assert false | exception Budget.Work.Exhausted -> ());
  Budget.Work.reset 100;
  Budget.Work.cancel ();
  (match wrapped Stop with _ -> assert false | exception Budget.Work.Cancelled -> ())
|} candidate);

  run "optimized computed function constants retain their thunk interface" (fun () ->
      let roots = ["WorkHook.stored_lambda"; "WorkHook.stored_function"] in
      let ordinary = generate ~roots "" in
      let candidate = generate ~roots "[targets.test.options]\nstep = [\"Budget\", \"Work\", \"tick\"]\n" in
      check "polymorphic computed roots keep the same public interface"
        ((List.find (fun a -> a.Native.role = Interface) ordinary.artifacts).contents
         = (List.find (fun a -> a.Native.role = Interface) candidate.artifacts).contents);
      (* Neither constant reaches a recursive entry, so neither charges. *)
      Native_client.ocaml ~support ~client:{|let () =
  Budget.Work.reset 100;
  let identity = stored_lambda () in
  assert (identity 17 = 17);
  let identity = stored_function in
  assert (identity 17 = 17);
  assert (Budget.Work.calls () = 0)
|} candidate);

  run "same-ABI identity applications disappear while argument and callback work remains" (fun () ->
      (* Only the recursive copy charges: one entry for each of its 13 calls. *)
      let roots = ["WorkHook.pass"; "WorkHook.use_identity"; "WorkHook.use_identity_alias"; "WorkHook.use_computed_identity";
                   "WorkHook.use_callback_identity"; "WorkHook.identity_value"] in
      let candidate = generate ~roots "[targets.test.options]\nstep = [\"Budget\", \"Work\", \"tick\"]\n" in
      Native_client.ocaml ~support ~client:{|let make size =
  let rec loop value = function 0 -> value | size -> loop (Next value) (size - 1) in
  loop Stop size
let () =
  Budget.Work.reset 100;
  assert (use_identity Stop = Stop);
  assert (use_identity_alias Stop = Stop);
  let partial = pass in
  assert (partial Stop = Stop);
  assert (pass Stop = Stop);
  assert (identity_value Stop = Stop);
  assert (Budget.Work.calls () = 0);
  assert (use_computed_identity (make 12) = make 12);
  assert (Budget.Work.calls () = 13);
  let callbacks = ref 0 in
  Budget.Work.reset 0;
  assert (use_callback_identity (fun x -> incr callbacks; x) Stop = Stop);
  assert (!callbacks = 1 && Budget.Work.calls () = 0);
  let failure = Failure "identity callback fault" in
  (match use_callback_identity (fun _ -> raise failure) Stop with
   | _ -> assert false | exception error -> assert (error == failure));
  Budget.Work.reset 12;
  (match use_computed_identity (make 12) with
   | _ -> assert false | exception Budget.Work.Exhausted -> ());
  Budget.Work.reset 100;
  Budget.Work.cancel ();
  (match use_computed_identity (make 12) with
   | _ -> assert false | exception Budget.Work.Cancelled -> ())
|} candidate);

  run "a generated module cannot capture the external work hook" (fun () ->
      let candidate = generate
          ~placement:"[targets.test.symbols.\"WorkHook.wrapped\"]\nmodules = [\"Budget\"]\n"
          "[targets.test.options]\nstep = [\"Budget\", \"Work\", \"tick\"]\n" in
      check "the hook's external module is captured before generated declarations"
        (contains (source candidate) "module Root_budget = Budget"
         && contains (source candidate) "Root_budget.Work.tick ()");
      Native_client.ocaml ~support ~client:{|let () = assert (Budget.wrapped Stop = Stop)|} candidate);

  run "computed constants wait until a native request begins" (fun () ->
      let candidate = generate ~roots:["WorkHook.stored"; "WorkHook.use_stored"]
          "[targets.test.options]\nstep = [\"Budget\", \"Work\", \"tick\"]\n" in
      Native_client.ocaml ~support ~client:{|let () =
  assert (Budget.Work.calls () = 0);
  Budget.Work.reset 0;
  (match stored () with _ -> assert false | exception Budget.Work.Exhausted -> ());
  Budget.Work.reset 100;
  assert (stored () = Next Stop);
  assert (use_stored Stop = Next Stop)
|} candidate);

  run "array construction traversal and rerooting charge native work" (fun () ->
      let ordinary = Ocaml_array.implementation Ocaml_array.Persistent in
      check "ordinary array support has no hook dependency"
        (not (contains ordinary "Budget.") && not (contains ordinary "Solver_control."));
      let standalone = {Native.artifacts = [
          {path = "arrays.mli"; role = Interface; contents = Ocaml_array.interface Ocaml_array.Persistent};
          {path = "arrays.ml"; role = Source; contents = ordinary}];
        assumptions = []; notices = []; clones = []} in
      Native_client.ocaml ~client:{|module A = Persistent_array
let () =
  let a = A.of_list [1; 2; 3] in
  let b = A.set a 0 9 in
  assert (A.to_list b = [9; 2; 3]);
  assert (A.to_list a = [1; 2; 3]);
  assert (A.fold (fun total value -> ignore (A.get b 0); total + value) 0 a = 6)
|} standalone;
      let candidate = {Native.artifacts = [
          {path = "arrays.mli"; role = Interface; contents = Ocaml_array.interface Ocaml_array.Persistent};
          {path = "arrays.ml"; role = Source;
           contents = Ocaml_array.implementation ~step:"Budget.Work.tick" Ocaml_array.Persistent}];
        assumptions = []; notices = []; clones = []} in
      Native_client.ocaml ~support ~client:{|module A = Persistent_array
let stopped action =
  Budget.Work.reset 3;
  match action () with _ -> assert false | exception Budget.Work.Exhausted -> ()
let () =
  Budget.Work.reset 1000;
  let a = A.of_list [1; 2; 3; 4; 5] in
  let b = A.set a 0 9 in
  assert (A.to_list b = [9; 2; 3; 4; 5]);
  assert (A.to_list a = [1; 2; 3; 4; 5]);
  assert (A.fold (fun total value -> ignore (A.get b 0); total + value) 0 a = 15);
  stopped (fun () -> A.of_list [1; 2; 3; 4; 5]);
  stopped (fun () -> A.make 100 0);
  stopped (fun () -> A.to_list a);
  stopped (fun () -> A.fold ( + ) 0 a);
  Budget.Work.reset 1000;
  let rec extend array = function 0 -> array | n -> extend (A.push array n) (n - 1) in
  let latest = extend a 20 in
  stopped (fun () -> A.get a 0);
  Budget.Work.reset 1000;
  assert (A.get a 0 = Some 1);
  assert (A.length latest = 25);
  Budget.Work.cancel ();
  (match A.get a 0 with _ -> assert false | exception Budget.Work.Cancelled -> ())
|} candidate);
  finish ()
