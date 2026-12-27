(* The scope counting of generated solvers relies on [%dls_get], the
   primitive [Domain.DLS] itself reads and which the standard library does not
   document: a step counts in a scope only when the entry's owner is the
   calling domain's own local-state array. These tests keep that contract: a
   runtime that changes the primitive, or the way a domain's state grows,
   fails here before a solver counts a step in the wrong scope. *)

let counting ?note action =
  let charged = ref 0 in
  let result = Solver_control.with_charge ?note ~charge:(fun steps -> charged := !charged + steps) action in
  result, !charged

(* A domain's local-state array is stable between reads, so that an entry
   published by one step is recognised by the next. *)
let () =
  assert (Solver_control.domain_state () == Solver_control.domain_state ())

(* Distinct live domains have distinct arrays, which is what keeps a domain
   from counting in another's scope. *)
let () =
  let ready = Atomic.make 0 and release = Atomic.make false in
  let held () =
    Atomic.incr ready;
    while not (Atomic.get release) do Domain.cpu_relax () done;
    Solver_control.domain_state () in
  let other = Domain.spawn held in
  while Atomic.get ready = 0 do Domain.cpu_relax () done;
  let mine = Solver_control.domain_state () in
  Atomic.set release true;
  assert (Domain.join other != mine)

(* Every step is charged exactly once, in whole batches and a remainder at
   exit, and a step outside any scope is refused rather than run unbounded. *)
let () =
  (match Solver_control.step () with
   | () -> assert false
   | exception Invalid_argument _ -> ());
  let (), charged = counting (fun () -> for _ = 1 to 1000 do Solver_control.step () done) in
  assert (charged = 1000);
  let (), charged = counting (fun () -> Solver_control.charge 7; Solver_control.charge 0) in
  assert (charged = 7);
  (match Solver_control.charge (-1) with () -> assert false | exception Invalid_argument _ -> ())

(* A domain whose local state grows while a scope is installed replaces its
   array: the scope's entry is then no longer its own, and the step finds the
   scope through [Domain.DLS] and publishes a fresh entry. Counting continues
   without loss or double charging. Flambda takes the primitive to read no
   mutable state, so it may move a read to its only use: the array before
   the growth is held opaquely, where it is read. *)
let () =
  let (), charged = counting (fun () ->
      for _ = 1 to 100 do Solver_control.step () done;
      let before = Sys.opaque_identity (Solver_control.domain_state ()) in
      let keys = List.init 200 (fun _ -> Domain.DLS.new_key (fun () -> ref 0)) in
      List.iter (fun key -> incr (Domain.DLS.get key)) keys;
      assert (Solver_control.domain_state () != before);
      for _ = 1 to 100 do Solver_control.step () done) in
  assert (charged = 200)

(* Domains count in their own scopes: a step in a domain spawned inside a
   scope is not the caller's, and the spawned domain's own scope charges its
   own hook only. *)
let () =
  let (), charged = counting (fun () ->
      Solver_control.step ();
      let inner = Domain.spawn (fun () ->
          (match Solver_control.step () with () -> assert false | exception Invalid_argument _ -> ());
          snd (counting (fun () -> for _ = 1 to 50 do Solver_control.step () done))) in
      assert (Domain.join inner = 50);
      Solver_control.step ()) in
  assert (charged = 2)

(* A nested scope charges its own hook and its caller's, and the caller's
   scope is in force again afterwards, including after a fault. *)
let () =
  let outer_notes = ref [] and inner_notes = ref [] in
  let (), outer = counting ~note:(fun text -> outer_notes := text :: !outer_notes) (fun () ->
      Solver_control.step ();
      let (), inner = counting ~note:(fun text -> inner_notes := text :: !inner_notes) (fun () ->
          for _ = 1 to 10 do Solver_control.step () done; Solver_control.note "inner") in
      assert (inner = 10);
      let fault = Failure "inside" in
      (match counting (fun () -> Solver_control.step (); raise fault) with
       | _ -> assert false
       | exception actual -> assert (actual == fault));
      Solver_control.step ()) in
  assert (outer = 13);
  assert (!inner_notes = ["inner"] && !outer_notes = ["inner"])
