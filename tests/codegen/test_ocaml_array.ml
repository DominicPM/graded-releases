(** Allocation failure while appending grows the slots must preserve all
    persistent versions; a linear array is the one updated in place. *)
open Graded_codegen
open Check

(* The support modules' only allocation of slots is [Array.make], which
   the shim fails once armed. *)
let support = ["fault", {|type point = Growth
val arm : point -> unit
val armed : unit -> bool
val fail_after : int -> exn -> unit
val ticks : unit -> int
val set_hook : (unit -> unit) -> unit
module Array : sig
  val length : 'a array -> int
  val get : 'a array -> int -> 'a
  val set : 'a array -> int -> 'a -> unit
  val unsafe_get : 'a array -> int -> 'a
  val unsafe_set : 'a array -> int -> 'a -> unit
  val make : int -> 'a -> 'a array
  val init : int -> (int -> 'a) -> 'a array
  val of_list : 'a list -> 'a array
  val sub : 'a array -> int -> int -> 'a array
  val blit : 'a array -> int -> 'a array -> int -> int -> unit
  val fold_left : ('a -> 'b -> 'a) -> 'a -> 'b array -> 'a
end
val tick : unit -> unit
|}, {|type point = Growth
let pending = ref None
let arm point = pending := Some point
let armed () = Option.is_some !pending
let fail point =
  if !pending = Some point then begin
    pending := None;
    raise Out_of_memory
  end
module Array = struct
  include Stdlib.Array
  let make size entry = fail Growth; make size entry
end
let countdown = ref None
let count = ref 0
let hook = ref (fun () -> ())
let set_hook callback = hook := callback
let ticks () = !count
let fail_after steps error = countdown := Some (steps, error)
let tick () =
  incr count;
  match !countdown with
  | None -> !hook ()
  | Some (1, error) -> countdown := None; raise error
  | Some (steps, error) -> countdown := Some (steps - 1, error)
|}]

let client = {|module A = Persistent_array
let fails point operation =
  Fault.arm point;
  match operation () with
  | _ -> failwith "expected injected allocation failure"
  | exception Out_of_memory -> ()
let same version values = assert (A.to_list version = values)
let () =
  (* A list's slots are exactly its entries, so appending grows them. *)
  let original = A.of_list [1; 2; 3] in
  fails Fault.Growth (fun () -> A.push original 4);
  same original [1; 2; 3];
  let extended = A.push original 4 in
  same extended [1; 2; 3; 4];
  same original [1; 2; 3];
  (* Rerooting through an append restores a length the shared slots have
     held before, so going back and forth allocates no slots. *)
  Fault.arm Fault.Growth;
  same extended [1; 2; 3; 4];
  same original [1; 2; 3];
  assert (A.get extended 3 = Some 4 && A.length original = 3);
  assert (Fault.armed ());
  fails Fault.Growth (fun () -> A.push (A.push (A.push (A.push (A.push extended 5) 6) 7) 8) 9);
  same extended [1; 2; 3; 4];
  same original [1; 2; 3];
  let replaced = A.set original 1 9 in
  same replaced [1; 9; 3];
  same original [1; 2; 3];
  same replaced [1; 9; 3];
  same extended [1; 2; 3; 4];
  (* Exercise reversals through a mixed chain, including callback rerooting. *)
  let latest = A.push (A.set (A.push replaced 5) 0 7) 6 in
  assert (A.fold (fun sum value -> same original [1; 2; 3]; sum + value)
      0 latest = 30);
  same latest [7; 9; 3; 5; 6];
  same replaced [1; 9; 3];
  same extended [1; 2; 3; 4];
  same original [1; 2; 3];
  (* Storing a block over immediates, and floats from the empty array on,
     leave every version's entries as they were. *)
  let blank = A.of_list [None; None] in
  let filled = A.set blank 0 (Some 1) in
  assert (A.to_list filled = [Some 1; None] && A.to_list blank = [None; None]);
  let grown = A.push filled (Some 2) in
  assert (A.to_list blank = [None; None] && A.to_list grown = [Some 1; None; Some 2]);
  let floats = A.push (A.push (A.of_list []) 1.5) 2.5 in
  let halved = A.set floats 0 0.5 in
  assert (A.to_list floats = [1.5; 2.5] && A.to_list halved = [0.5; 2.5]);
  assert (A.fold ( +. ) 0. floats = 4. && A.get halved 1 = Some 2.5);
  assert (A.get floats (-1) = None && A.set floats (-1) 0. == floats);
  (* Rerooting back past an append clears the slot, and the spare slots that
     growing made hold nothing: once the longer version is dropped, its
     appended value is unreachable. *)
  let base = A.of_list [ref 0] in
  let appended = Weak.create 1 in
  let[@inline never] append_and_return () =
    let extra = ref 1 in
    Weak.set appended 0 (Some extra);
    let longer = A.push base extra in
    assert (A.length longer = 2);
    assert (A.length base = 1) in
  append_and_return ();
  Gc.full_major ();
  assert (Weak.get appended 0 = None);
  assert (A.to_list base = [ref 0])
|}

(* The persistent interface, with the owned operations that only generated
   code uses, for a test to call them. *)
let owned_interface =
  let interface = Ocaml_array.interface Ocaml_array.Persistent in
  String.sub interface 0 (String.length interface - String.length "end") ^ {|
  val owned_of_list : 'a list -> 'a t
  val owned_make : int -> 'a -> 'a t
  val owned_set : 'a t -> int -> 'a -> 'a t
  val owned_push : 'a t -> 'a -> 'a t
  val owning : (unit -> 'b) -> 'b
end|}

let candidate ?step ?reads ?owned ?(representation = Ocaml_array.Persistent) () =
  let implementation = Ocaml_array.implementation ?step ?reads ?owned representation in
  (* The owned operations are the generated code's own, which a test
     exposes. *)
  let interface = match owned with
    | None -> Ocaml_array.interface representation
    | Some _ -> owned_interface in
  {Native.artifacts = [
      {path = "arrays.mli"; role = Interface; contents = interface};
      {path = "arrays.ml"; role = Source;
        contents = "module Array = Fault.Array\n" ^ implementation}];
    assumptions = []; notices = []; clones = []}

let fold_client = {|module A = Persistent_array
let () =
  let older = A.of_list [1; 2; 3] in
  let version = A.push (A.set older 1 7) 4 in
  let before = Fault.ticks () in
  let result = A.fold (fun values value -> value :: values) [] version in
  assert (result = [4; 3; 7; 1]);
  (* The current version is reached without a poll, then each entry is
     polled once while copied and once while combined. *)
  assert (Fault.ticks () - before = 8);
  let callbacks = ref 0 in
  let sentinel = Failure "snapshot observation fault" in
  Fault.fail_after 3 sentinel;
  (match A.fold (fun sum value -> incr callbacks; sum + value) 0 version with
   | _ -> failwith "expected snapshot cancellation"
   | exception error -> assert (error == sentinel));
  assert (!callbacks = 0);
  assert (A.to_list older = [1; 2; 3]);
  assert (A.to_list version = [1; 7; 3; 4]);
  let error = Failure "combiner failure" in
  (match A.fold (fun _ _ -> ignore (A.get older 0); raise error) 0 version with
   | _ -> failwith "expected combiner failure"
   | exception caught -> assert (caught == error));
  assert (A.fold (fun sum value ->
      assert (A.to_list older = [1; 2; 3]);
      ignore (A.set older 0 99); sum + value) 0 version = 15);
  assert (A.to_list version = [1; 7; 3; 4]);
  (* The copy is necessary for callback rerooting, but needs only one exact
     backing allocation, rather than a growing array with spare capacity. *)
  let size = 4096 in
  let large = A.make size 1 in
  let before = Gc.allocated_bytes () in
  let total = A.fold ( + ) 0 large in
  let allocated = Gc.allocated_bytes () -. before in
  assert (total = size);
  assert (allocated < float_of_int (size * (Sys.word_size / 8) * 3 / 2 + 4096));
  assert (A.fold ( + ) 5 (A.of_list []) = 5)
|}

let observer_client = {|module A = Persistent_array
let () =
  let older = A.of_list [1; 2; 3] in
  let current = A.push (A.set older 1 7) 4 in
  let active = ref false in
  Fault.set_hook (fun () ->
      if not !active then begin
        active := true;
        match A.get older 0 with
        | value -> active := false; assert (value = Some 1)
        | exception error -> active := false; raise error
      end);
  assert (A.to_list current = [1; 7; 3; 4]);
  assert (A.fold ( + ) 0 current = 15);
  assert (A.to_list older = [1; 2; 3]);
  Fault.set_hook (fun () -> ());
  (* Ordinary traversal polls once for each difference it descends and once
     per entry: here two differences lead back from the older version. *)
  let before = Fault.ticks () in
  assert (A.to_list current = [1; 7; 3; 4]);
  assert (Fault.ticks () - before = 6);
  let before = Fault.ticks () in
  assert (A.to_list current = [1; 7; 3; 4]);
  assert (Fault.ticks () - before = 4);
  (* A descendant's hook reroots the suspended ancestor itself, invalidating
     links captured before the callback. Exercise set, push and pop paths. *)
  let final = A.push (A.set current 0 9) 5 in
  let versions = [older, [1; 2; 3]; current, [1; 7; 3; 4]; final, [9; 7; 3; 4; 5]] in
  List.iter (fun (target, expected) ->
      ignore (A.to_list (if target == final then older else final));
      let calls = ref 0 and active = ref false in
      Fault.set_hook (fun () ->
          incr calls;
          if !calls = 2 && not !active then begin
            active := true;
            match A.get target 0 with
            | _ -> active := false
            | exception error -> active := false; raise error
          end);
      assert (A.to_list target = expected);
      Fault.set_hook (fun () -> ());
      List.iter (fun (version, values) -> assert (A.to_list version = values)) versions) versions;
  let oldest = A.of_list [0] in
  let latest = ref oldest in
  for value = 1 to 200 do latest := A.set !latest 0 value done;
  let calls = ref 0 in
  Fault.set_hook (fun () -> incr calls; if !calls = 3 then raise Sys.Break);
  (match A.to_list oldest with
   | _ -> failwith "a long restoration bypassed cancellation"
   | exception error -> assert (error == Sys.Break));
  Fault.set_hook (fun () -> ());
  assert (!calls = 3);
  assert (A.to_list oldest = [0]);
  assert (A.to_list !latest = [200]);
  let calls = ref 0 in
  Fault.set_hook (fun () ->
      incr calls;
      if !calls = 2 then begin
        ignore (A.get oldest 0);
        raise Sys.Break
      end);
  (match A.to_list oldest with
   | _ -> failwith "a reentrant restoration bypassed cancellation"
   | exception error -> assert (error == Sys.Break));
  Fault.set_hook (fun () -> ());
  assert (A.to_list oldest = [0]);
  assert (A.to_list !latest = [200])
|}

(* A root's call owns the arrays built and claimed for it until it returns
   or raises, and not while a root entered within it runs. *)
let owned_client = {|module A = Persistent_array
let same version values = assert (A.to_list version = values)
let () =
  (* Outside any call an owned build keeps every version. *)
  let a = A.owned_of_list [1; 2; 3] in
  let b = A.owned_set a 0 9 in
  assert (b != a);
  same a [1; 2; 3];
  same b [9; 2; 3];
  let kept = A.of_list [1; 2; 3] in
  let built, claimed = A.owning (fun () ->
      let c = A.owned_make 2 0 in
      let d = A.set c 1 5 in
      assert (d == c);
      same d [0; 5];
      (* An array the call does not own is claimed by a copy at its first
         update, and updated in place afterwards. *)
      let e = A.owned_set kept 0 7 in
      assert (e != kept);
      same kept [1; 2; 3];
      let f = A.owned_push (A.owned_set e 1 8) 4 in
      assert (f == e);
      same f [7; 8; 3; 4];
      (* An update beyond the end changes nothing. *)
      assert (A.owned_set f 9 0 == f && A.set f 9 0 == f);
      let g = A.owned_set kept 5 0 in
      assert (g == kept);
      (* Appending grows an owned array in place, and a failed growth
         leaves it as it was. *)
      let full = A.owned_of_list [7; 8; 3; 4] in
      Fault.arm Fault.Growth;
      (match A.push full 5 with
       | _ -> failwith "expected injected allocation failure"
       | exception Out_of_memory -> ());
      same full [7; 8; 3; 4];
      assert (A.push full 5 == full);
      same full [7; 8; 3; 4; 5];
      d, f) in
  (* The caller's arrays keep every version. *)
  let h = A.set claimed 0 0 in
  assert (h != claimed);
  same claimed [7; 8; 3; 4];
  same h [0; 8; 3; 4];
  let i = A.owned_set built 0 1 in
  assert (i != built);
  same built [0; 5];
  same i [1; 5];
  (* A root entered within a call suspends it while it runs. *)
  A.owning (fun () ->
      let x = A.owned_of_list [1] in
      let y = A.owning (fun () ->
          let z = A.owned_of_list [5] in
          assert (A.set z 0 6 == z);
          A.owned_set x 0 2) in
      assert (y != x);
      same x [1];
      same y [2];
      let w = A.owned_push (A.owned_of_list [0]) 1 in
      assert (A.set w 0 3 == w);
      same w [3; 1]);
  (* An exception ends the call, which owns nothing afterwards. *)
  let escaped = ref None in
  (match A.owning (fun () ->
       let x = A.owned_of_list [1] in
       escaped := Some x;
       failwith "stop") with
   | _ -> failwith "expected the call's exception"
   | exception Failure _ -> ());
  let x = Option.get !escaped in
  let y = A.set x 0 2 in
  assert (y != x);
  same x [1];
  same y [2]
|}

(* Claiming an array polls once for each entry it copies; updating an
   owned array polls nothing. *)
let owned_poll_client = {|module A = Persistent_array
let () =
  let kept = A.of_list [1; 2; 3] in
  let before = Fault.ticks () in
  A.owning (fun () ->
      let claimed = A.owned_set kept 0 7 in
      assert (Fault.ticks () - before = 3);
      ignore (A.owned_push (A.set claimed 1 8) 4);
      assert (Fault.ticks () - before = 3));
  assert (A.to_list kept = [1; 2; 3])
|}

(* Updates return the array they change; each entry visited is one poll. *)
let linear_client = {|module A = Linear_array
let () =
  let a = A.of_list [1; 2; 3] in
  let b = A.set a 1 9 in
  assert (b == a && A.to_list b = [1; 9; 3]);
  assert (A.set b 3 0 == b && A.to_list b = [1; 9; 3]);
  let c = A.push b 4 in
  assert (c == b && A.length c = 4 && A.get c 3 = Some 4 && A.get c 4 = None);
  let before = Fault.ticks () in
  assert (A.fold (fun values value -> value :: values) [] c = [4; 3; 9; 1]);
  assert (Fault.ticks () - before = 4);
  let before = Fault.ticks () in
  assert (A.to_list (A.make 3 0) = [0; 0; 0]);
  assert (Fault.ticks () - before = 6);
  let before = Fault.ticks () in
  let d = A.copy c in
  assert (Fault.ticks () - before = 4);
  assert (d != c && A.to_list (A.set d 0 5) = [5; 9; 3; 4] && A.to_list c = [1; 9; 3; 4]);
  (* An index outside the entries reads nothing and updates nothing, beyond
     the end of the slots that appending has made as well as before them. *)
  assert (A.get c (-1) = None && A.set c (-1) 0 == c && A.to_list c = [1; 9; 3; 4]);
  let grown = A.push (A.push (A.of_list []) 1) 2 in
  assert (A.get grown 2 = None && A.get grown 7 = None && A.to_list (A.set grown 7 0) = [1; 2]);
  let long = ref (A.of_list []) in
  for value = 1 to 100 do long := A.push !long value done;
  assert (A.length !long = 100 && A.get !long 99 = Some 100 && A.fold ( + ) 0 !long = 5050);
  (match A.make (-1) 0 with _ -> assert false | exception Invalid_argument _ -> ())
|}

let () =
  run "generated persistent arrays preserve versions after backing-store failure" (fun () ->
      Native_client.ocaml ~support ~client (candidate ()));
  run "polled persistent arrays preserve versions after backing-store failure" (fun () ->
      Native_client.ocaml ~support ~client (candidate ~step:"Fault.tick" ()));
  run "polled array folds use one exact snapshot and preserve callback isolation" (fun () ->
      Native_client.ocaml ~support ~client:fold_client (candidate ~step:"Fault.tick" ()));
  run "monitored array observations may read older persistent versions" (fun () ->
      Native_client.ocaml ~support ~client:observer_client (candidate ~step:"Fault.tick" ()));
  run "a root's call updates the arrays it owns in place and keeps its caller's" (fun () ->
      Native_client.ocaml ~support ~client:owned_client (candidate ~owned:Ocaml_array.owned_items ()));
  run "polled owned arrays poll for each entry they claim and none they update" (fun () ->
      Native_client.ocaml ~support ~client:owned_client (candidate ~step:"Fault.tick" ~owned:Ocaml_array.owned_items ());
      Native_client.ocaml ~support ~client:owned_poll_client (candidate ~step:"Fault.tick" ~owned:Ocaml_array.owned_items ()));
  run "persistent arrays without owned operations are as before" (fun () ->
      check "no owned version" (not (contains (Ocaml_array.implementation ~step:"Fault.tick" Ocaml_array.Persistent) "Owned")));
  run "linear arrays update in place and poll once for each entry" (fun () ->
      Native_client.ocaml ~support ~client:linear_client
        (candidate ~step:"Fault.tick" ~representation:Ocaml_array.Linear ()));
  run "only the generated code takes a linear entry without testing it again" (fun () ->
      let interface = Ocaml_array.interface Ocaml_array.Linear
      and implementation = Ocaml_array.implementation ~reads:true Ocaml_array.Linear in
      let contains text part =
        let rec at index = index + String.length part <= String.length text
          && (String.sub text index (String.length part) = part || at (index + 1)) in at 0 in
      check "the implementation provides the tested read" (contains implementation "val within"
          && contains implementation "Array.unsafe_get entries.slots index");
      check "the interface provides neither half of it"
        (not (contains interface "val within") && not (contains interface "val entry"));
      Native_client.ocaml ~support ~client:linear_client
        (candidate ~step:"Fault.tick" ~reads:true ~representation:Ocaml_array.Linear ()));
  finish ()
