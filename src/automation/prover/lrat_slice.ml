[@@@warning "+4"]

(** Dependency pruning only: the existing kernel replay remains authoritative. *)
module Engine = Graded_solvers.Smt_engine
module Engine_step = Engine.Logic.Propositional.CNF.Proof.LRAT
module Integers = Set.Make (Int)

type statistics = {
  scanned_steps : int;
  scanned_additions : int;
  replay_steps : int;
  retained_additions : int;
  retired_additions : int;
}

type 'a node = {
  step : 'a Engine_step.step;
  mutable live : bool;
  mutable needed : bool;
  mutable compact : int option;
  mutable last_use : int;
  mutable next_dead : int;
  mutable retired : bool;
}

let slice ~operation ~control ~input_clauses ~atoms ~allow_theory steps =
  if input_clauses < 0 || atoms < 0 then invalid_arg "Lrat_slice.slice: negative dimension";
  Search_control.observe control @@ fun () ->
  let refuse message = Refusal.refuse (operation ^ ": " ^ message) in
  let require condition message = if not condition then refuse message in
  let tick () = Search_control.step control in
  let scanned = ref 0 in
  let item = tick in
  let index value =
    tick ();
    match Graded_rational.natural_index value with
    | Some value when value >= 0 -> value
    | _ -> refuse "a certificate index is outside the machine range" in
  let nodes = Dynarray.create () and deleted_inputs = ref Integers.empty and root = ref 0 in
  let next () =
    let count = Dynarray.length nodes in
    require (count <= max_int - input_clauses) "the certificate exhausts the identifier range";
    input_clauses + count in
  let node identifier = Dynarray.get nodes (identifier - input_clauses) in
  let live identifier =
    if identifier < input_clauses then not (Integers.mem identifier !deleted_inputs)
    else (node identifier).live in
  let literals values = List.iter (function Engine.Positive value | Engine.Negative value ->
      item (); require (index value < atoms) "a certificate literal is outside the problem") values in
  let add step identifier values hints =
    let identifier = index identifier in
    require (identifier = next ()) "an addition has a nonconsecutive identifier";
    literals values;
    List.iter (fun hint ->
        item ();
        let identifier = index hint in
        require (identifier < next ()) "a hint names a forward or absent clause";
        require (live identifier) "a hint names a deleted clause") hints;
    Dynarray.add_last nodes {step; live = true; needed = false; compact = None;
                            last_use = -1; next_dead = -1; retired = false};
    root := identifier;
    List.is_empty values in
  let rec scan = function
    | [] -> refuse "the certificate contains no empty-clause derivation"
    | step :: rest ->
        tick (); incr scanned;
        let empty = match step with
          | Engine_step.Add (identifier, values, hints) -> add step identifier values hints
          | Engine_step.Lemma (identifier, values, _) ->
              require allow_theory "the propositional certificate contains a theory lemma";
              add step identifier values []
          | Engine_step.Delete identifiers ->
              List.iter (fun identifier ->
                  item ();
                  let identifier = index identifier in
                  require (identifier < next ()) "a deletion names a forward clause";
                  if identifier < input_clauses then deleted_inputs := Integers.add identifier !deleted_inputs
                  else (node identifier).live <- false) identifiers;
              false in
        if not empty then scan rest in
  scan steps;
  let pending = ref [] in
  let mark identifier =
    tick ();
    if identifier >= input_clauses then begin
      let at = identifier - input_clauses in
      let node = Dynarray.get nodes at in
      if not node.needed then begin node.needed <- true; pending := at :: !pending end
    end in
  mark !root;
  let rec dependencies () = match !pending with
    | [] -> ()
    | at :: rest ->
        pending := rest;
        (match (Dynarray.get nodes at).step with
         | Engine_step.Add (_, _, hints) -> List.iter (fun hint ->
               let identifier = index hint in
               if identifier >= input_clauses then begin
                 let dependency = node identifier in
                 dependency.last_use <- max dependency.last_use at
               end;
               mark identifier) hints
         | Engine_step.Lemma _ -> ()
         | Engine_step.Delete _ -> Internal_error.violated "a retained step is a deletion");
        dependencies () in
  dependencies ();
  (* Each retained nonfinal node is linked once into its final consumer's
     expiry bucket. The arrays/links are bounded by the scanned nodes,
     without a second copy of all hint edges. Original input IDs are untouched. *)
  let expires = Array.make (Dynarray.length nodes) (-1) in
  let retained = ref 0 in
  Dynarray.iteri (fun at node ->
      tick ();
      if node.needed then begin
        node.compact <- Some (input_clauses + !retained);
        incr retained;
        if node.last_use >= 0 && node.last_use < Dynarray.length nodes - 1 then begin
          node.next_dead <- expires.(node.last_use);
          expires.(node.last_use) <- at
        end
      end) nodes;
  let mapped identifier =
    let identifier = index identifier in
    if identifier < input_clauses then Some identifier else (node identifier).compact in
  let number identifier = tick (); Graded_rational.natural_of_small identifier in
  let hint identifier = match mapped identifier with
    | Some identifier -> number identifier
    | None -> Internal_error.violated "a hint names a step that was not retained" in
  let output = ref [] and replay_steps = ref 0 and retired = ref 0 in
  let emit step = output := step :: !output; incr replay_steps in
  let retire at =
    let rec collect at identifiers =
      if at < 0 then identifiers else begin
        tick ();
        let node = Dynarray.get nodes at in
        let identifier = match node.compact with
          | Some identifier -> number identifier
          | None -> Internal_error.violated "an expiring step was not retained" in
        node.retired <- true;
        incr retired;
        collect node.next_dead (identifier :: identifiers)
      end in
    let identifiers = collect expires.(at) [] in
    if not (List.is_empty identifiers) then emit (Engine_step.Delete identifiers) in
  let rec rebuild = function
    | [] -> Internal_error.violated "a slice is rebuilt from no steps"
    | step :: rest ->
        tick ();
        let empty = match step with
          | Engine_step.Add (identifier, values, hints) ->
              let at = index identifier - input_clauses in
              (match (Dynarray.get nodes at).compact with
               | None -> ()
               | Some mapped ->
                   emit (Engine_step.Add (number mapped, values, List.map hint hints));
                   if not (List.is_empty values) then retire at);
              List.is_empty values
          | Engine_step.Lemma (identifier, values, certificate) ->
              let at = index identifier - input_clauses in
              (match (Dynarray.get nodes at).compact with
               | None -> ()
               | Some mapped ->
                   emit (Engine_step.Lemma (number mapped, values, certificate));
                   if not (List.is_empty values) then retire at);
              List.is_empty values
          | Engine_step.Delete identifiers ->
              (* A clause retired after its last use is gone already. *)
              let identifiers = List.filter_map (fun identifier ->
                  let at = index identifier in
                  if at >= input_clauses && (node at).retired then None
                  else Option.map number (mapped identifier)) identifiers in
              if not (List.is_empty identifiers) then emit (Engine_step.Delete identifiers);
              false in
        if not empty then rebuild rest in
  rebuild steps;
  let result = List.rev_map (fun step -> tick (); step) !output in
  result, {scanned_steps = !scanned; scanned_additions = Dynarray.length nodes;
           replay_steps = !replay_steps; retained_additions = !retained; retired_additions = !retired}
