type engine =
  | Simplifier
  | Reasoner
  | Tableau
  | Intuitionistic_search
  | Superposition
  | Backchaining
  | Linear_arithmetic
  | Omega_test
  | Ring_normaliser
  | Field_normaliser
  | Boolean_ring
  | Numeral_evaluation
  | Computation
  | Certified_search
  | Native_search
  | Smt_engine
  | Sat_engine
  | Bitvector_compilation
  | Separation
  | Weakest_precondition

let engines = [
  Simplifier; Reasoner; Tableau; Intuitionistic_search; Superposition; Backchaining; Linear_arithmetic; Omega_test;
  Ring_normaliser; Field_normaliser; Boolean_ring; Numeral_evaluation; Computation; Certified_search; Native_search;
  Smt_engine; Sat_engine; Bitvector_compilation; Separation; Weakest_precondition ]

let engine_name = function
  | Simplifier -> "simplifier"
  | Reasoner -> "reasoner"
  | Tableau -> "tableau"
  | Intuitionistic_search -> "intuitionistic_search"
  | Superposition -> "superposition"
  | Backchaining -> "backchaining"
  | Linear_arithmetic -> "linear_arithmetic"
  | Omega_test -> "omega_test"
  | Ring_normaliser -> "ring_normaliser"
  | Field_normaliser -> "field_normaliser"
  | Boolean_ring -> "boolean_ring"
  | Numeral_evaluation -> "numeral_evaluation"
  | Computation -> "computation"
  | Certified_search -> "certified_search"
  | Native_search -> "native_search"
  | Smt_engine -> "smt_engine"
  | Sat_engine -> "sat_engine"
  | Bitvector_compilation -> "bitvector_compilation"
  | Separation -> "separation"
  | Weakest_precondition -> "weakest_precondition"

let bit = function
  | Simplifier -> 0
  | Reasoner -> 1
  | Tableau -> 2
  | Intuitionistic_search -> 3
  | Superposition -> 4
  | Backchaining -> 5
  | Linear_arithmetic -> 6
  | Omega_test -> 7
  | Ring_normaliser -> 8
  | Field_normaliser -> 9
  | Boolean_ring -> 10
  | Numeral_evaluation -> 11
  | Computation -> 12
  | Certified_search -> 13
  | Native_search -> 14
  | Smt_engine -> 15
  | Sat_engine -> 16
  | Bitvector_compilation -> 17
  | Separation -> 18
  | Weakest_precondition -> 19

(* An engine can be entered for every subterm a method rewrites, so its
   note is a bit set; methods are far fewer, and named freely. *)
type recording = { mutable entered : int; names : (string, unit) Hashtbl.t }

let key : recording option Domain.DLS.key = Domain.DLS.new_key (fun () -> None)

let note_engine engine = match Domain.DLS.get key with
  | Some recording -> recording.entered <- recording.entered lor (1 lsl bit engine)
  | None -> ()

let note name = match Domain.DLS.get key with
  | Some recording -> Hashtbl.replace recording.names name ()
  | None -> ()

let note_all names = match Domain.DLS.get key with
  | Some recording -> List.iter (fun name -> Hashtbl.replace recording.names name ()) names
  | None -> ()

let recording action =
  let previous = Domain.DLS.get key in
  let current = { entered = 0; names = Hashtbl.create 8 } in
  Domain.DLS.set key (Some current);
  (* What the enclosing recording sees includes what this one saw, even of
     an action that fails. *)
  let close () =
    Domain.DLS.set key previous;
    Option.iter (fun outer ->
        outer.entered <- outer.entered lor current.entered;
        Hashtbl.iter (fun name () -> Hashtbl.replace outer.names name ()) current.names) previous in
  let value = Control_exception.cleanup_first ~finally:close action in
  let entered = List.filter_map (fun engine ->
      if current.entered land (1 lsl bit engine) <> 0 then Some (engine_name engine) else None) engines in
  let names = Hashtbl.fold (fun name () names -> name :: names) current.names entered in
  value, List.sort_uniq String.compare names
