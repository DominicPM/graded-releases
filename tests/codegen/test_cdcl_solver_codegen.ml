(** The library's CDCL engine exported to OCaml with native naturals, lists,
    options and arrays, under a target that forbids copying an array and
    calls the work hook at every loop head. *)
open Check

module Client = struct
  open Graded_solvers.Smt_engine
  open Logic.Propositional.SAT.Problem
  open Logic.Propositional.SAT.Certify

  let n = Graded_rational.natural_of_small

  (* The DIMACS literal v or -v of the variable v - 1. *)
  let literal code = if code > 0 then Positive (n (code - 1)) else Negative (n (- code - 1))

  let problem variables clauses =
    {variable_count = n variables; clause_list = Stdlib.List.map (Stdlib.List.map literal) clauses}

  (* Pigeon p sits in hole h as variable p * holes + h + 1. *)
  let pigeonhole pigeons holes =
    let at p h = p * holes + h + 1 in
    Stdlib.List.init pigeons (fun p -> Stdlib.List.init holes (at p))
    @ Stdlib.List.concat (Stdlib.List.init holes (fun h -> Stdlib.List.concat (Stdlib.List.init pigeons (fun p ->
        Stdlib.List.init (pigeons - p - 1) (fun offset -> [- at p h; - at (p + offset + 1) h])))))

  (* Uniform random 3-SAT from a fixed linear congruential seed. *)
  let random_3sat variables count seed =
    let next bound =
      seed := Int64.add (Int64.mul !seed 6364136223846793005L) 1442695040888963407L;
      Int64.to_int (Int64.rem (Int64.shift_right_logical !seed 33) (Int64.of_int bound)) in
    Stdlib.List.init count (fun _ -> Stdlib.List.init 3 (fun _ ->
        let variable = next variables + 1 in if next 2 = 0 then variable else - variable))

  let satisfies model clauses =
    let model = Stdlib.Array.of_list model in
    Stdlib.List.for_all (Stdlib.List.exists (fun literal -> model.(abs literal - 1) = (literal > 0))) clauses

  let monitored f = Solver_control.unbudgeted f

  (* The bytes of a text and the text of bytes, and the program's answer to
     the bytes of a text: its status lines and its LRAT text. *)
  let bytes text = Data.Bytes.Basic.of_list (Stdlib.List.init (Stdlib.String.length text) (fun i ->
      n (Stdlib.Char.code text.[i])))

  let text bytes = Stdlib.String.of_seq (Stdlib.List.to_seq (Stdlib.List.map (fun code ->
      Stdlib.Char.chr (Graded_rational.natural_slot code)) (Data.Bytes.Basic.to_list bytes)))

  let answered input = monitored (fun () ->
      let status, proof = run (n 10_000_000) (bytes input) in
      text status, Stdlib.Option.map text proof)

  let refutes input proof = monitored (fun () -> check_refutation (bytes input) (bytes proof))

  (* Some (Some model) for Sat, Some None for Unsat and None for Unknown. *)
  let decide variables clauses = monitored (fun () ->
      match solve (n 10_000_000) (problem variables clauses) with
      | Sat model -> Some (Some model)
      | Unsat _ -> Some None
      | Unknown -> None)

  let read text = monitored (fun () -> match Logic.Propositional.CNF.DIMACS.read (bytes text) with
      | Inr d -> Some (Logic.Propositional.SAT.Program.problem_of d).clause_list
      | Inl _ -> None)

  let models text = monitored (fun () -> match solve_bytes (n 10_000_000) (bytes text) with
      | Inr (Sat model) -> Some model
      | Inr (Unsat _ | Unknown) | Inl _ -> None)
end

let timed name f =
  let start = Sys.time () in
  f ();
  Printf.printf "%s: %.3f s of processor time\n%!" name (Sys.time () -. start)

let () =
  run "the CDCL program answers the bytes of a DIMACS file" (fun () ->
      let satisfiable = "c two clauses\np cnf 2 2\n1 -2 0\n2 0\n" in
      check "a satisfiable input is answered with its model" (Client.answered satisfiable = ("s SATISFIABLE\nv 1 2 0\n", None));
      let contradiction = "p cnf 1 2\n1 0\n-1 0\n" in
      (match Client.answered contradiction with
       | "s UNSATISFIABLE\n", Some proof ->
           check "the emitted LRAT bytes replay" (Client.refutes contradiction proof);
           check "replay uses the original clauses" (not (Client.refutes "p cnf 1 2\n1 0\n1 0\n" proof));
           check "one unit alone cannot justify the empty clause"
             (not (Client.refutes contradiction "3 0 1 0\n"))
       | _ -> failwith "expected an LRAT refutation");
      check "a missing header is reported" (Client.answered "c x\n  1 0\n" = ("c no header at line 2, column 3\ns UNKNOWN\n", None));
      check "a wrong clause count is reported" (Client.answered "p cnf 1 2\n1 0\n" =
        ("c 1 clauses read, not the number that the header declares\ns UNKNOWN\n", None));
      check "the reader gives the problem of a DIMACS file"
        (Client.read satisfiable = Some (List.map (List.map Client.literal) [[1; -2]; [2]]));
      check "solve_bytes finds the model of a satisfiable input" (Client.models satisfiable = Some [true; true]));
  run "the CDCL engine runs natively in OCaml, updating its arrays in place" (fun () ->
      check "pigeonhole 3 into 2 is unsatisfiable" (Client.decide 6 (Client.pigeonhole 3 2) = Some None);
      check "the empty problem is satisfiable" (Client.decide 0 [] = Some (Some []));
      check "an empty clause is unsatisfiable" (Client.decide 1 [[1]; []] = Some None);
      let small = [[1; -2]; [2; 3]; [-1; -3]; [-2; 3; 4]] in
      check "a small satisfiable instance has a model" (match Client.decide 4 small with
        | Some (Some model) -> List.length model = 4 && Client.satisfies model small
        | _ -> false);
      timed "pigeonhole 6 into 5" (fun () ->
          check "pigeonhole 6 into 5 is unsatisfiable" (Client.decide 30 (Client.pigeonhole 6 5) = Some None));
      let instance = Client.random_3sat 50 210 (ref 2026L) in
      timed "random 3-SAT, 50 variables, 210 clauses" (fun () ->
          check "random 3-SAT is answered, any model satisfying it" (match Client.decide 50 instance with
            | Some (Some model) -> Client.satisfies model instance
            | Some None -> true
            | None -> false)));
  finish ()
