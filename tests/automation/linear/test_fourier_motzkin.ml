(* Fourier–Motzkin elimination against exhaustive enumeration: a system it
   refutes has no integer point in its box, a system with one is never
   refuted, and refutations need no bound on the size of coefficients. *)

open Graded
open Check
module FM = Fourier_motzkin
module Z = Big_integer
module F = Linear_form

let bound = 3

(* [Σ a x + constant ≥ 0], from machine integers. *)
let at_least terms constant =
  { F.form = F.make (List.map (fun (v, a) -> (F.Variable.of_int v, Z.of_int a)) terms) (Z.of_int constant);
    strict = false }

(* [-bound ≤ x ≤ bound] for each of the variables, so every solution lies in
   the box enumerated below. *)
let box variables =
  List.concat_map (fun v -> [ at_least [ (v, 1) ] bound; at_least [ (v, -1) ] bound ]) (List.init variables Fun.id)

let holds point (c : F.constraint_) =
  let value = List.fold_left (fun sum (v, a) -> sum + (a * point.(F.Variable.to_int v)))
      (Option.get (Z.to_int c.form.constant))
      (List.map (fun (v, a) -> (v, Option.get (Z.to_int a))) c.form.terms) in
  if c.strict then value > 0 else value >= 0

let rec points variables =
  if variables = 0 then [ [] ]
  else List.concat_map (fun rest -> List.init (2 * bound + 1) (fun i -> (i - bound) :: rest)) (points (variables - 1))

let solvable variables constraints =
  List.exists (fun point -> List.for_all (holds (Array.of_list point)) constraints) (points variables)

let random_constraint state variables =
  at_least (List.init variables (fun v -> (v, Random.State.int state 7 - 3))) (Random.State.int state 11 - 5)

let refute ~integer constraints = FM.refute ~step:ignore ~integer constraints

let () =
  run "disjoint sparse merges obey work and callback limits" (fun () ->
      let left = F.make (List.init 100 (fun at -> F.Variable.of_int at, Z.one)) Z.zero
      and right = F.make [F.Variable.of_int 100, Z.one] Z.zero in
      (match Work_budget.with_limit ~steps:8 ~poll:ignore (fun () -> F.add left right) with
       | _ -> check "a disjoint prefix is not uncharged work" false
       | exception Work_budget.Exhausted -> ());
      let fault = Failure "sparse merge callback" in
      (match Work_budget.with_limit ~steps:1000 ~poll:(fun () -> raise fault) (fun () -> F.add left right) with
       | _ -> check "a merge callback fault must propagate" false
       | exception actual -> check "the original callback exception survives" (actual == fault));
      check "failed merges leave both input forms intact"
        (List.length left.terms = 100 && List.length right.terms = 1);
      check "capacity is reusable after failure" (List.length (F.add left right).terms = 101));
  run "deep sparse merges preserve ordered terms without stack growth" (fun () ->
      let count = 200000 in
      let left = F.make (List.init count (fun at -> F.Variable.of_int at, Z.one)) Z.zero
      and right = F.make [F.Variable.of_int count, Z.one] Z.one in
      let result = F.add left right in
      check "the full disjoint prefix survives" (List.length result.terms = count + 1);
      List.iteri (fun at (variable, coefficient) ->
          if F.Variable.to_int variable <> at || not (Z.is_one coefficient) then
            failwith "deep merge changed a term") result.terms;
      check "the constants are still added" (Z.is_one result.constant));
  run "sparse merges agree with independent term collection" (fun () ->
      let state = random_state [|20261105; 31|] in
      let form () = F.make (List.init 30 (fun _ ->
          F.Variable.of_int (Random.State.int state 20), Z.of_int (Random.State.int state 11 - 5)))
          (Z.of_int (Random.State.int state 11 - 5)) in
      for _ = 1 to 500 do
        let left = form () and right = form () in
        let expected = F.make (left.terms @ right.terms) (Z.add left.constant right.constant) in
        check "merging preserves cancellation and normal form" (F.equal (F.add left right) expected)
      done);
  run "every refutation is sound and every solvable system stands" (fun () ->
      let state = random_state [| 20261011 |] in
      for trial = 1 to 400 do
        let variables = 1 + Random.State.int state 3 in
        let constraints = box variables @ List.init (1 + Random.State.int state 4) (fun _ -> random_constraint state variables) in
        let point = solvable variables constraints in
        List.iter (fun integer ->
            match refute ~integer constraints with
            | FM.Refuted _ when point ->
                check (Printf.sprintf "trial %d: a system with an integer point is refuted (integer %b)" trial integer) false
            | FM.Gave_up reason ->
                check (Printf.sprintf "trial %d: a small system gives up: %s" trial reason) false
            | FM.Refuted _ | FM.Exhausted -> ()) [ false; true ];
        (* Over the rationals the elimination is complete, and a rational
           point of a box system with integer data that has an integer point
           is never refuted; conversely a refuted system has no point. *)
        match refute ~integer:false constraints with
        | FM.Exhausted | FM.Gave_up _ -> ()
        | FM.Refuted _ -> check (Printf.sprintf "trial %d: a refuted system has no point" trial) (not point)
      done);
  run "refutations need no bound on the coefficients" (fun () ->
      List.iter (fun (name, k) ->
          (* k ⋅ x ≥ 1 and k ⋅ x ≤ 0 contradict each other, whatever k is. *)
          let constraints = [
            { F.form = F.make [ (F.Variable.of_int 0, k) ] (Z.of_int (-1)); strict = false };
            { F.form = F.make [ (F.Variable.of_int 0, Z.neg k) ] Z.zero; strict = false } ] in
          List.iter (fun integer ->
              check (Printf.sprintf "%s is refuted (integer %b)" name integer)
                (match refute ~integer constraints with FM.Refuted _ -> true | FM.Exhausted | FM.Gave_up _ -> false))
            [ false; true ])
        [ "2^40", Z.of_int (1 lsl 40); "2^40 + 1", Z.of_int ((1 lsl 40) + 1); "2^60", Z.of_int (1 lsl 60);
          "2^120", Z.mul (Z.of_int (1 lsl 60)) (Z.of_int (1 lsl 60)) ]);
  finish ()
