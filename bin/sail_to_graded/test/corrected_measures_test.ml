(* The repaired profile changes exactly the documented measure.  These
   small executions check the finite-fuel boundary and the termination
   measure's descent; they do not prove the loop correct for every input. *)
let read path =
  let channel = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in channel) (fun () -> In_channel.input_lines channel)

let fail message = prerr_endline message; exit 1

let () =
  let pinned = read Sys.argv.(1) and repaired = read Sys.argv.(2) in
  let prefix = ["// Repaired local profile: FloorPow2 uses a nonnegative decreasing measure.";
                "// All other measures match the pinned profile; see the translator README."] in
  let corrected = "  while (if x >= pow2(n) then x - pow2(n) + 1 else 0)" in
  let original = "  while x - pow2(n)" in
  let rec restore count = function
    | [] -> count, []
    | line :: rest ->
        let next, lines = restore count rest in
        if line = corrected then next + 1, original :: lines else next, line :: lines in
  let remaining = match repaired with a :: b :: rest when [a; b] = prefix -> rest | _ -> fail "repaired profile provenance header changed" in
  let count, restored = restore 0 remaining in
  if count <> 1 || restored <> pinned then fail "repaired profile differs beyond its one documented measure";
  if List.length (List.filter (( = ) corrected) (read Sys.argv.(3))) <> 1 then
    fail "the translation fixture does not use the repaired measure";
  let power n = 1 lsl n in
  let variant x n = if x >= power n then x - power n + 1 else 0 in
  (* A nonnegative initial measure permits that many body steps, then one
     final test.  An initially negative measure faults before any test. *)
  let execute x measure =
    let initial = measure x 1 in
    if initial < 0 then None else
    let rec loop fuel n =
      if x < power n then Some (power (n - 1))
      else if fuel = 0 then None
      else loop (fuel - 1) (n + 1) in
    loop initial 1 in
  if execute 1 (fun x n -> x - power n) <> None ||
     execute 2 (fun x n -> x - power n) <> None then fail "pinned-profile boundary changed";
  if execute 1 variant <> Some 1 || execute 2 variant <> Some 2 then fail "repaired profile fails at 1 or 2";
  for x = 1 to 1024 do
    let rec check n =
      let current = variant x n in
      if x >= power n then begin
        if current <= 0 || variant x (n + 1) >= current then fail "repaired measure does not decrease";
        check (n + 1)
      end else if current <> 0 then fail "repaired terminal measure is not zero" in
    check 1;
    match execute x variant with
    | Some r when r <= x && x < 2 * r -> ()
    | _ -> fail "repaired profile failed its finite-fuel reference test"
  done
