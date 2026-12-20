(** Slicing is an untrusted optimisation; exact replay remains the authority. *)
open Graded
open Check
module Engine = Graded_solvers.Smt_engine
module Step = Engine.Logic.Propositional.CNF.Proof.LRAT
module Answer = Engine.Logic.Propositional.SAT.Certify

let number = Graded_rational.natural_of_small
let index value = Option.get (Graded_rational.natural_index value)
let positive at = Engine.Positive (number at)
let negative at = Engine.Negative (number at)
let add id literals hints = Step.Add (number id, literals, List.map number hints)
let delete identifiers = Step.Delete (List.map number identifiers)
let control ?(steps = 1_000_000) () = Search_control.start {Search_control.default with max_steps = steps}
let slice ?(allow_theory = false) ?(inputs = 2) ?(atoms = 2) ?control:request steps =
  let control = Option.value request ~default:(control ()) in
  Lrat_slice.slice ~operation:"sat" ~control ~input_clauses:inputs ~atoms ~allow_theory steps
module Live = Set.Make (Int)

let replay prepared steps =
  let request = control ~steps:5_000_000 () in
  let remaining = ref steps and previous = ref None in
  let live = ref Live.empty and peak = ref 0 in
  let learned identifier _ =
    live := Live.add identifier !live;
    peak := max !peak (Live.cardinal !live) in
  let next () =
    (* A new read occurs only after the previous deletion actually completed. *)
    (match !previous with
     | Some (Step.Delete identifiers) -> List.iter (fun identifier ->
           live := Live.remove (index identifier) !live) identifiers
     | _ -> ());
    match !remaining with
    | [] -> None
    | step :: rest -> remaining := rest; previous := Some step; Some step in
  let theorem = Clausal_refutation.For_test.reconstruct_next ~learned ~control:request prepared next in
  theorem, Search_control.used request, !peak

let () =
  run "backward closure preserves all ordered hint dependencies and compacts learned IDs" (fun () ->
      let steps = [add 2 [positive 1] []; add 3 [positive 0] [0]; delete [2; 2];
                   add 4 [negative 0] [1]; add 5 [] [3; 4; 3]] in
      let sliced, statistics = slice steps in
      check "unrelated additions and their deletions disappear"
        (statistics.scanned_steps = 5 && statistics.scanned_additions = 4 &&
         statistics.replay_steps = 3 && statistics.retained_additions = 3);
      check "input numbering and ordered repeated hints remain exact"
        (sliced = [add 2 [positive 0] [0]; add 3 [negative 0] [1]; add 4 [] [2; 3; 2]]));
  run "chronological deletions include retained IDs and preserve duplicates" (fun () ->
      let steps = [add 2 [positive 1] []; add 3 [positive 0] [0]; add 4 [negative 0] [3];
                   delete [0; 3; 3; 2; 0]; add 5 [] [4; 1]] in
      let sliced, statistics = slice steps in
      check "retained clause deletions are compacted at their actual lifetime boundary, once"
        (sliced = [add 2 [positive 0] [0]; add 3 [negative 0] [2];
                   delete [2]; delete [0; 0]; add 4 [] [3; 1]]);
      check "a retired clause's later deletion is no replay step" (statistics.replay_steps = 5));
  run "malformed discarded prefixes and final steps cannot bypass structural guards" (fun () ->
      let close id = add id [] [0; 1] in
      refused_with "unused nonconsecutive addition"
        "sat: an addition has a nonconsecutive identifier"
        (fun () -> slice [add 9 [positive 0] []; close 10]);
      refused_with "unused out-of-range literal"
        "sat: a certificate literal is outside the problem"
        (fun () -> slice [add 2 [positive 2] []; close 3]);
      refused_with "unused forward hint"
        "sat: a hint names a forward or absent clause"
        (fun () -> slice [add 2 [positive 0] [3]; close 3]);
      refused_with "deleted input hint"
        "sat: a hint names a deleted clause"
        (fun () -> slice [delete [0]; close 2]);
      refused_with "deleted learned hint"
        "sat: a hint names a deleted clause"
        (fun () -> slice [add 2 [positive 0] [0]; delete [2]; add 3 [] [2; 1]]);
      refused_with "forward deletion"
        "sat: a deletion names a forward clause"
        (fun () -> slice [delete [2]; close 2]);
      refused_with "theory payload forbidden even when unused"
        "sat: the propositional certificate contains a theory lemma" (fun () ->
          slice [Step.Lemma (number 2, [positive 0], ()); close 3]);
      refused_with "missing empty clause"
        "sat: the certificate contains no empty-clause derivation"
        (fun () -> slice [add 2 [positive 0] [0]]);
      let sliced, _ = slice [close 2; add 999 [positive 999] []] in
      check "the same first-empty stopping boundary leaves the tail unread" (sliced = [close 2]);
      let forged = Graded_rational.natural_literal "999999999999999999999999999999999999999" in
      refused_with "out-of-machine-range ID"
        "sat: a certificate index is outside the machine range"
        (fun () -> slice [Step.Add (forged, [], [])]));
  run "request work, cancellation and foreign faults propagate without fallback" (fun () ->
      let steps = List.init 2000 (fun offset -> add (offset + 2) [positive 0] [0]) @ [add 2002 [] [0; 1]] in
      check "shared request work bound" (match slice ~control:(control ~steps:100 ()) steps with _ -> false
        | exception Search_control.Resource_limit _ -> true);
      List.iter (fun marker ->
          let polls = ref 0 in
          let request = Search_control.start {Search_control.default with cancelled = (fun () ->
              incr polls; if !polls = 20 then raise marker; false)} in
          check "caller fault identity survives a scan" (match slice ~control:request steps with _ -> false
            | exception actual -> actual == marker))
        [Failure "sat: malformed certificate"; Out_of_memory; Stack_overflow];
      let polls = ref 0 in
      let request = Search_control.start {Search_control.default with cancelled = (fun () -> incr polls; !polls = 20)} in
      check "cancellation interrupts slicing" (match slice ~control:request steps with _ -> false
        | exception Search_control.Cancelled -> true));
  run "slicing releases discarded opaque theory payloads without a global registry" (fun () ->
      let weak = Weak.create 1 in
      let make () =
        let payload = Bytes.make 100_000 'x' in
        Weak.set weak 0 (Some payload);
        fst (slice ~allow_theory:true
               [Step.Lemma (number 2, [positive 0], payload); add 3 [] [0; 1]]) in
      let retained = make () in
      Gc.full_major ();
      check "dead payload is not retained by the compact result" (Weak.get weak 0 = None);
      check "only the dependency-free final inference survives" (List.length retained = 1));
  run "large genuine RUP traces retain their final proof with far less kernel work" (fun () ->
      let bootstrap = Bootstrap.create () in
      let theory = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class
          ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "SliceReplay") in
      let parse text = Parser.parse_prop (Theory.syntax theory) text in
      let clause text = Clause.of_thm [] [] (Conversion.assumption (parse text)) in
      let prepared = Clausal_refutation.prepare ~operation:"sat" ~control:(control ()) [clause "p"; clause "¬p"] in
      let count = 10_000 in
      let steps = List.init count (fun offset -> add (offset + 2) [positive 0; positive 0] [0])
          @ [add (count + 2) [] [0; 1]] in
      let scan = control ~steps:2_000_000 () in
      let sliced, statistics = slice ~atoms:1 ~control:scan steps in
      let replay steps =
        let request = control ~steps:5_000_000 () in
        let remaining = ref steps in
        let theorem = Clausal_refutation.reconstruct_next ~control:request prepared (fun () ->
            match !remaining with [] -> None | step :: rest -> remaining := rest; Some step) in
        theorem, Search_control.used request in
      let original, full_work = replay steps and compact, slice_work = replay sliced in
      check "all ten thousand discarded additions are genuine checked RUP inferences" (full_work > 100 * slice_work);
      check "the final refutation and exact original dependencies agree" (same_theorem original compact);
      check "only the empty-clause addition remains" (statistics.retained_additions = 1 && statistics.scanned_additions = count + 1);
      Printf.printf "LRAT slice: %d -> %d additions; kernel replay %d -> %d steps; slicing %d steps\n%!"
        statistics.scanned_additions statistics.retained_additions full_work slice_work (Search_control.used scan));
  run "last-use retirement bounds a long retained proof chain" (fun () ->
      let bootstrap = Bootstrap.create () in
      let theory = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class
          ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "RetiredChain") in
      let clause text = Clause.of_thm [] []
          (Conversion.assumption (Parser.parse_prop (Theory.syntax theory) text)) in
      let prepared = Clausal_refutation.prepare ~operation:"sat" ~control:(control ()) [clause "p"; clause "¬p"] in
      let count = 5000 in
      let steps = List.init count (fun offset ->
          add (offset + 2) [positive 0] [if offset = 0 then 0 else offset + 1])
          @ [add (count + 2) [] [count + 1; 1]] in
      let sliced, statistics = slice ~atoms:1 steps in
      let original, _, original_peak = replay prepared steps
      and retired, _, retired_peak = replay prepared sliced in
      check "all chain inferences remain dependencies of the final empty clause"
        (statistics.retained_additions = count + 1 && statistics.retired_additions = count - 1);
      check "headless replay retains at most two learned chain entries" (original_peak = count && retired_peak = 2);
      check "last-use deletion preserves the exact checked proof" (same_theorem original retired);
      Printf.printf "Retained RUP chain: peak learned entries %d -> %d\n%!" original_peak retired_peak);
  run "an actual native refutation keeps its exact kernel proof through slicing and retirement" (fun () ->
      let bootstrap = Bootstrap.create () in
      let theory = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class
          ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "NativeSlice") in
      let atom pigeon hole = Printf.sprintf "p%d_%d" pigeon hole in
      let holes = 4 and pigeons = 5 in
      let occupants = List.init pigeons (fun pigeon ->
          String.concat " ∨ " (List.init holes (atom pigeon))) in
      let exclusions = List.concat_map (fun first -> List.concat_map (fun second ->
          if first >= second then [] else List.init holes (fun hole ->
              "¬" ^ atom first hole ^ " ∨ ¬" ^ atom second hole)) (List.init pigeons Fun.id))
          (List.init pigeons Fun.id) in
      let clauses = List.map (fun text -> Clause.of_thm [] []
          (Conversion.assumption (Parser.parse_prop (Theory.syntax theory) text))) (occupants @ exclusions) in
      let request = control ~steps:5_000_000 () in
      let prepared = Clausal_refutation.prepare ~operation:"sat" ~control:request clauses in
      let problem = Clausal_refutation.problem prepared in
      let steps = match Solver_control.with_charge ~charge:(Search_control.charge request) (fun () ->
          Engine.solve (number 1000) problem) with
        | Answer.Unsat steps -> steps
        | Answer.Sat _ | Answer.Unknown ->
            failwith "native pigeonhole search did not refute the actual clauses" in
      let scan = control () in
      let sliced, statistics = slice ~control:scan ~inputs:(List.length clauses) ~atoms:(index problem.variable_count) steps in
      let without_retirement = List.filter (function Step.Delete _ -> false | _ -> true) sliced in
      let original, full_work, full_peak = replay prepared steps
      and baseline, _, sliced_peak = replay prepared without_retirement
      and compact, sliced_work, retired_peak = replay prepared sliced in
      check "the actual native trace contains learned clauses" (statistics.scanned_additions > 1);
      check "actual native and sliced kernel proofs agree" (same_theorem original compact);
      check "last-use retirement preserves the sliced proof and lowers actual live learned entries"
        (same_theorem baseline compact && retired_peak < sliced_peak);
      Printf.printf "Native pigeonhole LRAT: %d -> %d additions; kernel replay %d -> %d steps; slicing %d steps\n%!"
        statistics.scanned_additions statistics.retained_additions full_work sliced_work (Search_control.used scan);
      Printf.printf "Native LRAT peak learned entries: original %d, sliced %d, last-use retired %d\n%!"
        full_peak sliced_peak retired_peak);
  finish ()
