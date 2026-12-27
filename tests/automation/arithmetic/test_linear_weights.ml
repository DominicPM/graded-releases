(** Native weights create only checked numeric recipes, never theorems. *)
open Graded
open Check
module W = Linear_weights
module F = Linear_form
module C = Linear_certificate
module I = Big_integer

let limits : W.limits = {max_inputs = 16; max_variables = 16; max_terms = 1024;
  max_weights = 64; max_bits = 128; max_intermediate_bits = 257}
let control () = Search_control.start Search_control.default
let weight numerator denominator = Option.get (Graded_rational.make (Z.of_int numerator)
    (Graded_rational.natural_of_small denominator))
let constraint_ ?(strict = false) terms constant =
  {F.form = F.make (List.map (fun (variable, coefficient) -> F.Variable.of_int variable, I.of_int coefficient) terms)
      (I.of_int constant); strict}
let strict_inputs () = [|constraint_ ~strict:true [0, 1] 0; constraint_ [0, -1] 0|]
let root = function C.Absurd root -> root | C.Cases _ -> failwith "weights introduced a case split"
let convert ?(limits = limits) ?(variables = 1) inputs weights =
  W.of_weights ~control:(control ()) ~limits ~variables ~inputs weights
let reject action = check "invalid numeric evidence was rejected"
    (match action () with _ -> false | exception W.Invalid_certificate _ -> true)
let exhausted action = check "capacity exhaustion is explicit"
    (match action () with _ -> false | exception W.Beyond_allowance _ -> true)
let spent action = check "the request's step budget ends the conversion"
    (match action () with _ -> false | exception Search_control.Resource_limit _ -> true)

let () =
  run "native input preflight owns a separate bounded numeric snapshot" (fun () ->
      let inputs = strict_inputs () in
      let snapshot = W.snapshot_inputs ~control:(control ()) ~limits ~variables:1 ~inputs in
      snapshot.(0) <- constraint_ [] (-1);
      check "native snapshot mutation does not replace the original input"
        (not (F.is_constant inputs.(0).form));
      exhausted (fun () -> W.snapshot_inputs ~control:(control ())
          ~limits:{limits with max_inputs = 1} ~variables:1 ~inputs);
      reject (fun () -> W.snapshot_inputs ~control:(control ()) ~limits ~variables:0 ~inputs));
  run "input preflight does not reclassify a caller's scalar-limit exception" (fun () ->
      List.iter (fun marker ->
          let armed = ref false in
          let request = Search_control.start {Search_control.default with cancelled = (fun () ->
              if !armed then raise marker else false)} in
          armed := true;
          check "snapshot callback keeps its exact scalar-limit fault"
            (match W.snapshot_inputs ~control:request ~limits ~variables:1 ~inputs:(strict_inputs ()) with
             | _ -> false | exception error -> error == marker))
        [Big_natural.Limit_exceeded; Graded_rational.Limit_exceeded]);
  run "cleared rational weights retain actual hypothesis indices and strictness" (fun () ->
      let inputs = strict_inputs () in
      let result = root (convert inputs [1, weight 2 3; 0, weight 2 3]) in
      check "strict contradiction" (result.fact.strict && F.false_constant result.fact);
      check "the combined form is exactly zero" (I.is_zero result.fact.form.constant);
      let indices = ref [] in
      let rec visit (node : C.cert) = match node.step with
        | Hypothesis index -> indices := index :: !indices
        | Combination (parts, slack) ->
            check "no invented slack" (I.is_zero slack);
            List.iter (fun (multiplier, node) ->
                check "the common positive factor was cancelled" (I.is_one multiplier); visit node) parts
        | Tightened _ -> check "no invented integer rounding" false in
      visit result;
      check "the original IDs survive reordering" (List.sort_uniq Int.compare !indices = [0; 1]);
      let non_strict = root (convert [|constraint_ [0, 1] (-1); constraint_ [0, -1] 0|]
          [0, weight 1 2; 1, weight 1 2]) in
      check "nonstrict negative-bound contradiction" (not non_strict.fact.strict &&
        I.equal non_strict.fact.form.constant (I.of_int (-1)));
      let different = root (convert [|constraint_ ~strict:true [0, 2] 0; constraint_ [0, -3] 0|]
          [0, weight 1 2; 1, weight 1 3]) in
      let selected = ref [] in
      let rec multipliers (node : C.cert) = match node.step with
        | Combination (parts, _) -> List.iter (fun (multiplier, part) ->
            match part.C.step with
            | Hypothesis index -> selected := (index, I.to_int multiplier) :: !selected
            | _ -> multipliers part) parts
        | Hypothesis _ | Tightened _ -> () in
      multipliers different;
      check "different denominators are cleared against their actual inputs"
        (List.sort Stdlib.compare !selected = [0, Some 3; 1, Some 2]));
  run "zero weights cannot donate strictness or excuse malformed evidence" (fun () ->
      reject (fun () -> convert [|constraint_ ~strict:true [] 0; constraint_ [] 0|]
          [0, weight 0 1; 1, weight 1 1]);
      reject (fun () -> convert (strict_inputs ()) [0, weight 0 1]);
      reject (fun () -> convert (strict_inputs ()) [0, weight (-1) 1; 1, weight 1 1]);
      reject (fun () -> convert (strict_inputs ()) [(-1), weight 0 1]);
      reject (fun () -> convert (strict_inputs ()) [2, weight 1 1]);
      reject (fun () -> convert [|constraint_ [1, 1] (-1)|] [0, weight 1 1]);
      reject (fun () -> convert (strict_inputs ()) [0, weight 1 1]));
  run "all structural and intermediate allowances precede arithmetic growth" (fun () ->
      exhausted (fun () -> convert ~limits:{limits with max_inputs = 1} (strict_inputs ()) []);
      exhausted (fun () -> convert ~limits:{limits with max_variables = 0} (strict_inputs ()) []);
      exhausted (fun () -> convert ~limits:{limits with max_terms = 1} (strict_inputs ()) []);
      exhausted (fun () -> convert ~limits:{limits with max_weights = 1} (strict_inputs ())
          [0, weight 1 1; 1, weight 1 1]);
      exhausted (fun () -> convert ~limits:{limits with max_terms = 2} [|constraint_ [0, 1] (-1)|]
          [0, weight 1 1; 0, weight 1 1; 0, weight 1 1]);
      exhausted (fun () -> convert ~variables:0
          ~limits:{limits with max_bits = 4; max_intermediate_bits = 8}
          [|constraint_ [] (-1)|] [0, weight 1 7; 0, weight 1 11; 0, weight 1 13]);
      let large = Graded_rational.from_integer (Z.shift_left Z.one 200) in
      exhausted (fun () -> convert (strict_inputs ()) [0, large; 1, large]);
      spent (fun () -> W.of_weights
          ~control:(Search_control.start {Search_control.default with max_steps = 1})
          ~limits ~variables:1 ~inputs:(strict_inputs ()) [0, weight 1 1; 1, weight 1 1]);
      check "the parent's work allowance remains authoritative"
        (match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () ->
             convert (strict_inputs ()) [0, weight 1 1; 1, weight 1 1]) with
         | _ -> false
         | exception Work_budget.Exhausted -> true));
  run "balanced recipes do not amplify repeated selections into a deep tree" (fun () ->
      let result = root (convert ~variables:0 ~limits:{limits with max_weights = 2048}
          [|constraint_ [] (-1)|] (List.init 1024 (fun _ -> 0, weight 1 1))) in
      let rec depth (node : C.cert) = match node.step with
        | Hypothesis _ -> 0
        | Tightened (_, part) -> 1 + depth part
        | Combination (parts, _) -> 1 + List.fold_left (fun current (_, part) -> max current (depth part)) 0 parts in
      check "balanced logarithmic depth" (depth result <= 12);
      check "every selected input really contributed" (I.equal result.fact.form.constant (I.of_int (-1024))));
  run "intermediate certificate facts have their own magnitude allowance" (fun () ->
      let inputs = [|constraint_ ~strict:true [0, 127] 0; constraint_ [0, -128] 0|]
      and weights = [0, weight 128 1; 1, weight 127 1] in
      let capped = {limits with max_bits = 8; max_intermediate_bits = 17} in
      let result = root (convert ~limits:capped inputs weights) in
      let larger = ref false in
      let rec inspect (node : C.cert) =
        List.iter (fun (_, coefficient) ->
            let bits = Big_natural.bit_length (I.magnitude coefficient) in
            check "an intermediate product respects its separate cap" (bits <= capped.max_intermediate_bits);
            if bits > capped.max_bits then larger := true) node.fact.form.terms;
        match node.step with
        | Hypothesis _ -> ()
        | Combination (parts, _) -> List.iter (fun (_, part) -> inspect part) parts
        | Tightened (_, part) -> inspect part in
      inspect result;
      check "valid eight-bit inputs really produced wider intermediate facts" !larger;
      check "the actual final fact is still an eight-bit strict contradiction"
        (result.fact.strict && I.is_zero result.fact.form.constant && F.false_constant result.fact);
      let narrow = {capped with max_intermediate_bits = 8} in
      exhausted (fun () -> convert ~limits:narrow inputs weights);
      let constants = [|constraint_ [] (-128); constraint_ [] (-128); constraint_ [] 255|]
      and selections = [0, weight 1 1; 1, weight 1 1; 2, weight 1 1] in
      let summed = root (convert ~variables:0 ~limits:capped constants selections) in
      check "wider intermediate sums may cancel to a small final constant"
        (I.equal summed.fact.form.constant (I.of_int (-1)));
      exhausted (fun () -> convert ~variables:0 ~limits:narrow constants selections);
      let constants = [|constraint_ [] (-1)|]
      and denominators = [0, weight 1 17; 0, weight 1 19] in
      let cleared = root (convert ~variables:0 ~limits:capped constants denominators) in
      check "a wider LCM can produce small cleared multipliers and final constant"
        (I.equal cleared.fact.form.constant (I.of_int (-36)));
      exhausted (fun () -> convert ~variables:0 ~limits:narrow constants denominators));
  run "control faults propagate and policies are restored" (fun () ->
      let cancelled = ref false in
      let request = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      (match W.of_weights ~control:request ~limits ~variables:1 ~inputs:(strict_inputs ()) [] with
       | _ -> check "cancelled conversion returned" false
       | exception Search_control.Cancelled -> ());
      let marker = Failure "weight conversion callback" in
      List.iter (fun error ->
          let armed = ref false in
          let request = Search_control.start {Search_control.default with cancelled = (fun () ->
              if !armed then raise error else false)} in
          armed := true;
          (match W.of_weights ~control:request ~limits ~variables:1 ~inputs:(strict_inputs ()) [] with
           | _ -> check "callback fault returned" false
           | exception actual -> check "original callback fault" (actual == error)))
        [Out_of_memory; Stack_overflow; marker; Big_natural.Limit_exceeded; Graded_rational.Limit_exceeded];
      reject (fun () -> convert (strict_inputs ()) [0, weight (-1) 1]);
      check "exact scalar scope was cleared" (Z.numbits (Graded_rational.numerator
        (Graded_rational.from_integer (Z.shift_left Z.one 300))) = 301);
      check "limb scope was cleared" (Big_natural.bit_length (Big_natural.pow (Big_natural.of_int 2) 300) = 301);
      check "observation work scope was cleared" (not (Work_budget.active ()));
      ignore (convert (strict_inputs ()) [0, weight 1 1; 1, weight 1 1]));
  run "returned recipes retain neither callbacks nor unused original inputs" (fun () ->
      let source = Weak.create 1 and callback = Weak.create 1 in
      let make () =
        let unused = constraint_ [1, 37] 51 in
        let payload = Bytes.make 65536 'x' in
        Weak.set source 0 (Some unused.form);
        Weak.set callback 0 (Some payload);
        let request = Search_control.start {Search_control.default with cancelled = (fun () ->
            ignore (Sys.opaque_identity payload); false)} in
        W.of_weights ~control:request ~limits ~variables:2
          ~inputs:[|(strict_inputs ()).(0); (strict_inputs ()).(1); unused|]
          [0, weight 1 1; 1, weight 1 1] in
      let result = make () in
      Gc.full_major ();
      check "unused form graph collected" (Weak.get source 0 = None);
      check "request callback collected" (Weak.get callback 0 = None);
      check "the selected recipe survives collection" (F.false_constant (root result).fact));
  finish ()
