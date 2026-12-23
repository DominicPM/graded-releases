(** Parallel-row pruning preserves original evidence, not just feasibility. *)
open Graded
open Check
module N = Linear_lra_backend
module F = Linear_form
module I = Big_integer
module C = Linear_certificate
let n = Graded_rational.natural_of_index
let q value = Graded_rational.from_integer (Z.of_int value)
let index value = Option.get (Graded_rational.natural_index value)
let control () = Search_control.start Search_control.default
let limits : Linear_simplex.limits = {
  weights = {max_inputs = 256; max_variables = 4; max_terms = 4096; max_weights = 256;
             max_bits = 128; max_intermediate_bits = 257};
  fuel = 100; max_tableau_variables = 320; max_fill_terms = 32768}
let row ?(strict = false) coefficients constant : F.constraint_ =
  {form = F.make (List.mapi (fun at coefficient -> F.Variable.of_int at, I.of_int coefficient) coefficients)
      (I.of_int constant); strict}
let conflict weights = N.Logic.Propositional.CNF.Verdict.Conflict
    (List.map (fun (_, at) -> N.Negative (n at)) weights,
     List.map (fun (weight, at) -> q weight, N.Positive (n at)) weights)
let invoke ?(limits = limits) ?control:request ?(constructed = ref 0) ?(seen = fun _ _ -> ())
    ?(respond = N.propose_rational) ~variables inputs =
  let module Backend = struct
    include N
    module Arrays = struct
      let of_list rows = incr constructed; N.Arrays.of_list rows
    end
    let propose_rational fuel variables atoms trail =
      seen (N.Arrays.to_list atoms) trail;
      respond fuel variables atoms trail
  end in
  let module Adapter = Linear_simplex.Make (Backend) in
  Adapter.proposal ~control:(Option.value request ~default:(control ())) ~limits ~variables ~inputs
let unknown _ _ _ _ = N.Logic.Propositional.CNF.Verdict.Unknown
let invalid label action = check label (match action () with _ -> false
    | exception Linear_weights.Invalid_certificate _ -> true)
let refused label action = check label (match action () with _ -> false
    | exception Linear_weights.Beyond_allowance _ -> true)
let spent label action = check label (match action () with _ -> false
    | exception Search_control.Resource_limit _ -> true)
let generated_rows inputs =
  let captured = ref [] in
  ignore (invoke ~variables:1 ~respond:unknown ~seen:(fun rows _ -> captured := rows) inputs);
  !captured
let generated_row_equal row (expected : F.constraint_) =
  let coefficients = List.map (fun (variable, coefficient) ->
      index variable, Z.to_int (Graded_rational.numerator coefficient)) row.N.form in
  List.map snd coefficients = List.map (fun (_, coefficient) -> -(Option.get (I.to_int coefficient))) expected.form.terms &&
  List.map fst coefficients = List.map (fun (variable, _) -> F.Variable.to_int variable) expected.form.terms &&
  row.strict = expected.strict && Graded_rational.equal row.bound (q (Option.get (I.to_int expected.form.constant)))
let rec hypotheses certificate = match certificate.C.step with
  | C.Hypothesis at -> [at, certificate.fact]
  | C.Combination (parts, _) -> List.concat_map (fun (_, part) -> hypotheses part) parts
  | C.Tightened (_, part) -> hypotheses part

let resources () =
  Array.of_list (List.init 60 (fun at -> let scale = 1 + at mod 4 in
      row [scale; 2 * scale; 3 * scale] (-9 * scale)) @
    List.init 60 (fun at -> let scale = 1 + at mod 4 in
      row [-scale; -2 * scale; -3 * scale] (12 * scale)) @
    (* The tighter upper bound precedes the violated lower bound here.
       Their generated IDs are reversed, with unequal certificate weights. *)
    [row [2; 4; 6] (-20); row [-5; -10; -15] 45;
     row ~strict:true [3; 6; 9] (-30); row [] 1; row [-10; -20; -30] 90])

let () =
  run "redundant resource bounds fit only the reduced generated LRA tableau" (fun () ->
      let original = resources () in
      let tight = {limits with max_tableau_variables = 5; max_fill_terms = 10} in
      check "bounded row reduction makes the actual tableau admissible"
        (Linear_simplex.admissible ~control:(control ()) ~limits:tight ~variables:3 ~inputs:original = Ok ());
      (match Linear_simplex.admissible ~control:(control ())
               ~limits:{tight with weights = {tight.weights with max_variables = 2}} ~variables:3 ~inputs:original with
       | Error reason -> check ("a declined problem names the limit it exceeds: " ^ reason)
                           (reason = "3 variables exceed its limit of 2")
       | Ok () -> check "three variables are not admitted at a limit of two" false);
      (match Linear_simplex.admissible ~control:(control ())
               ~limits:{tight with max_tableau_variables = 3} ~variables:3 ~inputs:original with
       | Error reason -> check ("an oversized tableau is named: " ^ reason)
                           (String.starts_with ~prefix:"its tableau of " reason)
       | Ok () -> check "a tableau over its limit is not admitted" false);
      let count = ref 0 and constructed = ref 0 in
      let candidate = invoke ~limits:tight ~constructed ~variables:3
          ~seen:(fun rows trail -> count := List.length rows;
              if trail <> [] then check "generated LRA IDs are precisely the dense retained prefix"
                  (List.map (function N.Positive value -> index value | N.Negative _ -> -1) trail = [0; 1])) original in
      check "125 original constraints become two bounded generated LRA rows" (!count = 2 && !constructed = 1);
      let candidate = Option.get candidate in
      let selected = hypotheses candidate |> List.map fst |> List.sort_uniq Int.compare in
      check "actual generated LRA weights return to the exact strict lower and tight upper inputs" (selected = [121; 122]);
      check "every retained leaf has its actual original form and strictness"
        (List.for_all (fun (at, fact) -> F.equal fact.F.form original.(at).form && fact.strict = original.(at).strict)
           (hypotheses candidate));
      check "the exact original weighted combination is inconsistent" (F.false_constant candidate.fact);
      measure "Generated LRA resource rows: %d -> %d; reserved sparse fill %d -> %d"
        (Array.length original) !count ((Array.length original) * (3 + Array.length original)) (!count * (3 + !count)));
  run "primitive direction keys compare exact boundaries and strictness without rounding" (fun () ->
      List.iter (fun (rows, expected) ->
          check "the strongest original parallel row is exported verbatim"
            (match generated_rows rows with [generated] -> generated_row_equal generated expected | _ -> false))
        [ [|row [2] 1; row ~strict:true [3] 1|], row ~strict:true [3] 1;
          [|row [2] (-1); row ~strict:true [3] (-1)|], row [2] (-1);
          [|row [2] 1; row ~strict:true [4] 2|], row ~strict:true [4] 2;
          [|row ~strict:true [2] 1; row [4] 2|], row ~strict:true [2] 1 ];
      check "opposite normal directions remain independent" (List.length (generated_rows [|row [2] 1; row [-4] 2|]) = 2);
      check "a fractional feasible interval cannot become a false integer-rounded refutation"
        (Option.is_none (invoke ~variables:1 [|row [2] 1; row [-4] (-1)|]));
      check "true constant rows leave no artificial contradiction"
        (Option.is_none (invoke ~variables:1 [|row [] 0; row ~strict:true [] 1|]));
      let candidate = invoke ~variables:1 [|row [] 0; row ~strict:true [] 0|] |> Option.get in
      check "strict zero retains its actual original contradiction ID"
        (List.map fst (hypotheses candidate) = [1] && F.false_constant candidate.fact));
  run "malformed reduced IDs and weights cannot select unrelated original rows" (fun () ->
      let original = resources () in
      invalid "an existing original ID outside the reduced map is refused" (fun () ->
          invoke ~variables:3 ~respond:(fun _ _ _ _ -> conflict [5, 0; 3, 122]) original);
      invalid "wrong relative weights do not cancel the original variable parts" (fun () ->
          invoke ~variables:3 ~respond:(fun _ _ _ _ -> conflict [1, 0; 1, 1]) original);
      invalid "negative lifted weights remain forbidden" (fun () ->
          invoke ~variables:3 ~respond:(fun _ _ _ _ -> conflict [-5, 0; 3, 1]) original);
      let before = Array.copy original in
      let candidate = invoke ~variables:3 ~respond:(fun _ _ _ _ ->
          original.(121) <- row [] 0;
          original.(122) <- row [] 0;
          conflict [5, 0; 3, 1]) original |> Option.get in
      check "backend side effects cannot rewrite the captured original input mapping"
        (List.for_all (fun (at, fact) -> F.equal fact.F.form before.(at).form && fact.strict = before.(at).strict)
           (hypotheses candidate)));
  run "original admission and allocation caps precede generated LRA construction" (fun () ->
      let constructed = ref 0 in
      let large = Array.make 100_000 (row [1] 1) in
      let before = Gc.allocated_bytes () in
      refused "oversized originals do not bypass the input cap through deduplication" (fun () ->
          invoke ~constructed ~variables:1 ~respond:unknown large);
      let allocated = Gc.allocated_bytes () -. before in
      check "oversized input is rejected before its 800KB snapshot allocation" (allocated < 65_536.);
      refused "duplicate terms still consume the original aggregate term allowance" (fun () ->
          invoke ~constructed ~limits:{limits with weights = {limits.weights with max_terms = 10}}
            ~variables:3 ~respond:unknown (resources ()));
      invalid "discardable input rows still require the exact original variable map" (fun () ->
          invoke ~constructed ~variables:1 ~respond:unknown [|row [0; 1] 1; row [1] 0|]);
      let stopped = Search_control.start {Search_control.default with max_steps = 30} in
      spent "selection cannot escape shared work exhaustion" (fun () ->
          invoke ~constructed ~control:stopped ~variables:3 ~respond:unknown (resources ()));
      let big = I.of_natural (Big_natural.pow (Big_natural.of_int 2) 100) in
      let half = I.of_natural (Big_natural.pow (Big_natural.of_int 2) 99) in
      let scaled coefficient constant = {F.form = F.make [F.Variable.of_int 0, coefficient] constant; strict = false} in
      refused "exact boundary crossproducts are bounded before generated LRA construction" (fun () ->
          invoke ~constructed ~limits:{limits with weights = {limits.weights with max_intermediate_bits = 128}}
            ~variables:1 ~respond:unknown [|scaled big big; scaled half (I.add half I.one)|]);
      check "none of the refusals allocated a generated LRA array" (!constructed = 0));
  run "selection shares cancellation and preserves caller cap-fault identity" (fun () ->
      let tight = {limits with max_tableau_variables = 5; max_fill_terms = 10} in
      List.iter (fun marker ->
          let polls = ref 0 in
          let request = Search_control.start {Search_control.default with cancelled = (fun () ->
              incr polls; if !polls = 3 then raise marker; false)} in
          check "admission does not translate a caller fault into local exhaustion" (match
              Linear_simplex.admissible ~control:request ~limits:tight ~variables:3 ~inputs:(resources ()) with
            | _ -> false | exception actual -> actual == marker))
        [Big_natural.Limit_exceeded; Graded_rational.Limit_exceeded; Failure "arith: unsupported row"; Out_of_memory];
      let polls = ref 0 in
      let request = Search_control.start {Search_control.default with cancelled = (fun () -> incr polls; !polls = 3)} in
      check "bounded selection is cancellable before generated LRA construction" (match
          invoke ~control:request ~variables:3 ~respond:unknown (resources ()) with
        | _ -> false | exception Search_control.Cancelled -> true);
      check "observation scopes are restored" (not (Work_budget.active ())));
  run "completed lifted certificates do not retain discarded originals or callbacks" (fun () ->
      let source = Weak.create 1 and request = Weak.create 1 and unused = Weak.create 1 in
      let make () =
        let original = resources () and payload = Bytes.make 65_536 'r' in
        Weak.set source 0 (Some original); Weak.set request 0 (Some payload);
        Weak.set unused 0 (Some original.(0).form);
        invoke ~variables:3 ~respond:(fun _ _ _ _ -> ignore (Sys.opaque_identity payload); conflict [5, 0; 3, 1]) original
        |> Option.get in
      let candidate = make () in
      Gc.full_major ();
      check "original array, discarded form and request payload are all collectible"
        (Weak.get source 0 = None && Weak.get request 0 = None && Weak.get unused 0 = None);
      check "the lifted original certificate remains usable" (F.false_constant candidate.fact));
  finish ()
