[@@@warning "+4"]

(** Numeric proposals only; actual theorem reconstruction belongs to the caller. *)
module Integer = Big_integer
module Gmp = Z

type limits = {
  max_inputs : int;
  max_variables : int;
  max_terms : int;
  max_weights : int;
  max_bits : int;
  max_intermediate_bits : int;
}

exception Invalid_certificate of string
exception Beyond_allowance of string

let invalid message = raise (Invalid_certificate message)
let require condition message = if not condition then invalid message
let capacity condition message =
  if not condition then raise (Beyond_allowance message)

let with_control control action =
  Callback_guard.protect (fun () -> Search_control.poll control) @@ fun poll ->
  Callback_guard.protect (Search_control.forward_trace control) @@ fun forward ->
  let worker = Search_control.worker control ~cancelled:(fun () -> poll (); false)
      ~trace:(if Search_control.has_trace control then Some forward else None) in
  action worker

let validate_limits limits =
  if limits.max_inputs < 0 || limits.max_variables < 0 || limits.max_terms < 0 ||
     limits.max_weights < 0 || limits.max_bits <= 0 || limits.max_intermediate_bits < limits.max_bits then
    invalid_arg "Linear_weights: invalid invocation limits"

let input_counts limits variables inputs =
  validate_limits limits;
  require (variables >= 0) "negative variable count";
  capacity (variables <= limits.max_variables) "generated LRA certificate exceeds the variable allowance";
  capacity (Array.length inputs <= limits.max_inputs) "generated LRA certificate exceeds the input allowance"

(* A generated integer, read under the coefficient allowance, each limb
   charged by [step]. *)
let read_integer ~step ~limits value =
  capacity (Gmp.numbits value <= limits.max_bits) "a generated number exceeds the coefficient allowance";
  Integer.of_z ~step value

let integer ~control ~limits value =
  validate_limits limits;
  read_integer ~step:(fun () -> Search_control.step control) ~limits value

let snapshot ~step ~limits ~variables inputs =
  step ();
  let inputs = Array.copy inputs in
  let term_counts = Array.make (Array.length inputs) 0 in
  let total_terms = ref 0 in
  let check_integer value =
    capacity (Big_natural.bit_length (Integer.magnitude value) <= limits.max_bits)
      "generated LRA certificate exceeds the coefficient allowance" in
  Array.iteri (fun index (input : Linear_form.constraint_) ->
      step ();
      check_integer input.form.constant;
      List.iter (fun (variable, coefficient) ->
          step ();
          capacity (!total_terms < limits.max_terms) "generated LRA inputs exceed the term allowance";
          incr total_terms;
          term_counts.(index) <- term_counts.(index) + 1;
          let variable = Linear_form.Variable.to_int variable in
          require (variable >= 0 && variable < variables) "an input variable is outside the exact variable map";
          check_integer coefficient) input.form.terms) inputs;
  inputs, term_counts

let snapshot_inputs ~control ~limits ~variables ~inputs =
  with_control control @@ fun control ->
  input_counts limits variables inputs;
  let step () = Search_control.step control in
  match Search_control.observe control (fun () ->
      Big_natural.with_limits ~max_bits:limits.max_intermediate_bits ~step (fun () ->
          fst (snapshot ~step ~limits ~variables inputs))) with
  | inputs -> inputs
  | exception Big_natural.Limit_exceeded ->
      raise (Beyond_allowance "generated LRA inputs exceed the exact arithmetic allowance")

let of_weights ~control ~limits ~variables ~inputs weights =
  with_control control @@ fun control ->
  input_counts limits variables inputs;
  let step () = Search_control.step control in
  let check_integer value =
    capacity (Big_natural.bit_length (Integer.magnitude value) <= limits.max_bits)
      "generated LRA certificate exceeds the coefficient allowance" in
  let intermediate value =
    capacity (Big_natural.bit_length (Integer.magnitude value) <= limits.max_intermediate_bits)
      "generated LRA certificate exceeds the intermediate allowance";
    value in
  let multiply left right = intermediate (Integer.mul left right) in
  let run () =
    let inputs, term_counts = snapshot ~step ~limits ~variables inputs in
    let integer = read_integer ~step ~limits in
    let rec decode count selected_terms acc = function
      | [] -> List.rev acc
      | (index, weight) :: rest ->
          step ();
          capacity (count < limits.max_weights) "generated LRA certificate exceeds the weight allowance";
          require (index >= 0 && index < Array.length inputs) "a weight index is outside the exact input map";
          let numerator = Graded_rational.numerator weight
          and denominator = Graded_rational.integer_of_natural (Graded_rational.denominator weight) in
          require (Gmp.sign numerator >= 0) "a proposed weight is negative";
          require (Gmp.sign denominator > 0) "a proposed weight has a nonpositive denominator";
          if Gmp.equal numerator Gmp.zero then decode (count + 1) selected_terms acc rest else begin
            let terms = term_counts.(index) in
            capacity (terms <= limits.max_terms - selected_terms)
              "generated LRA selected contributions exceed the term allowance";
            let numerator = integer numerator and denominator = integer denominator in
            decode (count + 1) (selected_terms + terms) ((index, numerator, denominator) :: acc) rest
          end in
    let decoded = decode 0 0 [] weights in
    require (decoded <> []) "a proposed refutation has no positive weight";
    let quotient left right = match Integer.quotient_exact left right with
      | Some value -> value
      | None -> invalid "a cleared denominator does not divide its common multiple" in
    let common = List.fold_left (fun common (_, _, denominator) ->
        step ();
        multiply (quotient common (Integer.gcd common denominator)) denominator) Integer.one decoded in
    let multiplied = List.map (fun (index, numerator, denominator) ->
        step (); index, multiply numerator (quotient common denominator)) decoded in
    let divisor = List.fold_left (fun divisor (_, multiplier) ->
        step (); Integer.gcd divisor multiplier) Integer.zero multiplied in
    let builder = Linear_certificate.builder () in
    let combination parts =
      let certificate = Linear_certificate.combine builder parts in
      ignore (intermediate certificate.fact.form.constant);
      List.iter (fun (_, coefficient) -> step (); ignore (intermediate coefficient)) certificate.fact.form.terms;
      certificate in
    let hypotheses = Hashtbl.create (min 32 (Array.length inputs)) in
    let leaves = List.map (fun (index, multiplier) ->
        step ();
        let multiplier = quotient multiplier divisor in
        check_integer multiplier;
        let hypothesis = match Hashtbl.find_opt hypotheses index with
          | Some hypothesis -> hypothesis
          | None ->
              let hypothesis = Linear_certificate.hypothesis builder index inputs.(index) in
              Hashtbl.add hypotheses index hypothesis;
              hypothesis in
        combination [multiplier, hypothesis]) multiplied in
    let rec combine = function
      | [] -> invalid "a proposed refutation has no positive weight"
      | [root] -> root
      | nodes ->
          let rec pairs acc = function
            | [] -> List.rev acc
            | [node] -> List.rev (node :: acc)
            | first :: second :: rest ->
                step ();
                let node = combination [Integer.one, first; Integer.one, second] in
                pairs (node :: acc) rest in
          combine (pairs [] nodes) in
    let root = combine leaves in
    require (Linear_form.false_constant root.fact) "the proposed combination is not an inconsistent constant";
    check_integer root.fact.form.constant;
    Linear_certificate.Absurd root in
  match Search_control.observe control (fun () ->
      Graded_rational.with_limits ~max_bits:limits.max_bits ~max_intermediate_bits:limits.max_intermediate_bits ~step
        (fun () -> Big_natural.with_limits ~max_bits:limits.max_intermediate_bits ~step run)) with
  | result -> result
  | exception Graded_rational.Limit_exceeded | exception Big_natural.Limit_exceeded ->
      raise (Beyond_allowance "generated LRA certificate exceeds its exact arithmetic allowance")
