[@@@warning "+4"]

(** The generated LRA program proposes weights; only the arithmetic owner replays them. *)
module type Backend = sig
  type 'a literal = Positive of 'a | Negative of 'a
  type ('a, 'b) constraint_type = {form : ('a * 'b) list; strict : bool; bound : 'b}
  type 'a array
  type model
  module Arrays : sig val of_list : 'a list -> 'a array end
  module Logic : sig module Propositional : sig module CNF : sig module Verdict : sig
    type ('a, 'b, 'c) verdict = Consistent of 'a | Conflict of 'b literal list * 'c | Unknown
  end end end end
  val propose_rational : Graded_rational.natural -> Graded_rational.natural ->
    (Graded_rational.natural, Graded_rational.rational) constraint_type array ->
    Graded_rational.natural literal list ->
    (model, Graded_rational.natural,
     (Graded_rational.rational * Graded_rational.natural literal) list) Logic.Propositional.CNF.Verdict.verdict
end

type limits = {
  weights : Linear_weights.limits;
  fuel : int;
  max_tableau_variables : int;
  max_fill_terms : int;
}

let default_limits = {
  weights = {max_inputs = 256; max_variables = 64; max_terms = 4096; max_weights = 256;
             max_bits = 4096; max_intermediate_bits = 8193};
  fuel = 256; max_tableau_variables = 320; max_fill_terms = 32768}

let capacity condition message =
  if not condition then raise (Linear_weights.Beyond_allowance message)
let require condition message =
  if not condition then raise (Linear_weights.Invalid_certificate message)

(* The incremental solver initialises the tableau, assignment, bounds and
   heap even if no pivot is needed. A one-variable, one-slack invocation
   takes about 1,300 charges before replay. Reserve 512 per slot in addition
   to the input and repair work. These are local work counts, independent
   of the proof budget and the exact arithmetic limits. *)
let setup_per_slot = 512
let charges_per_tableau_entry = 16

let search_allowance ~fuel ~slots ~entries ~size =
  let saturating_multiply left right =
    if left <> 0 && right > max_int / left then max_int else left * right in
  let saturating_add left right =
    if left > max_int - right then max_int else left + right in
  let setup = saturating_multiply setup_per_slot slots in
  let repairs = saturating_multiply fuel entries in
  let work = saturating_add (saturating_add 1 size) repairs in
  saturating_add setup (saturating_multiply charges_per_tableau_entry work)

let validate_limits limits =
  Linear_weights.validate_limits limits.weights;
  if limits.fuel < 0 || limits.max_tableau_variables < 0 || limits.max_fill_terms < 0 then
    invalid_arg "Linear_simplex: negative invocation allowance"

let controlled control action =
  Callback_guard.scoped @@ fun guard ->
  let poll = guard.wrap (fun () -> Search_control.poll control) in
  let forward = guard.wrap (Search_control.forward_trace control) in
  let control = Search_control.worker control ~cancelled:(fun () -> poll (); false)
      ~trace:(if Search_control.has_trace control then Some forward else None) in
  action control

type selection = {
  originals : Linear_form.constraint_ array;
  rows : Linear_form.constraint_ array;
  origins : int array;
}

(* Primitive directions are comparison keys only. Exporting the chosen
   original row avoids rounded rational bounds and any weight-scale oracle. *)
let select_parallel ~control ~limits ~variables ~inputs =
  let originals = Linear_weights.snapshot_inputs ~control ~limits ~variables ~inputs in
  let step () = Search_control.step control in
  let run () =
    let module Form = Linear_form in
    let module Integer = Big_integer in
    let module Directions = Map.Make (struct
      type t = Form.t
      let compare left right =
        (* Price the bounded comparison before its unpolled structural walk. *)
        List.iter (fun _ -> step ()) left.Form.terms;
        List.iter (fun _ -> step ()) right.Form.terms;
        Form.compare left right
    end) in
    let stronger (left, left_divisor) (right, right_divisor) =
      step ();
      if Integer.equal left_divisor right_divisor then Form.stronger left right
      else
        let left_bound = Integer.mul left.Form.form.constant right_divisor
        and right_bound = Integer.mul right.Form.form.constant left_divisor in
        step ();
        match Integer.compare left_bound right_bound with
        | 0 -> left.strict || not right.strict
        | order -> order < 0 in
    let directions = ref Directions.empty in
    Array.iteri (fun index (row : Form.constraint_) ->
        step ();
        if not (Form.trivial row) then begin
          List.iter (fun _ -> step ()) row.form.terms;
          let divisor = Form.content row.form in
          let divisor = if Integer.is_zero divisor then Integer.one else divisor in
          let direction = Form.add row.form (Form.constant (Integer.neg row.form.constant)) in
          let direction = if Integer.is_one divisor then direction else Form.divide divisor direction in
          match Directions.find_opt direction !directions with
          | Some (_, previous, previous_divisor) when stronger (previous, previous_divisor) (row, divisor) -> ()
          | _ -> directions := Directions.add direction (index, row, divisor) !directions
        end) originals;
    (* The tableau repairs the least numbered violated slack first. Give
       the largest violations at the origin the lowest numbers. Keep the
       input order for ties and the source index for certificate replay. *)
    let priority (i, (left : Form.constraint_), _) (j, (right : Form.constraint_), _) =
      step ();
      match Integer.compare left.form.constant right.form.constant with
      | 0 -> Int.compare i j
      | order -> order in
    let retained = Directions.fold (fun _ row rows -> step (); row :: rows) !directions []
        |> List.sort priority in
    let rows = Array.of_list (List.map (fun (_, row, _) -> step (); row) retained)
    and origins = Array.of_list (List.map (fun (index, _, _) -> step (); index) retained) in
    {originals; rows; origins} in
  match Search_control.observe control (fun () ->
      Big_natural.with_limits ~max_bits:limits.Linear_weights.max_intermediate_bits ~step run) with
  | selected -> selected
  | exception Big_natural.Limit_exceeded ->
      raise (Linear_weights.Beyond_allowance "generated LRA parallel-row selection exceeds its exact arithmetic allowance")

(* Why the tableau of [variables] variables and [count] rows is not within
   the limits, if it is not. *)
let tableau_excess limits variables count =
  let width value =
    let rec loop bits value = if value = 0 then bits else loop (bits + 1) (value lsr 1) in
    loop 0 value in
  if variables > max_int - count
     || width (max limits.fuel (max variables count)) > limits.weights.max_bits
  then Some "its fuel or dimensions need more bits than its coefficient allowance"
  else
    let slots = variables + count in
    if slots > limits.max_tableau_variables then
      Some (Printf.sprintf "its tableau of %d variables and rows exceeds the limit of %d" slots limits.max_tableau_variables)
    else if slots <> 0 && count > limits.max_fill_terms / slots then
      Some (Printf.sprintf "its tableau may fill more than %d entries" limits.max_fill_terms)
    else None

let admissible ~control ~limits ~variables ~inputs =
  controlled control @@ fun control ->
  validate_limits limits;
  require (variables >= 0) "negative variable count";
  Search_control.step control;
  let count = Array.length inputs in
  if variables > limits.weights.max_variables then
    Error (Printf.sprintf "%d variables exceed its limit of %d" variables limits.weights.max_variables)
  else if count > limits.weights.max_inputs then
    Error (Printf.sprintf "%d rows exceed its limit of %d" count limits.weights.max_inputs)
  else if variables > max_int - count then Error "its dimensions overflow"
  else
    let terms = ref 0 in
    let fits value = Big_natural.bit_length (Big_integer.magnitude value) <= limits.weights.max_bits in
    let wide = Error (Printf.sprintf "a coefficient exceeds %d bits" limits.weights.max_bits) in
    let rec sparse = function
      | [] -> Ok ()
      | (_, coefficient) :: rest ->
          Search_control.step control;
          if !terms = limits.weights.max_terms then
            Error (Printf.sprintf "the rows have more than %d terms" limits.weights.max_terms)
          else (incr terms; if fits coefficient then sparse rest else wide) in
    let rec scan index =
      if index = count then Ok ()
      else begin
        Search_control.step control;
        let input : Linear_form.constraint_ = inputs.(index) in
        if not (fits input.form.constant) then wide
        else Result.bind (sparse input.form.terms) (fun () -> scan (index + 1))
      end in
    Result.bind (scan 0) (fun () ->
        match tableau_excess limits variables count with
        | None -> Ok ()
        | Some _ ->
            let selected = select_parallel ~control ~limits:limits.weights ~variables ~inputs in
            match tableau_excess limits variables (Array.length selected.rows) with
            | None -> Ok ()
            | Some excess -> Error excess)

module Make (Native : Backend) = struct
  let proposal ~control ~limits ~variables ~inputs =
    controlled control @@ fun control ->
    validate_limits limits;
    require (variables >= 0) "negative variable count";
    let selected = select_parallel ~control ~limits:limits.weights ~variables ~inputs in
    let inputs = selected.rows and originals = selected.originals in
    let count = Array.length inputs in
    capacity (variables <= max_int - count) "generated LRA tableau size exceeds the machine range";
    let slots = variables + count in
    capacity (slots <= limits.max_tableau_variables) "generated LRA tableau exceeds its variable allowance";
    capacity (slots = 0 || count <= limits.max_fill_terms / slots)
      "generated LRA tableau exceeds its possible sparse-fill allowance";
    let step = Work_budget.step in
    if Array.length originals <> count && Search_control.has_trace control then
      Search_control.report control ~engine:"arith"
        (Printf.sprintf "generated LRA rows: %d of %d original constraints retained" count (Array.length originals));
    let integer value = Big_integer.to_z ~step value in
    let run () =
      let natural = Graded_rational.natural_of_index in
      let constraints = Array.to_list (Array.map (fun (input : Linear_form.constraint_) ->
          step ();
          let form = List.map (fun (variable, coefficient) ->
              step ();
              natural (Linear_form.Variable.to_int variable),
              Graded_rational.negate (Graded_rational.from_integer (integer coefficient))) input.form.terms in
          {Native.form; strict = input.strict; bound = Graded_rational.from_integer (integer input.form.constant)}) inputs) in
      let trail = List.init count (fun index -> step (); Native.Positive (natural index)) in
      let atoms = Native.Arrays.of_list constraints in
      let result = Native.propose_rational (natural limits.fuel) (natural variables) atoms trail in
      match result with
      | Native.Logic.Propositional.CNF.Verdict.(Unknown | Consistent _) -> None
      | Native.Logic.Propositional.CNF.Verdict.Conflict (clause, certificate) ->
          let index value =
            match Graded_rational.natural_index value with
            | Some index when index >= 0 && index < count -> index
            | _ -> raise (Linear_weights.Invalid_certificate "generated LRA returned an ID outside the exact input map") in
          let mentioned = Array.make count false in
          let rec clause_ids seen = function
            | [] -> ()
            | literal :: rest ->
                step ();
                capacity (seen < limits.weights.max_weights) "generated LRA conflict clause exceeds its entry allowance";
                (match literal with
                 | Native.Negative value -> mentioned.(index value) <- true
                 | Native.Positive _ -> raise (Linear_weights.Invalid_certificate "generated LRA conflict clause contains a positive literal"));
                clause_ids (seen + 1) rest in
          clause_ids 0 clause;
          let rec decode seen acc = function
            | [] -> List.rev acc
            | (weight, literal) :: rest ->
                step ();
                capacity (seen < limits.weights.max_weights) "generated LRA certificate exceeds its entry allowance";
                let at = match literal with
                  | Native.Positive value -> index value
                  | Native.Negative _ -> raise (Linear_weights.Invalid_certificate "generated LRA weight uses a negative input literal") in
                require mentioned.(at) "generated LRA weight is not negated by its conflict clause";
                let numerator = Graded_rational.numerator weight
                and denominator = Graded_rational.integer_of_natural (Graded_rational.denominator weight) in
                require (Z.sign numerator >= 0 && Z.sign denominator > 0) "generated LRA returned a negative or nonfinite weight";
                capacity (Z.numbits numerator <= limits.weights.max_bits && Z.numbits denominator <= limits.weights.max_bits)
                  "generated LRA weight exceeds its magnitude allowance";
                decode (seen + 1) ((selected.origins.(at), weight) :: acc) rest in
          let weights = decode 0 [] certificate in
          match Linear_weights.of_weights ~control ~limits:limits.weights ~variables ~inputs:originals weights with
          | Linear_certificate.Absurd certificate -> Some certificate
          | Linear_certificate.Cases _ -> Internal_error.violated "simplex certificates carry no case split" in
    let size = Linear_form.size inputs and entries = count * slots in
    match Search_control.bounded_proposal ~charge:(1 + size + entries)
        ~allowance:(search_allowance ~fuel:limits.fuel ~slots ~entries ~size) control (fun () ->
        Solver_control.with_charge ~charge:Work_budget.charge (fun () ->
            Graded_rational.with_limits ~max_bits:limits.weights.max_bits
              ~max_intermediate_bits:limits.weights.max_intermediate_bits ~step (fun () ->
                Big_natural.with_limits ~max_bits:limits.weights.max_intermediate_bits ~step run))) with
    | Some result -> result
    | None ->
        if Search_control.has_trace control then
          Search_control.report control ~engine:"arith" "generated LRA proposal exhausted its local work allowance";
        None
    | exception Graded_rational.Limit_exceeded | exception Big_natural.Limit_exceeded ->
        raise (Linear_weights.Beyond_allowance "generated LRA proposal exceeds its exact scalar allowance")
end
