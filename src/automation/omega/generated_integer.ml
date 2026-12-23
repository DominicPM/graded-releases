[@@@warning "+4"]

(** Generated integer search proposal and exact certificate translation. *)

module Native = Graded_solvers.Integers
module Linear = Native.Algebra.LinearInequalities
module Search = Linear.Integer.Search
module F = Linear_form
module C = Linear_certificate
module Integer = Big_integer

exception Invalid_certificate of string

type result =
  | Refuted of C.refutation
  | Gave_up of string

let invalid message = raise (Invalid_certificate message)

(* A number of the attempt beyond its own allowance: the attempt gives up,
   while the request's budgets end the method as ever. *)
exception Beyond_allowance of string

let natural value =
  if value < 0 then invalid "a negative value cannot be a generated natural";
  Graded_rational.natural_of_small value

let index what value =
  match Graded_rational.natural_index value with
  | Some value when value >= 0 -> value
  | _ -> invalid (what ^ " exceeds the machine index range")

let host_integer step value =
  if Big_natural.bit_length (Integer.magnitude value) > 4096 then
    raise (Beyond_allowance "generated integer search exceeds its coefficient allowance");
  Integer.to_z ~step value

let source_integer step value =
  if Z.numbits value > 8193 then
    raise (Beyond_allowance "generated integer certificate exceeds its intermediate allowance");
  Integer.of_z ~step value

let generated_constraint ~number step (constraint_ : F.constraint_) =
  let form = List.map (fun (variable, coefficient) ->
      number variable,
      Graded_rational.negate_integer (host_integer step coefficient))
      constraint_.form.terms in
  {Linear.Sparse.Certificate.form; strict = constraint_.strict;
   bound = host_integer step constraint_.form.constant}

let form_of_sparse step terms constant =
  F.make (List.map (fun (variable, coefficient) ->
      F.Variable.of_int (index "a generated variable" variable),
      source_integer step coefficient) terms) constant

(* Match the established omega admission bounds.  One generated attempt keeps
   an explicit local work allowance below the ordinary caller budget, while
   leaving enough room for the extra nonnegativity rows introduced by natural
   arithmetic reflection. *)
let maximum_cases = 256
let maximum_rows = 20000
let maximum_generated_work = 100000

(* A sparse identifier need not be a suitable array index. Number only
   variables seen in the input, in order of first occurrence. *)
let find_model ~step inputs =
  let indices = Hashtbl.create 16 in
  let number v =
    match Hashtbl.find_opt indices v with
    | Some i -> i
    | None ->
        let i = natural (Hashtbl.length indices) in
        Hashtbl.add indices v i;
        i in
  (* Charge the caller once per block of scalar and recursion steps.
     A private limit bounds even a single very wide row. *)
  let remaining = ref maximum_generated_work in
  let charge count =
    if count > !remaining then raise (Beyond_allowance "integer model search");
    remaining := !remaining - count;
    step () in
  let tick = Solver_control.step in
  let run () =
    let rows = Array.to_list (Array.map (fun form ->
        tick (); generated_constraint ~number tick {F.form; strict = false}) inputs) in
    (* Revisit constraints that a later repair may have invalidated. *)
    Native.model_natural (natural (2 * Array.length inputs))
      (natural (Hashtbl.length indices)) rows in
  try Solver_control.with_charge ~charge (fun () ->
      Graded_rational.with_limits ~max_bits:4096 ~max_intermediate_bits:8193
        ~step:tick run)
  with Beyond_allowance _ | Graded_rational.Limit_exceeded -> false

let limits : Search.Driver.integer_search_limits = {
  unary_fuel = natural maximum_cases;
  pugh_cases = natural maximum_cases;
  pugh_constraints = natural maximum_rows;
  dark_pair_fuel = natural maximum_rows;
  dark_table_rows = natural maximum_rows;
  real_fuel = natural maximum_rows;
  branch_elimination_fuel = natural maximum_rows;
}

(* The rows a generated tree may refer back to, by position: a branch of a
   split extends its own copy, so the table is persistent, and a reference
   is read in logarithmic time. *)
module Rows = Map.Make (Int)

let translate poll inputs tree =
  let builder = C.builder () in
  let push (rows, count) row = (Rows.add count row rows, count + 1) in
  let source = Array.fold_left push (Rows.empty, 0)
      (Array.mapi (fun position fact -> C.hypothesis builder position fact) inputs) in
  let next_hypothesis = ref (Array.length inputs) in
  let fresh_hypothesis fact =
    if !next_hypothesis = max_int then invalid "generated split numbering is exhausted";
    let position = !next_hypothesis in
    incr next_hypothesis;
    C.hypothesis builder position fact, position in
  let leaf table trace =
    let rec steps table = function
      | [] -> invalid "a generated integer refutation has an empty leaf"
      | (instruction : Linear.Integer.Certificate.certificate_step) :: rest ->
          let parts = List.filter_map (fun (part : Native.weighted_reference) ->
              let weight = source_integer poll part.weight in
              if Integer.is_zero weight then None
              else
                let reference = index "a generated row reference" part.reference in
                match Rows.find_opt reference (fst table) with
                | Some certificate -> Some (weight, certificate)
                | None -> invalid "a generated integer row reference is not backward")
              instruction.parts in
          if List.is_empty parts then
            invalid "a generated integer combination has no positive part";
          let combined =
            try C.combine builder
                ~slack:(source_integer poll instruction.slack) parts
            with Invalid_argument message -> invalid message in
          let divisor = source_integer poll instruction.divisor in
          let derived =
            if Integer.is_one divisor then combined
            else
              try C.tighten builder divisor combined
              with Invalid_argument message -> invalid message in
          if List.is_empty rest then C.Absurd derived
          else steps (push table derived) rest in
    steps table trace in
  let rec go table = function
    | Linear.Integer.Split.Leaf trace -> leaf table trace
    | Linear.Integer.Split.Split (terms, bound, lower, upper) ->
        let bound = source_integer poll bound in
        let expression = form_of_sparse poll terms Integer.zero in
        let below_fact =
          {F.form = form_of_sparse poll
               (List.map (fun (variable, coefficient) -> variable,
                    Z.neg coefficient) terms)
               bound;
           strict = false} in
        let above_fact =
          {F.form = form_of_sparse poll terms
               (Integer.neg (Integer.add bound Integer.one));
           strict = false} in
        let below, below_id = fresh_hypothesis below_fact in
        let above, above_id = fresh_hypothesis above_fact in
        C.Cases {
          form = expression;
          bound;
          below = below_id;
          above = above_id;
          if_below = go (push table below) lower;
          if_above = go (push table above) upper;
        } in
  go source tree

let beyond control reason =
  Search_control.report control ~engine:"omega generated" reason;
  Gave_up reason

let refute ~control ~variables inputs =
  if variables < 0 then invalid_arg "Generated_integer.refute: negative variable count";
  if Array.exists (fun (constraint_ : F.constraint_) -> constraint_.strict) inputs then
    invalid_arg "Generated_integer.refute: strict input was not discretely normalized";
  let step = Work_budget.step in
  let run () =
    let rows = Array.to_list (Array.map (fun constraint_ ->
        step (); generated_constraint ~number:(fun v -> natural (F.Variable.to_int v)) step constraint_) inputs) in
    let variables = List.init variables (fun variable -> step (); natural variable) in
    let answer = Native.search_natural limits variables rows in
    match answer with
    | Search.Result.GaveUp ->
        let reason = "the checked integer driver did not refute within its supported bounded search" in
        Search_control.report control ~engine:"omega generated" reason;
        Gave_up reason
    | Search.Result.Satisfiable _ ->
        let reason = "the checked integer driver found a satisfying assignment, which proof search does not accept" in
        Search_control.report control ~engine:"omega generated" reason;
        Gave_up reason
    | Search.Result.Refuted tree ->
        if not (Native.check_tree_natural rows tree) then
          invalid "the generated integer tree failed its exact native checker";
        Refuted (translate step inputs tree) in
  match Search_control.bounded_proposal ~allowance:maximum_generated_work
      ~charge:(1 + variables + F.size inputs) control (fun () ->
        Solver_control.with_charge ~charge:Work_budget.charge (fun () ->
          Graded_rational.with_limits ~max_bits:4096 ~max_intermediate_bits:8193
            ~step (fun () ->
              Big_natural.with_limits ~max_bits:8193 ~step run)))
  with
  | Some result -> result
  | None ->
      beyond control (Printf.sprintf "the generated integer search spent its allowance of %d steps" maximum_generated_work)
  | exception Beyond_allowance reason -> beyond control reason
  | exception Graded_rational.Limit_exceeded | exception Big_natural.Limit_exceeded ->
      beyond control "generated integer search exceeds its exact scalar allowance"
