[@@@warning "+4"]

type problem = {
  rows : (int * float) array array;
  bounds : float array;
  cost : (int * float) array;
}

type answer = Infeasible of (int * float) list | Optimal of int list | Unknown

(* {1 Tolerances}

   The data of the programmes this serves are decimals of a few digits, so
   absolute tolerances near the square root of the machine epsilon's square
   are used, relative to the magnitude of what they compare. *)

let primal_tolerance = 1e-9
let dual_tolerance = 1e-9
let pivot_tolerance = 1e-9
let support_tolerance = 1e-11
let singular_tolerance = 1e-11
let refactor_interval = 100
let stalling_limit = 50
let enlargements = 3

(* Work is charged at one step for each 64 floating-point operations. *)
let charge operations = if operations >= 64 then Solver_control.charge (operations / 64)

(* {1 Sparse LU factors of a basis}

   A basis has one column for each slot. Its factors record the elimination
   steps in order: step [t] pivots on row [p_t] and slot [q_t], subtracts
   multiples [l_i] of the pivot row from the rows [i] still active, and
   leaves the pivot row's remaining entries, in slots pivoted later, as a
   row of U. Column singletons are pivoted first, then row singletons, which
   need no elimination and make no fill, and what remains is factorised
   densely with partial pivoting. *)

type factors = {
  pivot_rows : int array;
  pivot_slots : int array;
  pivots : float array;
  multipliers : (int * float) array array;
  upper : (int * float) array array;
}

exception Singular

let factorise size (columns : (int * float) array array) =
  let row_entries = Array.make size [] in
  Array.iteri (fun slot column ->
      Array.iter (fun (row, value) -> row_entries.(row) <- (slot, value) :: row_entries.(row)) column) columns;
  let row_active = Array.make size true and slot_active = Array.make size true in
  let column_count = Array.map Array.length columns and row_count = Array.map List.length row_entries in
  let steps = ref [] in
  let record row slot pivot multipliers upper = steps := (row, slot, pivot, multipliers, upper) :: !steps in
  let column_singletons = Queue.create () and row_singletons = Queue.create () in
  Array.iteri (fun slot count -> if count = 1 then Queue.add slot column_singletons) column_count;
  Array.iteri (fun row count -> if count = 1 then Queue.add row row_singletons) row_count;
  let deactivate_row row =
    row_active.(row) <- false;
    List.iter (fun (slot, _) ->
        if slot_active.(slot) then begin
          column_count.(slot) <- column_count.(slot) - 1;
          if column_count.(slot) = 1 then Queue.add slot column_singletons
        end) row_entries.(row) in
  let deactivate_slot slot =
    slot_active.(slot) <- false;
    Array.iter (fun (row, _) ->
        if row_active.(row) then begin
          row_count.(row) <- row_count.(row) - 1;
          if row_count.(row) = 1 then Queue.add row row_singletons
        end) columns.(slot) in
  let rec singletons () =
    if not (Queue.is_empty column_singletons) then begin
      let slot = Queue.pop column_singletons in
      (if slot_active.(slot) && column_count.(slot) = 1 then
         match Array.find_opt (fun (row, _) -> row_active.(row)) columns.(slot) with
         | Some (row, pivot) when Float.abs pivot > singular_tolerance ->
             let upper = List.filter (fun (other, _) -> other <> slot && slot_active.(other)) row_entries.(row) in
             record row slot pivot [||] (Array.of_list upper);
             slot_active.(slot) <- false;
             deactivate_row row
         | Some _ | None -> ());
      singletons ()
    end
    else if not (Queue.is_empty row_singletons) then begin
      let row = Queue.pop row_singletons in
      (if row_active.(row) && row_count.(row) = 1 then
         match List.find_opt (fun (slot, _) -> slot_active.(slot)) row_entries.(row) with
         | Some (slot, pivot) when Float.abs pivot > singular_tolerance ->
             let multipliers = Array.of_list (List.filter_map (fun (other, value) ->
                 if other <> row && row_active.(other) then Some (other, value /. pivot) else None)
                 (Array.to_list columns.(slot))) in
             record row slot pivot multipliers [||];
             row_active.(row) <- false;
             deactivate_slot slot
         | Some _ | None -> ());
      singletons ()
    end in
  singletons ();
  (* The kernel left by the singletons, factorised densely. *)
  let kernel_rows = List.filter (fun row -> row_active.(row)) (List.init size Fun.id) |> Array.of_list in
  let kernel_slots = List.filter (fun slot -> slot_active.(slot)) (List.init size Fun.id) |> Array.of_list in
  let order = Array.length kernel_rows in
  if Array.length kernel_slots <> order then raise Singular;
  let local = Array.make size (-1) in
  Array.iteri (fun index row -> local.(row) <- index) kernel_rows;
  let dense = Array.make_matrix order order 0.0 in
  Array.iteri (fun j slot ->
      Array.iter (fun (row, value) -> if local.(row) >= 0 then dense.(local.(row)).(j) <- value) columns.(slot))
    kernel_slots;
  charge (order * order * order / 3);
  let done_rows = Array.make order false in
  for j = 0 to order - 1 do
    let best = ref (-1) and magnitude = ref 0.0 in
    for i = 0 to order - 1 do
      if not done_rows.(i) && Float.abs dense.(i).(j) > !magnitude then begin
        best := i; magnitude := Float.abs dense.(i).(j)
      end
    done;
    if !best < 0 || !magnitude <= singular_tolerance then raise Singular;
    let p = !best in
    let pivot = dense.(p).(j) in
    done_rows.(p) <- true;
    let multipliers = ref [] in
    for i = 0 to order - 1 do
      if not done_rows.(i) && dense.(i).(j) <> 0.0 then begin
        let l = dense.(i).(j) /. pivot in
        multipliers := (kernel_rows.(i), l) :: !multipliers;
        for c = j + 1 to order - 1 do
          let u = dense.(p).(c) in
          if u <> 0.0 then dense.(i).(c) <- dense.(i).(c) -. l *. u
        done
      end
    done;
    let upper = ref [] in
    for c = order - 1 downto j + 1 do
      if dense.(p).(c) <> 0.0 then upper := (kernel_slots.(c), dense.(p).(c)) :: !upper
    done;
    record kernel_rows.(p) kernel_slots.(j) pivot (Array.of_list !multipliers) (Array.of_list !upper)
  done;
  let steps = Array.of_list (List.rev !steps) in
  if Array.length steps <> size then raise Singular;
  { pivot_rows = Array.map (fun (row, _, _, _, _) -> row) steps;
    pivot_slots = Array.map (fun (_, slot, _, _, _) -> slot) steps;
    pivots = Array.map (fun (_, _, pivot, _, _) -> pivot) steps;
    multipliers = Array.map (fun (_, _, _, multipliers, _) -> multipliers) steps;
    upper = Array.map (fun (_, _, _, _, upper) -> upper) steps }

(* Solve [B z = a] for a right side by rows, giving [z] by slots; [a] is
   overwritten. *)
let forward factors a =
  let size = Array.length factors.pivots in
  Array.iteri (fun step multipliers ->
      let value = a.(factors.pivot_rows.(step)) in
      if value <> 0.0 then Array.iter (fun (row, l) -> a.(row) <- a.(row) -. l *. value) multipliers)
    factors.multipliers;
  let z = Array.make size 0.0 in
  for step = size - 1 downto 0 do
    let sum = ref a.(factors.pivot_rows.(step)) in
    Array.iter (fun (slot, u) -> sum := !sum -. u *. z.(slot)) factors.upper.(step);
    z.(factors.pivot_slots.(step)) <- !sum /. factors.pivots.(step)
  done;
  z

(* Solve [B^T y = e] for a right side by slots, giving [y] by rows; [e] is
   overwritten. *)
let backward factors e =
  let size = Array.length factors.pivots in
  let y = Array.make size 0.0 in
  for step = 0 to size - 1 do
    let w = e.(factors.pivot_slots.(step)) /. factors.pivots.(step) in
    if w <> 0.0 then Array.iter (fun (slot, u) -> e.(slot) <- e.(slot) -. u *. w) factors.upper.(step);
    y.(factors.pivot_rows.(step)) <- w
  done;
  for step = size - 1 downto 0 do
    let multipliers = factors.multipliers.(step) in
    if Array.length multipliers > 0 then begin
      let sum = ref 0.0 in
      Array.iter (fun (row, l) -> sum := !sum +. l *. y.(row)) multipliers;
      let row = factors.pivot_rows.(step) in
      y.(row) <- y.(row) -. !sum
    end
  done;
  y

(* {1 The programme in bounded form}

   Variables [0 .. n-1] are the programme's own and [n + k] is the slack of
   the [k]th row with more than one variable, so that row [k] states
   [A_k · x - s_k = 0]. Each variable is boxed: a bound the programme lacks
   is artificial, and comes from no row. *)

(* A bound comes from row [source], whose coefficient of the variable is
   [rate]: 1 for a slack variable. *)
type bound = { mutable value : float; mutable source : int; mutable rate : float; mutable artificial : bool }

type form = {
  variables : int;
  structural_rows : (int * float) array array;
  structural_columns : (int * float) array array;
  lower : bound array;
  upper : bound array;
  cost : float array;
}

exception Conflict of (int * float) list

(* The sum of the coefficients of each variable of a row, without zeros. *)
let merged terms =
  let table = Hashtbl.create (Array.length terms) in
  Array.iter (fun (variable, coefficient) ->
      if variable < 0 then invalid_arg "Graded_lp.solve: a negative variable";
      Hashtbl.replace table variable (coefficient +. Option.value (Hashtbl.find_opt table variable) ~default:0.0))
    terms;
  Hashtbl.fold (fun variable coefficient acc -> if coefficient = 0.0 then acc else (variable, coefficient) :: acc) table []
  |> List.sort compare |> Array.of_list

let normalise (problem : problem) =
  if Array.length problem.rows <> Array.length problem.bounds then
    invalid_arg "Graded_lp.solve: the rows and the bounds differ in number";
  let rows = Array.map merged problem.rows and cost = merged problem.cost in
  let width = Array.fold_left (fun width terms ->
      Array.fold_left (fun width (variable, _) -> max width (variable + 1)) width terms) 0 (Array.append rows [| cost |]) in
  let unbounded () = { value = 0.0; source = -1; rate = 1.0; artificial = true } in
  let lower = Array.init width (fun _ -> unbounded ()) and upper = Array.init width (fun _ -> unbounded ()) in
  let structural = ref [] in
  Array.iteri (fun index terms ->
      let bound = problem.bounds.(index) in
      match terms with
      | [||] -> if bound < -.primal_tolerance then raise (Conflict [ (index, 1.0) ])
      | [| (variable, coefficient) |] ->
          let limit = bound /. coefficient in
          if coefficient > 0.0 then begin
            let held = upper.(variable) in
            if held.artificial || limit < held.value then begin
              held.value <- limit; held.source <- index; held.rate <- coefficient; held.artificial <- false
            end
          end
          else begin
            let held = lower.(variable) in
            if held.artificial || limit > held.value then begin
              held.value <- limit; held.source <- index; held.rate <- coefficient; held.artificial <- false
            end
          end
      | _ -> structural := (index, terms) :: !structural)
    rows;
  for variable = 0 to width - 1 do
    let low = lower.(variable) and high = upper.(variable) in
    if not low.artificial && not high.artificial
       && low.value > high.value +. primal_tolerance *. (1.0 +. Float.abs high.value) then
      raise (Conflict (List.sort compare [ (low.source, 1.0 /. Float.abs low.rate); (high.source, 1.0 /. Float.abs high.rate) ]))
  done;
  let structural = Array.of_list (List.rev !structural) in
  let count = Array.length structural in
  let total = width + count in
  let lower = Array.append lower (Array.init count (fun _ -> unbounded ())) in
  let upper = Array.append upper (Array.map (fun (index, _) ->
      { value = problem.bounds.(index); source = index; rate = 1.0; artificial = false }) structural) in
  let columns = Array.make width [] in
  Array.iteri (fun k (_, terms) ->
      Array.iter (fun (variable, coefficient) -> columns.(variable) <- (k, coefficient) :: columns.(variable)) terms)
    structural;
  let costs = Array.make total 0.0 in
  Array.iter (fun (variable, coefficient) -> costs.(variable) <- coefficient) cost;
  { variables = width; structural_rows = Array.map snd structural;
    structural_columns = Array.map (fun column -> Array.of_list (List.rev column)) columns;
    lower; upper; cost = costs }

(* Artificial bounds far outside the data: a million times its largest
   bound, then a thousand times more at each enlargement. *)
let box form scale =
  Array.iter (fun bound -> if bound.artificial then bound.value <- -.scale) form.lower;
  Array.iter (fun bound -> if bound.artificial then bound.value <- scale) form.upper

let data_scale form =
  let largest = ref 1.0 in
  Array.iter (fun bound -> if not bound.artificial then largest := Float.max !largest (Float.abs bound.value))
    (Array.append form.lower form.upper);
  1e6 *. !largest

(* A small deterministic perturbation of each cost of a programme's own
   variables, pushing it away from zero in the direction of its sign. *)
let perturbed form =
  let state = ref 0x2545F491 in
  let next () = state := (!state * 1103515245 + 12345) land 0x3FFFFFFF; float_of_int !state /. float_of_int 0x3FFFFFFF in
  Array.mapi (fun variable cost ->
      if variable >= form.variables then cost
      else
        let size = 1e-7 *. (1.0 +. Float.abs cost) *. (0.5 +. 0.5 *. next ()) in
        if cost < 0.0 then cost -. size else cost +. size) form.cost

(* {1 The dual simplex method} *)

type state = {
  form : form;
  costs : float array;
  basis : int array;
  slot : int array;
  raised : bool array;
  values : float array;
  reduced : float array;
  weights : float array;
  mutable factors : factors;
  mutable etas : (int * float * (int * float) array) list;
  mutable eta_count : int;
}

let rows_of state = Array.length state.basis

let column form variable =
  if variable < form.variables then form.structural_columns.(variable)
  else [| (variable - form.variables, -1.0) |]

let resting state variable =
  if state.raised.(variable) then state.form.upper.(variable).value else state.form.lower.(variable).value

let solve_forward state a =
  let z = forward state.factors a in
  List.iter (fun (r, pivot, entries) ->
      let zr = z.(r) /. pivot in
      z.(r) <- zr;
      if zr <> 0.0 then Array.iter (fun (slot, value) -> if slot <> r then z.(slot) <- z.(slot) -. value *. zr) entries)
    (List.rev state.etas);
  charge (4 * rows_of state);
  z

let solve_backward state e =
  List.iter (fun (r, pivot, entries) ->
      let sum = ref e.(r) in
      Array.iter (fun (slot, value) -> if slot <> r then sum := !sum -. value *. e.(slot)) entries;
      e.(r) <- !sum /. pivot)
    state.etas;
  charge (4 * rows_of state);
  backward state.factors e

(* Recompute the factors, the duals and reduced costs, choose for each
   nonbasic variable the bound its reduced cost asks for, and recompute the
   basic values from the nonbasic ones. *)
let refactor state =
  let m = rows_of state in
  state.factors <- factorise m (Array.map (column state.form) state.basis);
  state.etas <- [];
  state.eta_count <- 0;
  let duals = solve_backward state (Array.map (fun variable -> state.costs.(variable)) state.basis) in
  let total = Array.length state.costs in
  for variable = 0 to total - 1 do
    if state.slot.(variable) < 0 then begin
      let dot = Array.fold_left (fun sum (row, value) -> sum +. duals.(row) *. value) 0.0 (column state.form variable) in
      let d = state.costs.(variable) -. dot in
      state.reduced.(variable) <- d;
      if d < -.dual_tolerance then state.raised.(variable) <- true
      else if d > dual_tolerance then state.raised.(variable) <- false
    end
    else state.reduced.(variable) <- 0.0
  done;
  let right = Array.make m 0.0 in
  for variable = 0 to total - 1 do
    if state.slot.(variable) < 0 then begin
      let x = resting state variable in
      if x <> 0.0 then Array.iter (fun (row, value) -> right.(row) <- right.(row) -. value *. x) (column state.form variable)
    end
  done;
  let basic = solve_forward state right in
  Array.iteri (fun slot variable -> state.values.(variable) <- basic.(slot)) state.basis

(* The primal infeasibility of a basic variable: positive below its lower
   bound, negative above its upper one, zero within them. *)
let infeasibility state variable =
  let x = state.values.(variable) in
  let low = state.form.lower.(variable).value and high = state.form.upper.(variable).value in
  if x < low -. primal_tolerance *. (1.0 +. Float.abs low) then low -. x
  else if x > high +. primal_tolerance *. (1.0 +. Float.abs high) then high -. x
  else 0.0

let leaving state ~bland =
  let best = ref None in
  Array.iteri (fun slot variable ->
      let delta = infeasibility state variable in
      if delta <> 0.0 then
        let score = if bland then -.float_of_int variable else delta *. delta /. state.weights.(slot) in
        match !best with
        | Some (_, _, held) when held >= score -> ()
        | Some _ | None -> best := Some (slot, delta, score))
    state.basis;
  Option.map (fun (slot, delta, _) -> (slot, delta)) !best

(* The pivot row [alpha_j = rho · column j] of every nonbasic variable. *)
let pivot_row state rho =
  let form = state.form in
  let alpha = Array.make (Array.length state.costs) 0.0 in
  let work = ref 0 in
  Array.iteri (fun k weight ->
      if weight <> 0.0 then begin
        let terms = form.structural_rows.(k) in
        work := !work + Array.length terms;
        Array.iter (fun (variable, value) -> alpha.(variable) <- alpha.(variable) +. weight *. value) terms;
        alpha.(form.variables + k) <- -.weight
      end) rho;
  charge (2 * !work);
  Array.iteri (fun variable slot -> if slot >= 0 then alpha.(variable) <- 0.0) state.slot;
  alpha

(* The variables that can repair a basic variable [delta] below its lower
   bound (or above its upper one, for a negative [delta]): a variable
   whose move relieves it and that is free to move that way. *)
let candidate state alpha delta variable =
  let a = alpha.(variable) in
  state.slot.(variable) < 0 && Float.abs a > pivot_tolerance
  && state.form.lower.(variable).value < state.form.upper.(variable).value
  && (let rises = (a < 0.0) = (delta > 0.0) in
      if rises then not state.raised.(variable) else state.raised.(variable))

(* Harris's ratio test: the largest step any candidate allows with the
   tolerance, then the largest pivot among the candidates within it; under
   Bland's rule, the least candidate within the least ratio. *)
let entering state alpha delta ~bland =
  let total = Array.length state.costs in
  let ratio variable = Float.abs state.reduced.(variable) /. Float.abs alpha.(variable) in
  let limit = ref Float.infinity in
  for variable = 0 to total - 1 do
    if candidate state alpha delta variable then
      limit := Float.min !limit ((Float.abs state.reduced.(variable) +. dual_tolerance) /. Float.abs alpha.(variable))
  done;
  if !limit = Float.infinity then None
  else begin
    let chosen = ref None in
    for variable = 0 to total - 1 do
      if candidate state alpha delta variable && ratio variable <= !limit then
        match !chosen with
        | Some _ when bland -> ()
        | Some held when Float.abs alpha.(held) >= Float.abs alpha.(variable) -> ()
        | Some _ | None -> chosen := Some variable
    done;
    !chosen
  end

let source_of bound = if bound.artificial then None else Some bound.source

(* The Farkas combination of the row of the basic variable [leaving] that
   nothing can repair, by the weights of the rows it combines. The row reads
   [x_leaving + sum_j alpha_j x_j = 0]; the bound [leaving] violates weighs
   1, and the bound at which each variable of the row rests weighs
   [|alpha_j|], a row's weight being its bound's divided by the magnitude of
   the variable's coefficient there. [None] when one of the bounds is
   artificial. *)
let farkas state leaving delta alpha =
  let form = state.form in
  let largest = Array.fold_left (fun m a -> Float.max m (Float.abs a)) 0.0 alpha in
  let weighed bound weight = if bound.artificial then None else Some (bound.source, weight /. Float.abs bound.rate) in
  let own = if delta > 0.0 then form.lower.(leaving) else form.upper.(leaving) in
  let terms = ref [ weighed own 1.0 ] in
  Array.iteri (fun variable a ->
      if state.slot.(variable) < 0 && Float.abs a > support_tolerance *. largest then
        let upper_side = (a < 0.0) = (delta > 0.0) in
        terms := weighed (if upper_side then form.upper.(variable) else form.lower.(variable)) (Float.abs a) :: !terms)
    alpha;
  if List.exists Option.is_none !terms then None
  else begin
    let table = Hashtbl.create 64 in
    List.iter (fun (row, weight) ->
        Hashtbl.replace table row (weight +. Option.value (Hashtbl.find_opt table row) ~default:0.0))
      (List.filter_map Fun.id !terms);
    Some (List.sort compare (Hashtbl.fold (fun row weight acc -> (row, weight) :: acc) table []))
  end

(* The rows of the bounds at which the nonbasic variables rest. *)
let tight state =
  let rows = ref [] in
  Array.iteri (fun variable slot ->
      if slot < 0 then
        let bound = if state.raised.(variable) then state.form.upper.(variable) else state.form.lower.(variable) in
        Option.iter (fun row -> rows := row :: !rows) (source_of bound))
    state.slot;
  List.sort_uniq compare !rows

let pivot state ~slot:r ~entering:q ~delta ~alpha ~column =
  let leaving = state.basis.(r) in
  let pivot = column.(r) in
  (* The leaving variable moves by [delta] to its bound, and every basic
     variable falls by [theta] times its entry of the entering column. *)
  let theta = -.delta /. pivot in
  Array.iteri (fun slot variable ->
      let a = column.(slot) in
      if a <> 0.0 then state.values.(variable) <- state.values.(variable) -. theta *. a) state.basis;
  state.values.(q) <- resting state q +. theta;
  let dual = state.reduced.(q) /. pivot in
  Array.iteri (fun variable a ->
      if a <> 0.0 && state.slot.(variable) < 0 then state.reduced.(variable) <- state.reduced.(variable) -. dual *. a)
    alpha;
  state.reduced.(q) <- 0.0;
  state.reduced.(leaving) <- -.dual;
  state.raised.(leaving) <- delta < 0.0;
  state.basis.(r) <- q;
  state.slot.(q) <- r;
  state.slot.(leaving) <- -1;
  state.values.(leaving) <- resting state leaving;
  (* Dual Devex reference weights. *)
  let weight = state.weights.(r) in
  Array.iteri (fun slot a ->
      if slot <> r && a <> 0.0 then
        state.weights.(slot) <- Float.max state.weights.(slot) (a /. pivot *. (a /. pivot) *. weight)) column;
  state.weights.(r) <- Float.max (weight /. (pivot *. pivot)) 1.0;
  let entries = ref [] in
  Array.iteri (fun slot a -> if a <> 0.0 then entries := (slot, a) :: !entries) column;
  state.etas <- (r, pivot, Array.of_list !entries) :: state.etas;
  state.eta_count <- state.eta_count + 1;
  Float.abs (dual *. delta)

exception Answer of answer

let run ~iterations form =
  let m = Array.length form.structural_rows in
  let total = form.variables + m in
  let costs = perturbed form in
  let basis = Array.init m (fun k -> form.variables + k) in
  let slot = Array.init total (fun variable -> if variable >= form.variables then variable - form.variables else -1) in
  let state = {
    form; costs; basis; slot; raised = Array.init total (fun variable -> costs.(variable) < 0.0);
    values = Array.make total 0.0; reduced = Array.make total 0.0; weights = Array.make m 1.0;
    factors = { pivot_rows = [||]; pivot_slots = [||]; pivots = [||]; multipliers = [||]; upper = [||] };
    etas = []; eta_count = 0 } in
  let scale = ref (data_scale form) in
  box form !scale;
  let enlarged = ref 0 in
  let enlarge () =
    if !enlarged >= enlargements then false
    else begin
      incr enlarged;
      scale := !scale *. 1e3;
      box form !scale;
      true
    end in
  refactor state;
  let stalled = ref 0 and bland = ref false in
  let finish () =
    (* An optimum resting on an artificial bound may lie outside the box. *)
    let artificial = ref false in
    Array.iteri (fun variable position ->
        if position < 0 && Float.abs state.reduced.(variable) > dual_tolerance then
          let bound = if state.raised.(variable) then form.upper.(variable) else form.lower.(variable) in
          if bound.artificial then artificial := true) state.slot;
    if !artificial && enlarge () then (refactor state; false)
    else raise (Answer (Optimal (tight state))) in
  try
    for _ = 1 to iterations do
      Solver_control.step ();
      if state.eta_count >= refactor_interval then refactor state;
      match leaving state ~bland:!bland with
      | None -> ignore (finish ())
      | Some (r, delta) ->
          let unit = Array.make m 0.0 in
          unit.(r) <- 1.0;
          let rho = solve_backward state unit in
          let alpha = pivot_row state rho in
          (match entering state alpha delta ~bland:!bland with
           | None ->
               (match farkas state state.basis.(r) delta alpha with
                | Some rows -> raise (Answer (Infeasible rows))
                | None -> if enlarge () then refactor state else raise (Answer Unknown))
           | Some q ->
               let right = Array.make m 0.0 in
               Array.iter (fun (row, value) -> right.(row) <- value) (column form q);
               let column = solve_forward state right in
               if Float.abs (column.(r) -. alpha.(q)) > 1e-6 *. (1.0 +. Float.abs alpha.(q))
                  || Float.abs column.(r) <= pivot_tolerance then
                 (if state.eta_count = 0 then raise (Answer Unknown) else refactor state)
               else begin
                 let progress = pivot state ~slot:r ~entering:q ~delta ~alpha ~column in
                 if progress > 1e-12 then stalled := 0 else incr stalled;
                 if !stalled >= stalling_limit then bland := true
               end)
    done;
    Unknown
  with
  | Answer answer -> answer
  | Singular -> Unknown

let solve ?iterations (problem : problem) =
  match normalise problem with
  | exception Conflict rows -> Infeasible rows
  | form ->
      let iterations = Option.value iterations
          ~default:(20 * (Array.length form.structural_rows + form.variables) + 1000) in
      run ~iterations form

let float_of_rational value =
  Z.to_float (Graded_rational.numerator value)
  /. Z.to_float (Graded_rational.integer_of_natural (Graded_rational.denominator value))

let sparse terms =
  Array.of_list (List.filter_map (fun (variable, coefficient) ->
      Option.map (fun index -> (index, float_of_rational coefficient)) (Graded_rational.natural_index variable)) terms)

(* A weight as a multiple of 2^-40 of the largest weight, rounded to the
   nearest: the same answer always gives the same rationals. *)
let grid = 40

let rationalised weights =
  let largest = List.fold_left (fun m (_, weight) -> Float.max m weight) 0.0 weights in
  let denominator = Option.get (Graded_rational.natural_of_integer (Z.shift_left Z.one grid)) in
  fun weight ->
    if largest <= 0.0 || weight <= 0.0 then Graded_rational.zero
    else Graded_rational.from_representative
        (Z.of_float (Float.round (Float.ldexp (weight /. largest) grid)))
        (Graded_rational.predecessor_natural denominator)

let hint rows cost =
  let problem = {
    rows = Array.of_list (List.map (fun (form, _) -> sparse form) rows);
    bounds = Array.of_list (List.map (fun (_, bound) -> float_of_rational bound) rows);
    cost = sparse cost } in
  let started = Unix.gettimeofday () in
  let answer = solve problem in
  let elapsed = Unix.gettimeofday () -. started in
  let count = List.length rows in
  let marked indices =
    let marks = Array.make count false in
    List.iter (fun row -> marks.(row) <- true) indices;
    Array.to_list marks in
  match answer with
  | Infeasible weights ->
      Solver_control.note (Printf.sprintf "the floating-point hint found a Farkas combination of %d of %d rows in %.3f s"
                             (List.length weights) count elapsed);
      let dense = Array.make count 0.0 in
      List.iter (fun (row, weight) -> dense.(row) <- weight) weights;
      let rational = rationalised weights in
      (marked (List.map fst weights), Array.to_list (Array.map rational dense))
  | Optimal rows ->
      Solver_control.note (Printf.sprintf "the floating-point hint found an optimum tight on %d of %d rows in %.3f s"
                             (List.length rows) count elapsed);
      (marked rows, [])
  | Unknown ->
      Solver_control.note (Printf.sprintf "the floating-point hint found nothing in %.3f s; every row is hinted" elapsed);
      (List.init count (fun _ -> true), [])

let route index evidence =
  Solver_control.note (match Graded_rational.natural_index index with
    | Some 0 -> "the search took route 0: the hinted Farkas weights, repaired and checked"
    | Some 1 -> "the search took route 1: the hinted rows, with the rows their answer violates added"
    | _ -> "the search took route 2: the whole programme");
  evidence
