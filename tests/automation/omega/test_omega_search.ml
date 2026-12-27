(* The omega test on integer constraints: its answers against exhaustive
   enumeration, and every refutation it gives checked step by step with
   arithmetic on plain lists of coefficients, as the kernel replay checks it
   with theorems. *)

open Graded
open Check
module S = Omega_search
module Z = Big_integer
module F = Linear_form
module C = Linear_certificate
module Simplex = Linear_simplex.Make (Linear_lra_backend)

let relaxation control (variables, inputs) =
  let limits = Linear_simplex.default_limits in
  match Linear_simplex.admissible ~control ~limits ~variables ~inputs with
  | Ok () -> Simplex.proposal ~control ~limits ~variables ~inputs
  | Error _ -> None

(* The constraint [Σ a x + constant ≥ 0], from machine integers. *)
let form terms constant =
  F.make (List.map (fun (v, a) -> (F.Variable.of_int v, Z.of_int a)) terms) (Z.of_int constant)

(* A form as a plain sorted list of coefficients, to check the search's
   arithmetic independently of {!Linear_form}. *)
type plain = { terms : (int * Z.t) list; constant : Z.t }

let plain (f : F.t) = { terms = List.map (fun (v, a) -> (F.Variable.to_int v, a)) f.terms; constant = f.constant }

let rec merge p q = match p, q with
  | [], r | r, [] -> r
  | (v, a) :: p', (w, b) :: q' ->
      if v < w then (v, a) :: merge p' q
      else if w < v then (w, b) :: merge p q'
      else let s = Z.add a b in if Z.is_zero s then merge p' q' else (v, s) :: merge p' q'

let scale k f = { terms = List.map (fun (v, a) -> (v, Z.mul k a)) f.terms; constant = Z.mul k f.constant }

let plus f g = { terms = merge f.terms g.terms; constant = Z.add f.constant g.constant }

let same f g =
  List.equal (fun (v, a) (w, b) -> v = w && Z.equal a b) f.terms g.terms && Z.equal f.constant g.constant

let show f =
  String.concat " + " (List.map (fun (v, a) -> Printf.sprintf "%s*x%d" (Z.to_string a) v) f.terms
                       @ [ Z.to_string f.constant ]) ^ " >= 0"

(* Whether the forms as a refutation's certificates are consistent: each
   step is the combination, division or split it claims to be. *)
let verify (inputs : F.t array) (result : S.result) tree =
  let expand (f : F.t) = plain (result.expand f) in
  let n = Array.length inputs in
  let rec cert hyps (c : C.cert) =
    let expanded = expand c.fact.form in
    let expect what f =
      if not (same expanded f) then
        failwith (Printf.sprintf "%s: certificate %s is not %s" what (show expanded) (show f)) in
    if c.fact.strict then failwith "an omega constraint is strict";
    match c.step with
    | Hypothesis i ->
        if i < n then expect "given" (plain inputs.(i))
        else (match List.assoc_opt i hyps with
            | Some f -> expect "hypothesis" f
            | None -> failwith (Printf.sprintf "hypothesis %d is not in scope" i))
    | Combination (parts, slack) ->
        if Z.is_negative slack || List.exists (fun (k, _) -> Z.sign k <= 0) parts then
          failwith "a combination is not positive";
        List.iter (fun (_, (part : C.cert)) -> cert hyps part) parts;
        expect "combination"
          (List.fold_left (fun acc (k, (part : C.cert)) -> plus acc (scale k (expand part.fact.form)))
             { terms = []; constant = slack } parts)
    | Tightened (g, part) ->
        cert hyps part;
        let p = expand part.fact.form in
        if Z.compare g Z.one <= 0 || List.exists (fun (_, a) -> Z.quotient_exact a g = None) p.terms then
          failwith "a tightening does not divide";
        expect "tightening"
          { terms = List.map (fun (v, a) -> (v, Option.get (Z.quotient_exact a g))) p.terms;
            constant = Z.floor_div p.constant g } in
  let rec go hyps = function
    | C.Absurd c ->
        cert hyps c;
        let f = expand c.fact.form in
        if not (List.is_empty f.terms) || not (Z.is_negative f.constant) then failwith "the end is not a false constant"
    | Cases { form; bound; below; above; if_below; if_above } ->
        let form = plain form in
        go ((below, plus (scale (Z.of_int (-1)) form) { terms = []; constant = bound }) :: hyps) if_below;
        go ((above, plus form { terms = []; constant = Z.neg (Z.add bound Z.one) }) :: hyps) if_above in
  match go [] tree with () -> true | exception Failure message -> print_endline message; false

let satisfies inputs point =
  Array.for_all (fun (f : F.t) ->
      not (Z.is_negative (List.fold_left (fun s (v, a) -> Z.add s (Z.mul a (Z.of_int point.(F.Variable.to_int v))))
                            f.constant f.terms))) inputs

let has_solution inputs variables bound =
  let point = Array.make variables 0 in
  let rec go v =
    if v = variables then satisfies inputs point
    else begin
      let found = ref false in
      for x = - bound to bound do
        if not !found then begin point.(v) <- x; found := go (v + 1) end
      done;
      !found
    end in
  go 0

let has_cases = function
  | C.Absurd _ -> false
  | C.Cases _ -> true

let rec mentions_introduced_cert (c : C.cert) =
  List.exists (fun (v, _) -> F.Variable.to_int v >= S.first_introduced) c.fact.form.terms
  || (match c.step with
      | Hypothesis _ -> false
      | Combination (parts, _) -> List.exists (fun (_, part) -> mentions_introduced_cert part) parts
      | Tightened (_, part) -> mentions_introduced_cert part)

let rec uses_modular = function
  | C.Absurd c -> mentions_introduced_cert c
  | C.Cases { if_below; if_above; _ } -> uses_modular if_below || uses_modular if_above

let state = ref 271828

let next bound =
  state := (!state * 1103515245 + 12345) land 0x3FFFFFFF;
  (!state lsr 8) mod bound

let range low high = low + next (high - low + 1)

let random_problem ?(spread = 7) variables bound =
  let boxes = List.concat (List.init variables (fun v ->
      [ form [ (v, 1) ] bound; form [ (v, -1) ] bound ])) in
  let constraints = List.init (range 2 5) (fun _ ->
      let terms = List.init variables (fun v -> (v, range (- spread) spread)) in
      let constant = range (- (3 * spread)) (3 * spread) in
      if next 5 = 0 then [ form terms constant; form (List.map (fun (v, a) -> (v, - a)) terms) (- constant - range 0 1) ]
      else [ form terms constant ]) in
  Array.of_list (boxes @ List.concat constraints)

(* Two strips [l <= a x + b y <= l + w] with steep coefficients and narrow
   windows: usually satisfiable over the rationals and often not over the
   integers, which is where the dark and grey shadows are needed. *)
let strips () =
  let strip () =
    let a = range 3 20 and b = range (-20) 20 in
    let l = range (-60) 60 and w = range 0 8 in
    [ form [ (0, a); (1, b) ] (- l); form [ (0, - a); (1, - b) ] (l + w) ] in
  Array.of_list (form [ (0, 1) ] 40 :: form [ (0, -1) ] 40 :: form [ (1, 1) ] 40 :: form [ (1, -1) ] 40 :: strip () @ strip ())

(* Fourier–Motzkin elimination, the omega test's real shadow alone, checked
   the same way: a certificate's every step recomputed, strictness included,
   down to a false constant. *)
let verify_elimination (inputs : F.constraint_ array) (root : C.cert) =
  let rec cert (c : C.cert) =
    let derived = plain c.fact.form in
    let expect what f strict =
      if not (same derived f) || c.fact.strict <> strict then
        failwith (Printf.sprintf "%s: certificate %s is not %s" what (show derived) (show f)) in
    match c.step with
    | Hypothesis i -> expect "given" (plain inputs.(i).form) inputs.(i).strict
    | Combination (parts, slack) ->
        if Z.is_negative slack || List.exists (fun (k, _) -> Z.sign k <= 0) parts then
          failwith "a combination is not positive";
        List.iter (fun (_, part) -> cert part) parts;
        expect "combination"
          (List.fold_left (fun acc (k, (part : C.cert)) -> plus acc (scale k (plain part.fact.form)))
             { terms = []; constant = slack } parts)
          (List.exists (fun (_, (part : C.cert)) -> part.fact.strict) parts)
    | Tightened (g, part) ->
        cert part;
        let p = plain part.fact.form in
        if part.fact.strict || Z.compare g Z.one <= 0 || List.exists (fun (_, a) -> Z.quotient_exact a g = None) p.terms
        then failwith "a tightening is not of a non-strict constraint by a divisor";
        expect "tightening"
          { terms = List.map (fun (v, a) -> (v, Option.get (Z.quotient_exact a g))) p.terms;
            constant = Z.floor_div p.constant g } false in
  match
    cert root;
    let f = plain root.fact.form in
    if not (List.is_empty f.terms) || not (Z.is_negative f.constant || (root.fact.strict && Z.sign f.constant <= 0)) then
      failwith "the end is not a false constant"
  with () -> true | exception Failure message -> print_endline message; false

(* Whether a point satisfies a constraint, strict or not. *)
let holds (c : F.constraint_) point =
  let value = List.fold_left (fun s (v, a) -> Z.add s (Z.mul a (Z.of_int point.(F.Variable.to_int v))))
      c.form.constant c.form.terms in
  if c.strict then Z.sign value > 0 else not (Z.is_negative value)

let has_point constraints variables bound =
  let point = Array.make variables 0 in
  let rec go v =
    v = variables && Array.for_all (fun c -> holds c point) constraints
    || v < variables && (let found = ref false and x = ref (- bound) in
                         while not !found && !x <= bound do point.(v) <- !x; found := go (v + 1); incr x done;
                         !found) in
  go 0

(* A random problem for elimination: a box, so that enumerating it decides
   integer solvability, and a few constraints, some of them strict. *)
let random_elimination variables bound =
  let box = List.concat (List.init variables (fun v ->
      [ { F.form = form [ (v, 1) ] bound; strict = false }; { F.form = form [ (v, -1) ] bound; strict = false } ])) in
  let extra = List.init (range 2 4) (fun _ ->
      let terms = List.init variables (fun v -> (v, range (-6) 6)) in
      { F.form = form terms (range (-12) 12); strict = next 4 = 0 }) in
  Array.of_list (box @ extra)

let () =
  run "certificate graphs belong to one builder" (fun () ->
      let left = C.builder () and right = C.builder () in
      let fact = {F.form = form [0, 4] (-3); strict = false} in
      let a = C.hypothesis left 0 fact and b = C.hypothesis right 1 fact in
      check "separate builders can issue the same local number" (a.id = b.id);
      let foreign = "Linear_certificate.node: a part belongs to another builder" in
      invalid_with "combinations reject a part from a different builder" foreign
        (fun () -> C.combine left [Z.one, a; Z.one, b]);
      invalid_with "tightening rejects a part from a different builder" foreign
        (fun () -> C.tighten left (Z.of_int 2) b);
      invalid_with "the low-level constructor rejects a foreign part" foreign
        (fun () -> C.node left fact (C.Combination ([Z.one, b], Z.zero)));
      let c = C.combine left [Z.one, a] in
      check "a rejected node does not consume a number" (c.id = a.id + 1));
  run "low-level certificate nodes reject malformed steps" (fun () ->
      let builder = C.builder () in
      let fact = {F.form = form [0, 4] (-3); strict = false} in
      let part = C.hypothesis builder 0 fact in
      let refuses name reason step =
        invalid_with name ("Linear_certificate.node: " ^ reason) (fun () -> C.node builder fact step) in
      refuses "negative hypothesis numbers are refused" "a negative hypothesis number" (C.Hypothesis (-1));
      refuses "empty combinations are refused" "an invalid combination" (C.Combination ([], Z.zero));
      refuses "negative slack is refused" "an invalid combination" (C.Combination ([Z.one, part], Z.of_int (-1)));
      refuses "zero multipliers are refused" "an invalid combination" (C.Combination ([Z.zero, part], Z.zero));
      refuses "unit tightening is refused" "an invalid tightening" (C.Tightened (Z.one, part));
      refuses "a non-divisor is refused" "an invalid tightening" (C.Tightened (Z.of_int 3, part));
      let strict = C.hypothesis builder 1 {fact with strict = true} in
      refuses "strict tightening is refused" "an invalid tightening" (C.Tightened (Z.of_int 2, strict)));
  run "tightening requires a nontrivial positive divisor" (fun () ->
      let builder = C.builder () in
      let input = C.hypothesis builder 0 {F.form = form [0, 4] (-3); strict = false} in
      List.iter (fun divisor ->
          invalid_with (Printf.sprintf "divisor %d is refused" divisor)
            "Linear_certificate.tighten: the divisor is not greater than one"
            (fun () -> C.tighten builder (Z.of_int divisor) input)) [-1; 0; 1];
      let tightened = C.tighten builder (Z.of_int 2) input in
      check "a proper divisor rounds the constant down"
        (F.equal tightened.fact.form (form [0, 2] (-2))));
  run "input variables cannot collide with introduced variables" (fun () ->
      let reserved = form [S.first_introduced, 1] 0 in
      List.iter (fun shortcuts ->
          invalid_with "reserved variables are rejected before searching"
            "Omega_search.refute: an input variable is reserved for the search"
            (fun () -> S.refute ~shortcuts ~step:ignore [|reserved|])) [true; false];
      let allowed = form [S.first_introduced - 1, 1] 0 in
      check "the largest ordinary variable is accepted"
        ((S.refute ~step:ignore [|allowed|]).outcome = S.Satisfiable));
  run "the model shortcut charges and polls its direct control" (fun () ->
      let problem = Array.init 64 (fun v -> form [v, 1] (-1)) in
      let steps = ref 0 in
      let result = S.refute ~step:(fun () -> incr steps) problem in
      check "independent repairs find a model with linear work"
        (result.outcome = S.Satisfiable && !steps >= 64 && !steps < 10 * Array.length problem);
      let limited = Search_control.start {Search_control.default with max_steps = 20} in
      check "a satisfiable shortcut cannot bypass the request budget"
        (try ignore (S.refute ~step:(fun () -> Search_control.step limited) problem); false
         with Search_control.Resource_limit _ -> Search_control.used limited = 20);
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let tick () = Search_control.step control; if Search_control.used control = 20 then cancelled := true in
      check "cancellation during model discovery escapes without an observation wrapper"
        (try ignore (S.refute ~step:tick problem); false with Search_control.Cancelled -> true);
      let exception Stop in
      check "cancellation during generated repair escapes"
        (try ignore (Generated_integer.find_model ~step:(fun () -> raise Stop) problem);
             false
         with Stop -> true);
      List.iteri (fun index problem ->
          check (Printf.sprintf "even a model requiring no repair polls the callback (problem %d)" index)
            (try ignore (S.refute ~step:(fun () -> raise Stop) problem); false with Stop -> true))
        [[||]; [|form [0, 1] 0|]]);
  run "the rational relaxation replays normalised rows and respects its limits" (fun () ->
      (* 3x + 5y = 1 forces modular substitution. Tightening gives the cycle
         x > z > w > x. Both operations must survive the return from dense
         simplex variables to the hypotheses of the original problem. *)
      let x = S.first_introduced - 1 in
      let equation = form [x, 3; 2, 5] (-1) in
      let problem = [| equation; F.negate equation; form [x, 2; 7, -2] (-1);
                       form [7, 1; 17, -1] (-1); form [17, 1; x, -1] (-1) |] in
      let control = Search_control.start Search_control.default in
      let found = ref false in
      let propose request =
        let result = relaxation control request in
        found := Option.is_some result;
        result in
      let result = S.refute ~relaxation:propose ~step:(fun () -> Search_control.step control) problem in
      check "the generated combination replays through modular substitution"
        (!found && match result.outcome with
         | S.Refuted tree -> uses_modular tree && verify problem result tree
         | S.Satisfiable | S.Gave_up _ -> false);
      let limited = Search_control.start {Search_control.default with max_steps = 1} in
      check "exhausting the proposal's request budget stops the search"
        (try ignore (S.refute ~relaxation:(relaxation limited) ~step:ignore problem); false
         with Search_control.Resource_limit _ -> true);
      List.iter (fun n ->
          let cycle = Array.init n (fun v -> form [v, 1; (v + 1) mod n, -1] (-1)) in
          let control = Search_control.start Search_control.default in
          let proposed = ref false in
          let propose request = proposed := true; relaxation control request in
          let result = S.refute ~relaxation:propose ~step:(fun () -> Search_control.step control) cycle in
          check (Printf.sprintf "the %d-cycle respects the variable limit" n)
            (!proposed = (n <= Linear_simplex.default_limits.weights.max_variables));
          check (Printf.sprintf "the %d-cycle's certificate replays" n)
            (match result.outcome with
             | S.Refuted tree -> verify cycle result tree
             | S.Satisfiable | S.Gave_up _ -> false))
        [20; 40; 80]);
  run "Fourier–Motzkin elimination agrees with enumeration" (fun () ->
      (* Over the rationals a refutation means no solution at all, so none in
         the box; over the integers, with a strict [f > 0] read as
         [f - 1 ≥ 0] as the arith method reads it, the same.  A problem with
         an integer point is never refuted either way, and every refutation's
         certificate is checked. *)
      let rational = ref 0 and integral = ref 0 and only_integral = ref 0 and exhausted = ref 0 in
      for round = 1 to 600 do
        let variables = 2 + round mod 2 in
        let bound = if variables = 2 then 6 else 4 in
        let problem = random_elimination variables bound in
        let expected = has_point problem variables bound in
        let label = Printf.sprintf "elimination round %d" round in
        let over_rationals = Fourier_motzkin.refute ~step:ignore ~integer:false (Array.to_list problem) in
        let strengthened = Array.map (fun (c : F.constraint_) ->
            if c.strict then { F.form = F.add c.form (F.constant (Z.of_int (-1))); strict = false } else c) problem in
        let over_integers = Fourier_motzkin.refute ~step:ignore ~integer:true (Array.to_list strengthened) in
        (match over_rationals with
         | Refuted root ->
             incr rational;
             check (label ^ ": refuted over the rationals, enumeration agrees") (not expected);
             check (label ^ ": rational certificate") (verify_elimination problem root)
         | Exhausted -> ()
         | Gave_up why -> check (Printf.sprintf "%s: gave up over the rationals: %s" label why) false);
        (match over_integers with
         | Refuted root ->
             incr integral;
             if over_rationals = Exhausted then incr only_integral;
             check (label ^ ": refuted over the integers, enumeration agrees") (not expected);
             check (label ^ ": integer certificate") (verify_elimination strengthened root)
         | Exhausted -> incr exhausted
         | Gave_up why -> check (Printf.sprintf "%s: gave up over the integers: %s" label why) false)
      done;
      check (Printf.sprintf "both answers arise (%d refuted over the rationals, %d over the integers, %d not)"
               !rational !integral !exhausted)
        (!rational > 30 && !exhausted > 30);
      check (Printf.sprintf "tightening refutes what the rationals cannot (%d)" !only_integral) (!only_integral > 5));
  run "an empty problem and a constant" (fun () ->
      let r = S.refute ~step:ignore [||] in
      check "empty is satisfiable" (r.outcome = S.Satisfiable);
      let r = S.refute ~step:ignore [| form [] (-1) |] in
      check "a false constant is refuted" (match r.outcome with S.Refuted _ -> true | _ -> false));
  run "equalities with non-unit coefficients" (fun () ->
      (* 3x + 5y = 1 has solutions; 6x + 10y = 1 has none; 3x + 5y = 1 with 0 <= x, y <= 1 has none *)
      let eq f = [ f; F.negate f ] in
      let sat = Array.of_list (eq (form [ (0, 3); (1, 5) ] (-1))) in
      check "3x + 5y = 1" ((S.refute ~step:ignore sat).outcome = S.Satisfiable);
      let unsat = Array.of_list (eq (form [ (0, 6); (1, 10) ] (-1))) in
      let r = S.refute ~step:ignore unsat in
      (match r.outcome with
       | S.Refuted tree -> check "6x + 10y = 1 certificate" (verify unsat r tree)
       | _ -> check "6x + 10y = 1 is refuted" false);
      let boxed = Array.of_list (eq (form [ (0, 3); (1, 5) ] (-1)) @ [ form [ (0, 1) ] 0; form [ (0, -1) ] 1; form [ (1, 1) ] 0; form [ (1, -1) ] 1 ]) in
      let r = S.refute ~step:ignore boxed in
      (match r.outcome with
       | S.Refuted tree -> check "boxed certificate" (verify boxed r tree)
       | _ -> check "3x + 5y = 1 in a box is refuted" false));
  run "the dark and grey shadows" (fun () ->
      (* 27 <= 11x + 13y <= 45 and -10 <= 7x - 9y <= 4 has no integer solution *)
      let problem = [| form [ (0, 11); (1, 13) ] (-27); form [ (0, -11); (1, -13) ] 45;
                       form [ (0, 7); (1, -9) ] 10; form [ (0, -7); (1, 9) ] 4 |] in
      let r = S.refute ~step:ignore problem in
      (match r.outcome with
       | S.Refuted tree -> check "Pugh's example certificate" (verify problem r tree)
       | S.Satisfiable -> check "Pugh's example is refuted" false
       | S.Gave_up why -> check ("Pugh's example gave up: " ^ why) false));
  run "a run of eliminations ends where normalising changes a constraint" (fun () ->
      (* Elimination alone answered these satisfiable, though none has an
         integer point. The counting rule dropped a constraint as implied by
         others that normalising had divided, or had dropped in favour of a
         stronger one with the same variable part, so that they were no longer
         the combinations their histories named. *)
      List.iteri (fun index (variables, bound, problem) ->
          let label = Printf.sprintf "problem %d" index in
          check (label ^ " has no point in its box") (not (has_solution problem variables bound));
          let r = S.refute ~shortcuts:false ~step:ignore problem in
          match r.outcome with
          | S.Refuted tree -> check (label ^ ": certificate") (verify problem r tree)
          | S.Satisfiable -> check (label ^ " is refuted") false
          | S.Gave_up why -> check (label ^ " gave up: " ^ why) false)
        [ 3, 4, [| form [ (0, -6); (1, 4); (2, -1) ] (-12);
                     form [ (0, -2); (2, 6) ] 0;
                     form [ (0, 1); (1, -2); (2, -3) ] (-6);
                     form [ (2, -1) ] 4;
                     form [ (2, 1) ] 4;
                     form [ (1, -1) ] 4;
                     form [ (1, 1) ] 4;
                     form [ (0, -1) ] 4;
                     form [ (0, 1) ] 4 |];
         3, 4, [| form [ (1, 2); (2, -1) ] (-3);
                     form [ (0, -1); (1, -3); (2, 1) ] 1;
                     form [ (0, -2); (1, -2); (2, -3) ] 7;
                     form [ (0, 4); (1, -4); (2, -5) ] (-10);
                     form [ (2, -1) ] 4;
                     form [ (2, 1) ] 4;
                     form [ (1, -1) ] 4;
                     form [ (1, 1) ] 4;
                     form [ (0, -1) ] 4;
                     form [ (0, 1) ] 4;
                     form [ (0, -2); (1, -2) ] 14;
                     form [ (0, -2); (1, -2); (2, -1) ] 15 |];
         4, 3, [| form [ (0, 1); (1, -2); (2, 1); (3, -1) ] 1;
                     form [ (0, -2); (1, 1); (2, 1); (3, -1) ] (-6);
                     form [ (0, -2); (1, -1); (2, 1); (3, 2) ] 5;
                     form [ (0, 2); (1, 2); (2, 1); (3, 2) ] (-6);
                     form [ (3, -1) ] 3;
                     form [ (3, 1) ] 3;
                     form [ (2, -1) ] 3;
                     form [ (2, 1) ] 3;
                     form [ (1, -1) ] 3;
                     form [ (1, 1) ] 3;
                     form [ (0, -1) ] 3;
                     form [ (0, 1) ] 3;
                     form [ (0, 2); (2, 2) ] 9 |];
         3, 4, [| form [ (0, -1); (1, -2); (2, 2) ] (-2);
                     form [ (0, 1); (1, 2); (2, 2) ] 3;
                     form [ (0, 1); (1, -1); (2, -2) ] (-2);
                     form [ (0, -2); (1, 1) ] 3;
                     form [ (2, -1) ] 4;
                     form [ (2, 1) ] 4;
                     form [ (1, -1) ] 4;
                     form [ (1, 1) ] 4;
                     form [ (0, -1) ] 4;
                     form [ (0, 1) ] 4 |];
         4, 3, [| form [ (1, -6); (2, 4); (3, 6) ] (-18);
                     form [ (0, 3); (1, 1); (2, -2); (3, 2) ] (-17);
                     form [ (1, -2); (2, -6); (3, -6) ] (-8);
                     form [ (0, 4); (2, 4); (3, 1) ] 16;
                     form [ (3, -1) ] 3;
                     form [ (3, 1) ] 3;
                     form [ (2, -1) ] 3;
                     form [ (2, 1) ] 3;
                     form [ (1, -1) ] 3;
                     form [ (1, 1) ] 3;
                     form [ (0, -1) ] 3;
                     form [ (0, 1) ] 3;
                     form [ (0, 4); (2, 5); (3, 1) ] 19 |];
         4, 3, [| form [ (0, 1); (1, 1); (2, -2); (3, -3) ] (-5);
                     form [ (0, 3); (1, 3); (2, -2) ] (-7);
                     form [ (0, 2); (1, 2); (2, -2); (3, 2) ] (-9);
                     form [ (0, -3); (1, -2); (2, -1); (3, 1) ] (-1);
                     form [ (3, -1) ] 3;
                     form [ (3, 1) ] 3;
                     form [ (2, -1) ] 3;
                     form [ (2, 1) ] 3;
                     form [ (1, -1) ] 3;
                     form [ (1, 1) ] 3;
                     form [ (0, -1) ] 3;
                     form [ (0, 1) ] 3;
                     form [ (0, 2); (1, 2); (2, -4); (3, 2) ] (-3);
                     form [ (0, -5); (1, -3); (2, -4); (3, -1) ] (-8) |];
         4, 3, [| form [ (0, 1); (1, 1); (2, -2); (3, 3) ] 1;
                     form [ (0, 1); (1, 4); (2, 1); (3, 1) ] (-9);
                     form [ (0, 2); (1, -4); (2, -1) ] (-2);
                     form [ (0, 1); (1, 3); (2, -3); (3, -4) ] 1;
                     form [ (3, -1) ] 3;
                     form [ (3, 1) ] 3;
                     form [ (2, -1) ] 3;
                     form [ (2, 1) ] 3;
                     form [ (1, -1) ] 3;
                     form [ (1, 1) ] 3;
                     form [ (0, -1) ] 3;
                     form [ (0, 1) ] 3;
                     form [ (0, 1); (1, 1); (2, -2); (3, 2) ] 4;
                     form [ (0, -1); (1, 2) ] 7;
                     form [ (0, 1); (1, 3); (2, -1); (3, -4) ] 5 |] ]);
  run "random problems agree with enumeration" (fun () ->
      (* Each problem is decided twice: with the repair and the simplex, which
         answer most of them, and by elimination alone. *)
      let refuted = ref 0 and satisfiable = ref 0 and split = ref 0 and modular = ref 0 and gave_up = ref 0 in
      for round = 1 to 900 do
        let family = round mod 5 in
        let variables = match family with 0 -> 2 | 1 -> 2 | 2 -> 3 | 3 -> 4 | _ -> 5 in
        let bound = match family with 0 -> 40 | 1 -> 20 | 2 -> 8 | 3 -> 5 | _ -> 3 in
        let problem = match family with
          | 0 -> strips ()
          | 3 | 4 -> random_problem ~spread:5 variables bound
          | _ -> random_problem variables bound in
        let expected = has_solution problem variables bound in
        List.iter (fun shortcuts ->
            let control = Search_control.start Search_control.default in
            let r = S.refute ~shortcuts ~relaxation:(relaxation control)
                ~step:(fun () -> Search_control.step control) problem in
            let label = Printf.sprintf "round %d%s" round (if shortcuts then "" else " by elimination") in
            match r.outcome with
            | S.Satisfiable -> if shortcuts then incr satisfiable; check (label ^ ": satisfiable, enumeration agrees") expected
            | S.Refuted tree ->
                if shortcuts then incr refuted
                else begin
                  if has_cases tree then incr split;
                  if uses_modular tree then incr modular
                end;
                check (label ^ ": refuted, enumeration agrees") (not expected);
                check (label ^ ": certificate") (verify problem r tree)
            | S.Gave_up why ->
                (* Only a grey shadow of more cases than the limit allows. *)
                incr gave_up;
                check (Printf.sprintf "%s gave up: %s" label why) (String.starts_with ~prefix:"the grey shadow has" why))
          [ true; false ]
      done;
      check (Printf.sprintf "few problems exceed the limit of grey cases (%d)" !gave_up) (!gave_up < 60);
      check (Printf.sprintf "both answers arise (%d refuted, %d satisfiable)" !refuted !satisfiable)
        (!refuted > 30 && !satisfiable > 30);
      check (Printf.sprintf "grey shadows (%d) and modular substitutions (%d) arise" !split !modular)
        (!split > 5 && !modular > 5));
  run "ten variables and thirty constraints" (fun () ->
      let sparse variables constraints density spread =
        let boxes = List.concat (List.init variables (fun v -> [ form [ (v, 1) ] 50; form [ (v, -1) ] 50 ])) in
        let extra = List.init constraints (fun _ ->
            form (List.filter_map (fun v -> if next 100 < density then Some (v, range (- spread) spread) else None)
                    (List.init variables Fun.id)) (range (-20) 20)) in
        Array.of_list (boxes @ extra) in
      let refuted = ref 0 and satisfiable = ref 0 and gave_up = ref 0 in
      (* Of these forty problems, thirty-nine are contradictory. Bound
         both the work of integer elimination across the sample and each
         request's total charge, including any simplex proposal. *)
      let total = ref 0 and worst = ref 0 in
      for trial = 1 to 40 do
        let problem = sparse 10 30 (20 + next 30) (2 + next 6) in
        let steps = ref 0 in
        let control = Search_control.start Search_control.default in
        let r = S.refute ~relaxation:(relaxation control)
            ~step:(fun () -> incr steps; Search_control.step control) problem in
        total := !total + !steps;
        worst := max !worst (Search_control.used control);
        (match r.outcome with
         | S.Refuted tree -> incr refuted; check (Printf.sprintf "stress certificate of trial %d" trial) (verify problem r tree)
         | S.Satisfiable -> incr satisfiable
         | S.Gave_up _ -> incr gave_up)
      done;
      check (Printf.sprintf "dense problems (%d refuted, %d satisfiable, %d gave up, %d integer steps, worst request %d)"
               !refuted !satisfiable !gave_up !total !worst)
        (!refuted = 39 && !total < 40_000 && !worst < 30_000));
  run "coefficients at and beyond the old machine limits are exact" (fun () ->
      (* The search once gave up on coefficients above 2 ^ 40, and products
         of them would have overflowed above 2 ^ 62.  Now each problem is
         decided as a small one would be, and a refutation checked. *)
      let rec power k = if k = 0 then Z.one else Z.mul (Z.of_int 2) (power (k - 1)) in
      let make terms constant = F.make (List.map (fun (v, a) -> (F.Variable.of_int v, a)) terms) constant in
      let equal terms constant = [ make terms constant; F.negate (make terms constant) ] in
      List.iter (fun k ->
          let big = power k in
          let label = Printf.sprintf "2 ^ %d" k in
          (* [big ⋅ x = big + 1] has no integer solution. *)
          let indivisible = Array.of_list (equal [ (0, big) ] (Z.neg (Z.add big Z.one))) in
          (* [1 ≤ big ⋅ x ≤ big - 1] has none either: tightening is needed. *)
          let strip = [| make [ (0, big) ] (Z.of_int (-1)); make [ (0, Z.neg big) ] (Z.sub big Z.one) |] in
          (* [big ⋅ x + (big + 1) ⋅ y = 1] has [x = -1, y = 1]. *)
          let solvable = Array.of_list (equal [ (0, big); (1, Z.add big Z.one) ] (Z.of_int (-1))) in
          (* With [x - y = 3] as well it has none, as [(2 ⋅ big + 1) ⋅ y = 1 - 3 ⋅ big]
             and [2 ⋅ big + 1] does not divide [1 - 3 ⋅ big]. *)
          let crossed = Array.append solvable (Array.of_list (equal [ (0, Z.one); (1, Z.of_int (-1)) ] (Z.of_int (-3)))) in
          List.iter (fun (name, problem, refutable) ->
              let r = S.refute ~step:ignore problem in
              match r.outcome with
              | S.Refuted tree ->
                  check (Printf.sprintf "%s: %s is refuted" label name) refutable;
                  check (Printf.sprintf "%s: %s certificate" label name) (verify problem r tree)
              | S.Satisfiable -> check (Printf.sprintf "%s: %s is satisfiable" label name) (not refutable)
              | S.Gave_up why -> check (Printf.sprintf "%s: %s gave up: %s" label name why) false)
            [ ("an indivisible equality", indivisible, true); ("a narrow strip", strip, true);
              ("a solvable equality", solvable, false); ("two crossed equalities", crossed, true) ])
        [ 40; 41; 60; 61; 62; 63; 100 ]);
  run "the step callback is charged and may stop the search" (fun () ->
      let steps = ref 0 in
      let problem = [| form [ (0, 11); (1, 13) ] (-27); form [ (0, -11); (1, -13) ] 45;
                       form [ (0, 7); (1, -9) ] 10; form [ (0, -7); (1, 9) ] 4 |] in
      ignore (S.refute ~step:(fun () -> incr steps) problem);
      check "steps are charged" (!steps > 0);
      let exception Stop in
      check "the callback's exception escapes"
        (match S.refute ~step:(fun () -> raise Stop) problem with _ -> false | exception Stop -> true));
  finish ()
