[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

type t = {
  index : term;
  constructors : term list;
  values : thm list;
  laws : thm list;
  zero_not_suc : thm;
  suc_inj : thm;
}

let make ~index ~constructors ~values ~laws ~zero_not_suc ~suc_inj =
  if List.compare_lengths constructors values <> 0 then
    invalid_arg "constructor distinctness: there is not one index value for each constructor";
  { index; constructors; values; laws; zero_not_suc; suc_inj }

let premises basis = basis.values @ basis.laws @ [ basis.zero_not_suc; basis.suc_inj ]

(* The constant an equation [⊢ ∀xs. c ps = r] computes. *)
let computed law = match strip_applications (left_side (snd (strip_forall (conclusion law)))) with
  | (Constant _ as head), _ -> Some (fst (destruct_constant head))
  | (Variable _ | Application _ | Abstraction _), _ -> None

let successor = fst (destruct_application (make_successor zero_term))

(* Whether a term is [Suc (… (Suc Zero))]. *)
let rec in_successor_form tm =
  term_equal tm zero_term
  || match tm with
     | Application (f, n, _) -> term_equal f successor && in_successor_form n
     | Variable _ | Constant _ | Abstraction _ -> false

let step_bound = 1_000_000

let successor_form ~laws tm =
  (* The values of the computation under way, so that a value an
     equation's pattern matched, reappearing in its result, is not walked
     again; the kernel's hash of a term takes constant time. *)
  let known = Term_table.create 64 in
  let steps = ref 0 in
  let rec evaluate tm =
    incr steps;
    if !steps > step_bound then
      Refusal.refuse (Printf.sprintf "constructor distinctness: a number is not computed to successors within %d steps"
                        step_bound);
    if Term_table.mem known tm then reflexive tm
    else
      let th = match tm with
        | Application (f, n, _) when term_equal f successor -> apply_to_term f (evaluate n)
        | _ when term_equal tm zero_term -> reflexive tm
        | Variable _ | Constant _ | Application _ | Abstraction _ -> compute tm in
      Term_table.replace known (right_side (conclusion th)) ();
      th
  (* A redex is reduced; otherwise the natural arguments are values
     first, as the equations' patterns match them, and then an equation of
     the head rewrites the prefix it applies to, and its result is computed
     in turn. *)
  and compute tm =
    let head, arguments = strip_applications tm in
    let continue step = transitivity step (evaluate (right_side (conclusion step))) in
    let applied_to rest th = List.fold_left (fun th operand -> application_congruence th (reflexive operand)) th rest in
    match head, arguments with
    | Abstraction _, first :: rest -> continue (applied_to rest (beta_conversion (make_application (head, first))))
    | Constant _, _ ->
        let name = fst (destruct_constant head) in
        let arguments = List.map (fun argument ->
            if type_equal (type_of argument) nat_type && List.is_empty (free_variables argument) then evaluate argument
            else reflexive argument) arguments in
        let applied = List.fold_left application_congruence (reflexive head) arguments in
        let operands = List.map (fun argument -> right_side (conclusion argument)) arguments in
        let rec rewrite = function
          | law :: others ->
              let size = List.length (snd (strip_applications (left_side (snd (strip_forall (conclusion law)))))) in
              if size > List.length operands then rewrite others
              else begin
                let before = List.filteri (fun i _ -> i < size) operands
                and after = List.filteri (fun i _ -> i >= size) operands in
                match Rewrite.top_rewrite law (make_applications (head, before)) with
                | Some step -> applied_to after step
                | None -> rewrite others
              end
          | [] -> Refusal.refuse ("constructor distinctness: no equation of " ^ name ^ " computes a number to successors") in
        transitivity applied (continue (rewrite (laws name)))
    | (Variable _ | Application _ | Abstraction _), _ ->
        Refusal.refuse "constructor distinctness: a number is no application of a constant"
  in
  let th = evaluate tm in
  if not (in_successor_form (right_side (conclusion th))) then
    Internal_error.violated "constructor distinctness: a computed number is not in successor form";
  th

let computing laws =
  let by_name = Hashtbl.create 8 in
  List.iter (fun law -> Option.iter (fun name -> Hashtbl.add by_name name law) (computed law)) (List.rev laws);
  fun name -> Hashtbl.find_all by_name name

(* [x'1] for [x1]: a prime before the trailing digits of a name, or after
   it when it has none. *)
let primed variable =
  let name, ty = destruct_variable variable in
  let digits = ref (String.length name) in
  while !digits > 0 && name.[!digits - 1] >= '0' && name.[!digits - 1] <= '9' do decr digits done;
  make_variable (String.sub name 0 !digits ^ "'" ^ String.sub name !digits (String.length name - !digits), ty)

(* What a pair's rule reads of the basis: each constructor with the
   variables of its value, and their primed copies, and each value's
   number with [⊢ i = Suc (… Zero)], computed when first needed. *)
type reading = { constants : term array; laws : thm array; arguments : term list array; others : term list array;
                 numbers : term array; successors : thm Lazy.t array }

let read basis =
  let arguments = Array.of_list (List.map (fun value -> fst (strip_forall (conclusion value))) basis.values) in
  let numbers = Array.of_list (List.map (fun value -> right_side (snd (strip_forall (conclusion value)))) basis.values) in
  let compute = lazy (successor_form ~laws:(computing basis.laws)) in
  { constants = Array.of_list basis.constructors; laws = Array.of_list basis.values; arguments;
    others = Array.map (List.map primed) arguments; numbers;
    successors = Array.map (fun number -> lazy (Lazy.force compute number)) numbers }

(* The successor form of the number of constructor [i]. *)
let successors reading i = right_side (conclusion (Lazy.force reading.successors.(i)))

(* [⊢ ¬(Zero = Suc n)]. *)
let zero_differs basis n = from_equals_falsity (specialise n basis.zero_not_suc)

(* [⊢ ¬(Suc m = Suc n)] from [⊢ ¬(m = n)], by successor injectivity. *)
let successors_differ basis m n below_differ =
  let eq = make_equation (make_successor m, make_successor n) in
  let below = modus_ponens (specialise_list [ m; n ] basis.suc_inj) (assumption eq) in
  not_intro (discharge eq (modus_ponens (not_elim below_differ) below))

(* [⊢ ¬(a = b)] for successor forms of fewer and more successors. *)
let rec apart basis a b = match[@warning "-4"] a, b with
  | _, Application (_, b', _) when term_equal a zero_term -> zero_differs basis b'
  | Application (_, a', _), Application (_, b', _) -> successors_differ basis a' b' (apart basis a' b')
  | _ -> Internal_error.violated "constructor distinctness: numbers out of order"

(* [⊢ ¬(i = j)] of the numbers of constructors [i < j] from the same of
   their successor forms. *)
let numbers_differ reading i j differ =
  let eq = make_equation (reading.numbers.(i), reading.numbers.(j)) in
  let same = transitivity (sym (Lazy.force reading.successors.(i)))
      (transitivity (assumption eq) (Lazy.force reading.successors.(j))) in
  not_intro (discharge eq (modus_ponens (not_elim differ) same))

(* [⊢ ∀xs ys'. (C_i xs = C_j ys') = ⊥] from [⊢ ¬(min i j = max i j)]: an
   equation of the constructions is one of their indices. *)
let rule basis reading i j numbers_differ =
  let xs = reading.arguments.(i) in
  let ys = List.map (fun y -> if List.exists (term_equal y) xs then variant (xs @ reading.others.(j)) y else y)
      reading.others.(j) in
  let eq = make_equation (make_applications (reading.constants.(i), xs), make_applications (reading.constants.(j), ys)) in
  let same = transitivity (sym (specialise_list xs reading.laws.(i)))
      (transitivity (apply_to_term basis.index (assumption eq)) (specialise_list ys reading.laws.(j))) in
  let same = if i < j then same else sym same in
  generalise_list (xs @ ys) (to_equals_falsity (not_intro (discharge eq (modus_ponens (not_elim numbers_differ) same))))

let differ basis =
  let reading = read basis in
  fun i j ->
    if i = j then invalid_arg "constructor distinctness: a constructor is not distinct from itself";
    let low = min i j and high = max i j in
    rule basis reading i j
      (numbers_differ reading low high (apart basis (successors reading low) (successors reading high)))

let all basis =
  let reading = read basis in
  let k = Array.length reading.constants in
  let table = Array.make_matrix k k None in
  for d = 1 to k - 1 do
    (* Each pair on a diagonal is one step from the pair below it. *)
    ignore (List.fold_left (fun differ i ->
        let differ =
          if i = 0 then zero_differs basis (snd (destruct_application (successors reading d)))
          else successors_differ basis (successors reading (i - 1)) (successors reading (i + d - 1)) differ in
        let numbers = numbers_differ reading i (i + d) differ in
        table.(i).(i + d) <- Some (rule basis reading i (i + d) numbers);
        table.(i + d).(i) <- Some (rule basis reading (i + d) i numbers);
        differ) (reflexive zero_term) (List.init (k - d) Fun.id))
  done;
  List.concat_map (fun i -> List.filter_map (fun j -> table.(i).(j)) (List.init k Fun.id)) (List.init k Fun.id)

module Positions = Map.Make (String)

let constructed basis =
  let reading = read basis in
  let positions = List.fold_left (fun positions (position, constant) ->
      Positions.add (fst (destruct_constant constant)) position positions)
      Positions.empty (List.mapi (fun position constant -> position, constant) basis.constructors) in
  fun term ->
    let head, arguments = strip_applications term in
    if not (is_constant head) then None
    else match Positions.find_opt (fst (destruct_constant head)) positions with
      | Some position when List.compare_lengths arguments reading.arguments.(position) = 0 -> Some (position, arguments)
      | Some _ | None -> None
