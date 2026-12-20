open Kernel
open Syntax

let limit = 4096

(* The most visits of the simplification that finishes one normal form. *)
let simplifier_work = 1_000_000

let normal (env : Computation.environment) evaluator =
  let control = env.algebra.control in
  let simplifier = Simp.with_control (Simp.configure env.algebra.simplifier
                                        { Search_control.default with max_steps = simplifier_work }) control in
  fun proposition ->
    let evaluate proposition = match Computation.evaluate evaluator proposition with
      | theorem -> Some theorem
      | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None in
    (* A computation to [⊥] fails, so falsity is found through the negation. *)
    let computed = match evaluate proposition with
      | Some theorem -> theorem
      | None -> match evaluate (make_negation proposition) with
        | Some theorem when alpha_equal (right_side (conclusion theorem)) truth_term ->
            Logic.to_equals_falsity (Logic.from_equals_truth theorem)
        | Some _ | None -> Conversion.reflexive proposition in
    let value = right_side (conclusion computed) in
    if alpha_equal value truth_term || alpha_equal value falsity_term then computed
    else transitivity computed (Simp.simp_conversion simplifier value)

(* The atoms of a proposition: its subterms below the connectives. *)
let rec atoms t found =
  match connective t with
  | Neg a -> atoms a found
  | Conj (a, b) | Disj (a, b) | Imp (a, b) -> atoms b (atoms a found)
  | Eq (a, b) when type_equal (type_of a) prop_type -> atoms b (atoms a found)
  | Truth | Falsity -> found
  | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> t :: found

(* [t] with each subterm equal to [target] replaced by [replacement]. *)
let rec replace target replacement t =
  if term_compare t target = 0 then replacement
  else if is_application t then
    let f, x = destruct_application t in
    let f' = replace target replacement f and x' = replace target replacement x in
    if f' == f && x' == x then t else make_application (f', x')
  else if is_abstraction t then
    let v, body = destruct_abstraction t in
    if List.exists (alpha_equal v) (free_variables target) then t
    else
      let body' = replace target replacement body in
      if body' == body then t else make_abstraction (v, body')
  else t

module Terms = Map.Make (struct type t = term let compare = term_compare end)

(* The signs with which each atom of a proposition occurs, [true] for a
   positive occurrence, added to [found]; [positive] is the sign of the
   proposition itself. Both sides of an equation of propositions occur with
   both signs. *)
let rec signs positive t found =
  let add sign t found =
    Terms.update t (function
        | Some (pos, neg) -> Some (pos || sign, neg || not sign)
        | None -> Some (sign, not sign)) found in
  match connective t with
  | Neg a -> signs (not positive) a found
  | Conj (a, b) | Disj (a, b) -> signs positive b (signs positive a found)
  | Imp (a, b) -> signs positive b (signs (not positive) a found)
  | Eq (a, b) when type_equal (type_of a) prop_type ->
      let both t found = signs true t (signs false t found) in
      both b (both a found)
  | Truth | Falsity -> found
  | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> add positive t found

(* Whether an atom compares something with a natural, as a bound might. *)
let comparison atom =
  match strip_applications atom with
  | Constant ({ name; _ }, _), [ _; t; _ ] -> name = Algebra_laws.order ^ "less" && type_equal (type_of t) nat_type
  | _ -> false

let facts (env : Computation.environment) (goal : Tactics.goal) given =
  let propositions = goal.w :: List.map (fun (_, fact) -> conclusion fact) goal.asl @ List.map conclusion given in
  if not (List.exists comparison (List.fold_left (fun found t -> atoms t found) [] propositions)) then [] else
  let evaluator = Computation.evaluator env { goal with ctx = []; asl = [] } [] in
  match Computation.numerals evaluator with
  | None -> []
  | Some numerals ->
      let control = env.algebra.control in
      let one = Algebra_laws.operation env.algebra.signature ~resolve:env.algebra.resolve ~scope:[]
          (Algebra_laws.operations ^ "one_value") 1 nat_type in
      let literal j = match one with
        | Some one when j = 1 -> one
        | Some _ | None -> Evaluation.natural_machine_term numerals j in
      let value t =
        match Evaluation.natural_machine_value numerals t with
        | Some k -> Some k
        | None when Option.fold ~none:false ~some:(alpha_equal t) one -> Some 1
        | None -> None in
      let entry t =
        type_equal (type_of t) nat_type
        && let head, arguments = strip_applications t in
        is_variable head && List.for_all (fun argument -> Option.is_some (value argument)) arguments in
      let atoms = List.rev (List.fold_left (fun found t -> atoms t found) [] propositions) in
      (* The search refutes the premises with the negated goal, so an atom
         occurs in its problem with the signs it has in the premises and the
         opposite signs it has in the goal. An atom that occurs with one sign
         only needs no fact concluding that sign: in a model of the problem
         and the other facts, the atom may take that value wherever no other
         fact forces the opposite, since the domain facts make exactly one
         assignment of its entries hold. *)
      let occurrences = List.fold_left (fun found t -> signs true t found)
          (signs false goal.w Terms.empty) (List.tl propositions) in
      (* Each bounded entry with its comparison and the least bound met. *)
      let bounded = List.fold_left (fun bounded atom ->
          match strip_applications atom with
          | (Constant ({ name; _ }, _) as head), [ dictionary; t; r ]
            when name = Algebra_laws.order ^ "less" && entry t ->
              (match value r with
               | Some size when size <= limit ->
                   let less = make_application (head, dictionary) in
                   Terms.update t (function
                       | Some (other, smaller) when smaller <= size -> Some (other, smaller)
                       | Some _ | None -> Some (less, size)) bounded
               | Some _ | None -> bounded)
          | _ -> bounded) Terms.empty atoms in
      if Terms.is_empty bounded then []
      else
        let normal = normal env evaluator in
        let hole = make_variable ("entry", nat_type) in
        (* [⊢ ∀h. h < r ⇒ h = 0 ∨ … ∨ h = r − 1], by the comparison's dictionary and [r]. *)
        let covers = ref [] in
        let cover less size =
          match List.find_opt (fun ((less', size'), _) -> size = size' && alpha_equal less less') !covers with
          | Some (_, theorem) -> theorem
          | None ->
              Search_control.step control;
              let below = make_applications (less, [ hole; literal size ]) in
              let x = make_variable ("value", nat_type) in
              let range = make_exists (x, make_conjunction (make_applications (less, [ x; literal size ]),
                                                            make_equation (hole, x))) in
              let witnessed = Logic.exists range hole (Logic.conj (Conversion.assumption below) (Conversion.reflexive hole)) in
              let expansion = Bounded_expansion.procedure env.algebra env.algebra.simplifier range in
              let theorem = Logic.generalise hole (Logic.discharge below
                  (Logic.modus_ponens (fst (Logic.equality_implication_rule expansion)) witnessed)) in
              covers := ((less, size), theorem) :: !covers;
              theorem in
        (* [⊢ ∀h. h = i ⇒ h = j ⇒ ⊥], for distinct literals. *)
        let exclusions = Hashtbl.create 16 in
        let exclusion i j =
          match Hashtbl.find_opt exclusions (i, j) with
          | Some theorem -> Some theorem
          | None ->
              let first = make_equation (hole, literal i) and second = make_equation (hole, literal j) in
              let equal = transitivity (Conversion.sym (Conversion.assumption first)) (Conversion.assumption second) in
              match Evaluation.numeral_value numerals (conclusion equal) with
              | Some decided when alpha_equal (right_side (conclusion decided)) falsity_term ->
                  let falsity = Logic.modus_ponens (Logic.not_elim (Logic.from_equals_falsity decided)) equal in
                  let theorem = Logic.generalise hole (Logic.discharge first (Logic.discharge second falsity)) in
                  Hashtbl.replace exclusions (i, j) theorem;
                  Some theorem
              | Some _ | None -> None in
        (* For an atom's shape, with its holes, the theorems
           [⊢ ∀h̄. h1 = k1 ⇒ … ⇒ A(h̄)] or [… ⇒ ¬A(h̄)] for every assignment,
           each with the truth it concludes and proved only when wanted. *)
        let shapes = ref Terms.empty in
        let rec assignments = function
          | [] -> [ [] ]
          | size :: rest ->
              let tails = assignments rest in
              List.concat (List.init size (fun k -> List.map (fun tail -> k :: tail) tails)) in
        let instances shape holes sizes =
          match Terms.find_opt shape !shapes with
          | Some (sizes', theorems) when sizes' = sizes -> theorems
          | Some _ | None ->
              let theorems = List.filter_map (fun assignment ->
                  let equations = List.map2 (fun h k -> make_equation (h, literal k)) holes assignment in
                  let values = List.map literal assignment in
                  let closed = substitute (List.map2 (fun v h -> v, to_variable h) values holes) shape in
                  match normal closed with
                  | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None
                  | decided ->
                      let result = right_side (conclusion decided) in
                      if not (alpha_equal result truth_term || alpha_equal result falsity_term) then None
                      else Some (alpha_equal result truth_term, lazy (
                        (* [⊢ A(h̄) = A(k̄)] one hole at a time. *)
                        let _, transfer = List.fold_left2 (fun (current, theorem) h (equation, v) ->
                            let predicate = make_abstraction (h, current) in
                            let next = substitute [ v, to_variable h ] current in
                            let congruent = Conversion.apply_to_term predicate (Conversion.assumption equation) in
                            let left = Conversion.beta_conversion (left_side (conclusion congruent)) in
                            let right = Conversion.beta_conversion (right_side (conclusion congruent)) in
                            next, transitivity theorem
                              (transitivity (transitivity (Conversion.sym left) congruent) right))
                            (shape, Conversion.reflexive shape) holes (List.combine equations values) in
                        let equation = transitivity transfer decided in
                        let conclusion =
                          if alpha_equal result truth_term then Logic.from_equals_truth equation
                          else Logic.from_equals_falsity equation in
                        Logic.generalise_list holes (List.fold_right Logic.discharge equations conclusion))))
                  (assignments sizes) in
              shapes := Terms.add shape (sizes, theorems) !shapes;
              theorems in
        let entries_of atom =
          let rec walk t found =
            if Terms.mem t bounded then if List.exists (fun e -> term_compare e t = 0) found then found else found @ [ t ]
            else if is_application t then
              let f, x = destruct_application t in walk x (walk f found)
            else if is_abstraction t then walk (snd (destruct_abstraction t)) found
            else found in
          walk atom [] in
        let domain facts =
          Terms.fold (fun t (less, size) facts ->
              Search_control.step control;
              match cover less size with
              | exception (Simp.Not_applicable | Failure _ | Kernel.Refused _ | Refusal.Refused _) -> facts
              | cover ->
              let cover = Logic.specialise t cover in
              let pairs = List.concat (List.init size (fun i ->
                  List.filter_map (fun j -> Option.map (Logic.specialise t) (exclusion i j))
                    (List.init (size - i - 1) (fun d -> i + d + 1)))) in
              facts @ (cover :: pairs)) bounded facts in
        let atom_facts = List.concat_map (fun atom ->
            Search_control.step control;
            match entries_of atom with
            | [] -> []
            | entries ->
                let sizes = List.map (fun t -> snd (Terms.find t bounded)) entries in
                if List.fold_left ( * ) 1 sizes > limit then []
                else
                  let holes = List.mapi (fun n _ -> make_variable (Printf.sprintf "hole %d" n, nat_type)) entries in
                  let shape = List.fold_left2 (fun shape t h -> replace t h shape) atom entries holes in
                  let positive, negative = Option.value ~default:(true, true) (Terms.find_opt atom occurrences) in
                  List.filter_map (fun (truth, theorem) ->
                      if (truth && negative) || (not truth && positive)
                      then Some (Logic.specialise_list entries (Lazy.force theorem)) else None)
                    (instances shape holes sizes))
            (List.sort_uniq term_compare atoms) in
        let facts = domain [] @ atom_facts in
        if Search_control.tracing control then
          Search_control.report control ~engine:"sat"
            (Printf.sprintf "finite domains: %d bounded entries, %d facts" (Terms.cardinal bounded) (List.length facts));
        facts
