[@@@warning "+4"]

(** The thesis of an [obtain], for the intuitionistic and the classical
    search: a proposition variable concluded only by clauses
    [∀xs. a₁ ⇒ … ⇒ aₙ ⇒ thesis] is the disjunction of their existentials.

    Nothing is trusted: the proof is built through the kernel. *)

open Kernel
open Syntax
open Conversion
open Logic

let case thesis clause =
  let vars, body = strip_forall clause in
  let rec antecedents acc tm =
    match as_implication tm with Some (p, q) -> antecedents (p :: acc) q
    | None -> (List.rev acc, tm)
  in
  let ants, conclusion = antecedents [] body in
  if alpha_equal conclusion thesis && not (List.exists (alpha_equal thesis) vars) && not (List.exists (is_free_in thesis) ants)
  then Some (vars, ants)
  else None

let parts thesis clause =
  match case thesis clause with
  | Some parts -> parts
  | None -> Internal_error.violated "a clause of the thesis lost its shape"

let disjunction thesis clauses =
  let existential clause =
    let vars, ants = parts thesis clause in
    make_iterated_exists (vars, make_conjunctions ants)
  in
  match clauses with [] -> falsity_term | _ -> make_disjunctions (List.map existential clauses)

let clauses env thesis ~rules assumptions =
  let unsettled tm = List.exists (Search.is_meta env) (free_variables tm) in
  if not (is_variable thesis) || Search.is_meta env thesis || not (type_equal (type_of thesis) prop_type)
     || List.exists (is_free_in thesis) rules
  then None
  else
    let rec sort clauses others = function
      | [] -> Some (List.rev clauses, List.rev others)
      | a :: rest ->
          let a = Search.instantiate env a in
          if unsettled a then None
          else if not (is_free_in thesis a) then sort clauses (a :: others) rest
          else if Option.is_some (case thesis a) then sort (a :: clauses) others rest
          else None
    in
    sort [] [] assumptions

let prove thesis clauses th =
  match clauses with
  | [] -> contradiction thesis th
  | _ ->
      let disjuncts = List.map (fun clause -> disjunction thesis [ clause ]) clauses in
      disj_elim disjuncts th
        (fun i disjunct ->
          let clause = List.nth clauses i in
          let vars, ants = parts thesis clause in
          choose_chain_fresh (thesis :: clauses) (List.length vars) disjunct (fun witnesses body ->
              List.fold_left modus_ponens (specialise_list witnesses (assumption clause))
                (conj_parts (List.length ants) body)))
        0
