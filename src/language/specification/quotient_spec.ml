[@@@warning "+4"]

(** Quotient presentations and their equivalence obligation. *)
open Kernel
open Syntax

type t = { name : Ident.t; projection : Ident.t; parameters : string list; relation : term }

let host spec =
  let wrong () = Refusal.refuse "quotient: the relation must have type τ → τ → prop" in
  match as_function_type (type_of spec.relation) with
  | Some (host, rest) ->
      (match as_function_type rest with
       | Some (host', result) when type_equal host host' && type_equal result prop_type -> host
       | _ -> wrong ())
  | None -> wrong ()

let check spec =
  ignore (host spec);
  (match free_variables spec.relation with
   | [] -> ()
   | variables ->
       Refusal.refuse ("quotient: the relation must be closed, but it has the free variable"
                 ^ (if List.length variables = 1 then " " else "s ")
                 ^ String.concat ", " (List.map (fun v -> fst (destruct_variable v)) variables)));
  if List.length (List.sort_uniq String.compare spec.parameters) <> List.length spec.parameters then
    Refusal.refuse "quotient: the type parameters must be distinct";
  let occurring = List.map destruct_type_variable (term_type_variables spec.relation) in
  List.iter (fun parameter ->
      if not (List.mem parameter occurring) then
        Refusal.refuse ("quotient: the parameter " ^ parameter ^ " does not occur in the relation's type"))
    spec.parameters;
  List.iter (fun variable ->
      if not (List.mem variable spec.parameters) then
        Refusal.refuse ("quotient: the relation mentions the type variable " ^ variable ^ ", which is not a parameter"))
    occurring

let statement relation =
  let host = fst (destruct_function_type (type_of relation)) in
  let x = make_variable ("x", host) and y = make_variable ("y", host) and z = make_variable ("z", host) in
  let related a b = make_applications (relation, [ a; b ]) in
  make_conjunctions
    [
      make_forall (x, related x x);
      make_iterated_forall ([ x; y ], make_implication (related x y, related y x));
      make_iterated_forall ([ x; y; z ], make_implication (related x y, make_implication (related y z, related x z)));
    ]

let obligation spec =
  check spec;
  Matching.beta_norm (statement spec.relation)
