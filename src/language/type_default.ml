[@@@warning "+4"]

(** Defaults for the type variables of declared constants. *)

module Names = Shared_map.Make (String)

type default = { variable : string; value : Kernel.simple_type }

type t = default list Names.t

let empty = Names.empty

let is_empty = Names.is_empty

let constants table = List.map fst (Names.bindings table)

let find table name = Option.value ~default:[] (Names.find_opt name table)

let variables ty =
  List.filter_map (function Kernel.Type_variable name -> Some name | Kernel.Type_application _ -> None) (Kernel.type_variables ty)

let check ty defaults =
  let own = Hashtbl.create 32 in
  List.iter (fun variable -> Work_budget.step (); Hashtbl.replace own variable ()) (variables ty);
  let counts = Hashtbl.create (List.length defaults) in
  List.iter (fun {variable; _} ->
      Work_budget.step ();
      Hashtbl.replace counts variable (1 + Option.value ~default:0 (Hashtbl.find_opt counts variable))) defaults;
  List.iter (fun {variable; _} ->
      Work_budget.step ();
      if Hashtbl.find counts variable > 1 then
        Refusal.refuse (Printf.sprintf "%s is given a default twice" variable)) defaults;
  let dependencies = Hashtbl.create (List.length defaults) in
  List.iter
    (fun { variable; value } ->
      Work_budget.step ();
      if not (Hashtbl.mem own variable) then
        Refusal.refuse (Printf.sprintf "%s is not a type variable of the constant's type" variable);
      let others = variables value in
      List.iter
        (fun other ->
          Work_budget.step ();
          if other = variable then Refusal.refuse (Printf.sprintf "the default of %s mentions %s itself" variable variable)
          else if not (Hashtbl.mem own other) then
            Refusal.refuse (Printf.sprintf "the default of %s mentions %s, which is not a type variable of the constant's type"
                              variable other))
        others;
      Hashtbl.add dependencies variable others)
    defaults;
  (* A default may mention a variable that has a default of its own, as long
     as following them never comes back to where it began. Shared descendants
     are visited once rather than once for every path leading to them. *)
  let active = Hashtbl.create (List.length defaults) and complete = Hashtbl.create (List.length defaults) in
  let rec visit path variable =
    Work_budget.step ();
    if Hashtbl.mem active variable then
      Refusal.refuse (Printf.sprintf "the defaults of %s depend on one another" (String.concat ", " (List.rev path)))
    else if not (Hashtbl.mem complete variable) then (
      Hashtbl.add active variable ();
      List.iter (visit (variable :: path)) (Option.value ~default:[] (Hashtbl.find_opt dependencies variable));
      Hashtbl.remove active variable;
      Hashtbl.add complete variable ())
  in
  List.iter (fun default -> visit [] default.variable) defaults

let add signature name defaults table =
  if Names.mem name table then Refusal.refuse (Printf.sprintf "%s already has its defaults" name);
  if not (List.for_all (fun default -> Kernel.Signature.admits_type signature default.value) defaults) then
    Refusal.refuse "type default belongs to another signature";
  check (Kernel.constant_type signature name) defaults;
  if defaults = [] then table else Names.add name defaults table

let merge tables =
  let agree name left right =
    if List.equal (fun a b -> a.variable = b.variable && Kernel.type_equal a.value b.value) left right then left
    else Context_merge.refuse "type defaults for" name in
  (* A table physically equal to one joined already adds nothing. *)
  let distinct = List.rev (List.fold_left (fun distinct table ->
      if List.memq table distinct then distinct else table :: distinct) [] tables) in
  List.fold_left (Names.union (fun name left right -> Some (if left == right then left else agree name left right)))
    empty distinct
