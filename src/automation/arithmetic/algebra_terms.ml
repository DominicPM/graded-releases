[@@@warning "+4"]

(** Term recognition and tables shared by the arithmetic methods.  See the
    interface. *)

open Kernel

let app1 f t = match t with
  | Application (g, x, _) when alpha_equal g f -> Some x
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

let app2 f t = match t with
  | Application (Application (g, x, _), y, _) when alpha_equal g f -> Some (x, y)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

let app1o f t = Option.bind f (fun f -> app1 f t)
let app2o f t = Option.bind f (fun f -> app2 f t)

let is_suc t = match t with Application (Constant ({ name = "Suc"; _ }, _), _, _) -> true | Variable _ | Constant _ | Application _ | Abstraction _ -> false

let mix acc value = (acc * 65599 + value) land max_int

let type_hash ty =
  let budget = ref 6 in
  let rec go acc ty =
    if !budget = 0 then acc
    else (
      decr budget;
      match ty with
      | Type_variable name -> mix (mix acc 1) (Hashtbl.hash name)
      | Type_application (symbol, arguments, _) -> List.fold_left go (mix (mix acc 2) symbol.stamp) arguments) in
  go 0 ty

(* The first nodes in pre-order: enough to tell apart the terms a method
   meets, which differ near the top, at a cost independent of their size. *)
let alpha_hash t =
  let budget = ref 48 in
  let rec bound_index v i = function
    | [] -> None
    | b :: rest -> if term_equal b v then Some i else bound_index v (i + 1) rest in
  let rec go binders acc t =
    if !budget = 0 then acc
    else (
      decr budget;
      match t with
      | Variable { var_name = name; var_ty = ty; _ } ->
          (match bound_index t 0 binders with
           | Some i -> mix (mix acc 1) i
           | None -> mix (mix (mix acc 2) (Hashtbl.hash name)) (type_hash ty))
      | Constant (symbol, ty) -> mix (mix (mix acc 3) symbol.stamp) (type_hash ty)
      | Application (f, x, _) -> go binders (go binders (mix acc 4) f) x
      | Abstraction (v, body, _) -> go (var_term v :: binders) (mix acc 5) body) in
  go [] 17 t

(* Keys compared as written are hashed by the hash each term carries of its
   whole structure: a hash of the first nodes alone gives every deep term of
   one shape, as a long chain of successors, the same bucket. *)
module Terms = Hashtbl.Make (struct
  type t = term
  let equal = term_equal
  let hash = term_hash
end)

module Alpha = Hashtbl.Make (struct
  type t = term
  let equal = alpha_equal
  let hash = alpha_hash
end)

let hash_ints values = List.fold_left (fun acc i -> mix acc (i + 1)) 17 values

module Monomials = Hashtbl.Make (struct
  type t = int list
  let equal = ( = )
  let hash = hash_ints
end)

let memo find add table key build =
  match find table key with
  | Some value -> value
  | None -> let value = build () in add table key value; value

type atoms = { index : int Alpha.t; mutable terms : term array; mutable count : int }

let atoms () = { index = Alpha.create 16; terms = [||]; count = 0 }

let atom_index atoms t =
  match Alpha.find_opt atoms.index t with
  | Some i -> i
  | None ->
      let i = atoms.count in
      if i = Array.length atoms.terms then begin
        let grown = Array.make (max 16 (2 * i)) t in
        Array.blit atoms.terms 0 grown 0 i;
        atoms.terms <- grown
      end;
      atoms.terms.(i) <- t;
      atoms.count <- i + 1;
      Alpha.add atoms.index t i;
      i

let atom atoms i =
  if i < 0 || i >= atoms.count then invalid_arg "Algebra_terms.atom: no such atom";
  atoms.terms.(i)

let instantiate ~engine (vars, th) args =
  if List.length vars <> List.length args then invalid_arg (engine ^ ": a law instantiated at the wrong arity");
  Conversion.instantiate_theorem (List.combine args (List.map to_variable vars)) th

let available law key = match law key with _ -> true | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> false
