[@@@warning "+4"]

open Match_spec
module Names = Shared_map.Make (String)

type entry = {
  name : Ident.t;
  parameters : Definition_spec.variable list;
  pattern : Match_spec.pattern;
  range : Source.range;
}

type t = entry Names.t

let empty = Names.empty
let find = Names.find_opt
let mem = Names.mem
let bindings = Names.bindings

let equal a b =
  List.map fst a.parameters = List.map fst b.parameters
  && List.equal (fun (_, t) (_, u) -> Kernel.type_equal t u) a.parameters b.parameters
  &&
  let rec eq p q =
    (* Patterns of different forms are unequal, whichever forms they are. *)
    ((match (p, q) with
    | Match_spec.Variable (a, t), Variable (b, u) -> a = b && Kernel.type_equal t u
    | Constructor (c, ps), Constructor (d, qs) -> Kernel.alpha_equal c d && List.equal eq ps qs
    | And (p, q), And (r, s) | Or (p, q), Or (r, s) -> eq p r && eq q s
    | As (p, (a, t)), As (q, (b, u)) -> a = b && Kernel.type_equal t u && eq p q
    | When (p, g), When (q, h) -> eq p q && Kernel.alpha_equal g h
    | Literal l, Literal l' -> Kernel.alpha_equal l l'
    | _ -> false) [@warning "-4"])
  in
  eq a.pattern b.pattern

let agree refuse name a b = if equal a b then a else refuse name

let add signature entry table =
  let variables = Match_spec.variables entry.pattern in
  let public = List.filter (fun (n, _) -> not (String.starts_with ~prefix:"_·" n)) variables in
  if
    not
      (List.equal
         (fun (a, t) (b, u) -> a = b && Kernel.type_equal t u)
         (List.sort compare entry.parameters) (List.sort compare public))
  then Refusal.refuse "a pattern alias must bind each declared parameter exactly once and no other names";
  List.iter
    (fun term ->
      List.iter
        (fun v ->
          if
            not
              (List.exists
                 (fun binding -> Kernel.term_equal (Kernel.make_variable binding) v)
                 (Match_spec.all_variables entry.pattern))
          then Refusal.refuse "pattern alias contains an uncaptured variable")
        (Kernel.free_variables term))
    (Match_spec.terms entry.pattern);
  List.iter
    (fun term ->
      if not (Kernel.Signature.admits_term signature term) then
        Refusal.refuse "pattern alias belongs to another signature")
    (Match_spec.terms entry.pattern);
  let name = Ident.to_string entry.name in
  let refuse name = Refusal.refuse ("conflicting pattern alias " ^ name) in
  Names.update name (function None -> Some entry | Some old -> Some (agree refuse name old entry)) table

let merge tables =
  List.fold_left (Names.union (fun n a b -> Some (agree (Context_merge.refuse "pattern alias") n a b))) empty tables
let difference left right = if left == right then Names.empty else Names.filter (fun n _ -> not (Names.mem n right)) left
let map_origins relocate table = Names.map (fun entry -> { entry with range = relocate entry.range }) table
