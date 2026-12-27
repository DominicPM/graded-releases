[@@@warning "+4"]

open Kernel

type t = {
  codata : Ident.t;
  ty : simple_type;
  observation : term;
  layer : Ident.t;
  constructors : term list;
  arities : int list;
  case : term;
  view_constructors : thm list;
  exhaust : thm;
  distinct : thm list;
  injective : thm list;
  case_simps : thm list;
  case_view : thm;
  extensional : thm;
}

let refuse codata message = Refusal.refuse ("view of " ^ Ident.to_string codata ^ ": " ^ message)

(* The number of fields of a constructor of [ty], from its type. *)
let arity codata ty constructor =
  let rec fields count constructor_type =
    if type_equal constructor_type ty then count
    else match Syntax.as_function_type constructor_type with
      | Some (_, result) -> fields (count + 1) result
      | None -> refuse codata (fst (Syntax.destruct_constant constructor) ^ " does not construct the codata") in
  fields 0 (type_of constructor)

let make ~codata ~ty ~observation ~layer ~constructors ~case ~view_constructors ~exhaust ~distinct ~injective
    ~case_simps ~case_view ~extensional =
  List.iter (fun constructor ->
      if not (Syntax.is_constant constructor) then refuse codata "a view constructor must be a constant") constructors;
  let arities = List.map (arity codata ty) constructors in
  List.iter (fun theorem ->
      if hypotheses theorem <> [] || free_variables (conclusion theorem) <> [] then
        refuse codata "its facts must be closed and free of hypotheses")
    ((exhaust :: case_view :: extensional :: view_constructors) @ distinct @ injective @ case_simps);
  (* [exhaust] is ∀s. ∨_C ∃xs. s = C xs over the constructors in order. *)
  let shaped = match Syntax.strip_forall (conclusion exhaust) with
    | [ value ], body ->
        let alternatives = Syntax.strip_disjunctions body in
        List.length alternatives = List.length constructors
        && List.for_all2 (fun alternative constructor ->
            let fields, equation = Syntax.strip_exists alternative in
            Syntax.is_equation equation
            && (let left, right = Syntax.destruct_equation equation in
                term_equal left value
                && (let head, arguments = Syntax.strip_applications right in
                    term_equal head constructor && List.length arguments = List.length fields
                    && List.for_all2 term_equal arguments fields)))
          alternatives constructors
    | _ -> false in
  if not shaped then refuse codata "exhaust must state that every value is one of the constructors, in order";
  { codata; ty; observation; layer; constructors; arities; case; view_constructors; exhaust; distinct; injective;
    case_simps; case_view; extensional }

let constructor_names view = List.map (fun constructor -> fst (Syntax.destruct_constant constructor)) view.constructors

module Names = Shared_map.Make (String)

type state = t Names.t

let empty = Names.empty

let entries state = List.map (fun (name, view) -> Ident.of_string name, view) (Names.bindings state)

let find state name = Names.find_opt (Ident.to_string name) state

let of_constructor state name =
  let name = Ident.to_string name in
  Names.fold (fun _ view found ->
      match found with
      | Some _ -> found
      | None -> if List.mem name (constructor_names view) then Some view else None) state None

let register state view =
  let name = Ident.to_string view.codata in
  if Names.mem name state then Refusal.refuse ("codata " ^ name ^ " already has a view");
  List.iter (fun constructor ->
      match of_constructor state (Ident.of_string constructor) with
      | Some other -> Refusal.refuse ("the constructor " ^ constructor ^ " already belongs to the view of " ^ Ident.to_string other.codata)
      | None -> ()) (constructor_names view);
  Names.add name view state

let same_theorems = List.equal (fun a b -> Syntax.compare_thm a b = 0)

let same a b =
  a == b
  || (Ident.to_string a.codata = Ident.to_string b.codata && type_equal a.ty b.ty && term_equal a.observation b.observation
      && Ident.to_string a.layer = Ident.to_string b.layer && List.equal term_equal a.constructors b.constructors
      && term_equal a.case b.case && same_theorems a.view_constructors b.view_constructors
      && same_theorems [ a.exhaust ] [ b.exhaust ] && same_theorems a.distinct b.distinct
      && same_theorems a.injective b.injective && same_theorems a.case_simps b.case_simps
      && same_theorems [ a.case_view; a.extensional ] [ b.case_view; b.extensional ])

(* The views are joined by name; registering each in name order would
   refuse a constructor of an earlier view's, naming the first of them. *)
let merge states =
  let views = Context_merge.named_maps ~kind:"codata view" ~empty ~union:Names.union ~for_all:Names.for_all ~find_opt:Names.find_opt ~equal:same states in
  let owners = Hashtbl.create 16 in
  Names.iter (fun _ view ->
      List.iter (fun constructor ->
          match Hashtbl.find_opt owners constructor with
          | Some other -> Refusal.refuse ("the constructor " ^ constructor ^ " already belongs to the view of " ^ Ident.to_string other.codata)
          | None -> ()) (constructor_names view);
      List.iter (fun constructor -> if not (Hashtbl.mem owners constructor) then Hashtbl.add owners constructor view)
        (constructor_names view)) views;
  views
