[@@@warning "+4"]

open Kernel
open Syntax

type pattern =
  | Variable of Definition_spec.variable
  | Constructor of term * pattern list
  | And of pattern * pattern
  | Or of pattern * pattern
  | As of pattern * Definition_spec.variable
  | When of pattern * term
  | Literal of term

type clause = { arguments : pattern list; guard : term option; body : term }
type t = { name : Ident.t; signature : simple_type; clauses : clause list; context : Ident.t list }

let rec of_pattern = function
  | Definition_spec.Variable v -> Variable v
  | Constructor (c, ps) -> Constructor (c, List.map of_pattern ps)

let of_definition (s : Definition_spec.t) =
  {
    name = s.name;
    signature = s.signature;
    context = s.context;
    clauses =
      List.map
        (fun (c : Definition_spec.clause) ->
          { arguments = List.map of_pattern c.arguments; guard = None; body = c.body })
        s.clauses;
  }

let rec type_of = function
  | Variable (_, ty) -> ty
  | Constructor (c, ps) -> List.fold_left (fun ty _ -> snd (destruct_function_type ty)) (Kernel.type_of c) ps
  | And (p, _) | Or (p, _) | As (p, _) | When (p, _) -> type_of p
  | Literal literal -> Kernel.type_of literal

let rec variables = function
  | Variable v -> [ v ]
  | Literal _ -> []
  | Constructor (_, ps) -> List.concat_map variables ps
  | Or (p, _) | When (p, _) -> variables p
  | And (p, q) -> variables p @ variables q
  | As (p, v) -> variables p @ [ v ]

let rec terms = function
  | Variable v -> [ make_variable v ]
  | Constructor (c, ps) -> c :: List.concat_map terms ps
  | Or (p, q) | And (p, q) -> terms p @ terms q
  | As (p, v) -> make_variable v :: terms p
  | When (p, g) -> g :: terms p
  | Literal literal -> [ literal ]

let rec map_terms f = function
  | Variable v -> Variable (destruct_variable (f (make_variable v)))
  | Constructor (c, ps) -> Constructor (f c, List.map (map_terms f) ps)
  | And (p, q) -> And (map_terms f p, map_terms f q)
  | Or (p, q) -> Or (map_terms f p, map_terms f q)
  | As (p, v) -> As (map_terms f p, destruct_variable (f (make_variable v)))
  | When (p, g) -> When (map_terms f p, f g)
  | Literal literal -> Literal (f literal)

let map_types substitution = map_terms (instantiate substitution)

(* Each literal stands as a wildcard named apart from the clause's others. *)
let representative ?(literals = ref 0) pattern =
  let rec shape = function
    | Variable v -> Definition_spec.Variable v
    | Literal literal ->
        incr literals;
        Definition_spec.Variable (Printf.sprintf "_·literal%d" !literals, Kernel.type_of literal)
    | Constructor (c, ps) -> Definition_spec.Constructor (c, List.map shape ps)
    | And (p, _) | Or (p, _) | As (p, _) | When (p, _) -> shape p in
  shape pattern

let metadata (s : t) : Definition_spec.t =
  {
    name = s.name;
    signature = s.signature;
    context = s.context;
    clauses =
      List.map
        (fun c ->
          let literals = ref 0 in
          let arguments = List.map (representative ~literals) c.arguments in
          { Definition_spec.quantified = []; arguments; body = c.body })
        s.clauses;
  }

let rec all_variables = function
  | Variable v -> [ v ]
  | Constructor (_, ps) -> List.concat_map all_variables ps
  | And (p, q) | Or (p, q) -> all_variables p @ all_variables q
  | As (p, v) -> v :: all_variables p
  | When (p, _) -> all_variables p
  | Literal _ -> []

let rec equal p q =
  match (p, q) with
  | Variable (a, t), Variable (b, u) -> a = b && Kernel.type_equal t u
  | Constructor (c, ps), Constructor (d, qs) -> alpha_equal c d && List.equal equal ps qs
  | And (p, q), And (r, s) | Or (p, q), Or (r, s) -> equal p r && equal q s
  | As (p, (a, t)), As (q, (b, u)) -> a = b && Kernel.type_equal t u && equal p q
  | When (p, g), When (q, h) -> equal p q && alpha_equal g h
  | Literal l, Literal l' -> alpha_equal l l'
  | (Variable _ | Constructor _ | And _ | Or _ | As _ | When _ | Literal _), _ -> false

let has_literals (s : t) =
  let rec literal = function
    | Literal _ -> true
    | Constructor (_, ps) -> List.exists literal ps
    | And (p, q) | Or (p, q) -> literal p || literal q
    | As (p, _) | When (p, _) -> literal p
    | Variable _ -> false in
  List.exists (fun c -> List.exists literal c.arguments) s.clauses
