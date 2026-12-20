[@@@warning "+4"]

(** Typed presentations of defining equations; see the interface. *)
open Kernel
open Syntax

type variable = string * simple_type

type pattern =
  | Variable of variable
  | Constructor of term * pattern list

type clause = {
  quantified : variable list;
  arguments : pattern list;
  body : term;
}

type t = { name : Ident.t; signature : simple_type; clauses : clause list; context : Ident.t list }

let rec pattern_term = function
  | Variable v -> make_variable v
  | Constructor (head, patterns) -> make_applications (head, List.map pattern_term patterns)

let rec pattern_variables = function
  | Variable v -> [v]
  | Constructor (_, patterns) -> List.concat_map pattern_variables patterns

let equations spec =
  let f = make_variable (Ident.to_string spec.name, spec.signature) in
  make_conjunctions (List.map (fun cl ->
      make_iterated_forall (List.map make_variable cl.quantified,
        make_equation (make_applications (f, List.map pattern_term cl.arguments), cl.body))) spec.clauses)

let of_equations eqs =
  let heads = List.map (fun tm ->
      let vars, body = strip_forall tm in
      let l, r = match as_equation body with Some matched -> matched | None -> Refusal.refuse "define: every clause must be an equation" in
      let f, args = strip_applications l in
      if not (is_variable f) then Refusal.refuse "define: the left side of an equation must apply the function being defined";
      (vars, f, args, r)) (strip_conjunctions eqs) in
  let _, f, _, _ = Internal_error.head heads in
  let name, signature = destruct_variable f in
  let rec pattern tm =
    if is_variable tm then Variable (destruct_variable tm)
    else
      let head, args = strip_applications tm in
      if not (is_constant head) then
        Refusal.refuse "define: a pattern is a variable or a constructor applied to patterns";
      Constructor (head, List.map pattern args)
  in
  let clauses = List.map (fun (vars, head, args, body) ->
      if not (alpha_equal head f) then Refusal.refuse "define: every equation must define the same function";
      { quantified = List.map destruct_variable vars; arguments = List.map pattern args; body }) heads in
  { name = Ident.of_string name; signature; clauses; context = [] }
