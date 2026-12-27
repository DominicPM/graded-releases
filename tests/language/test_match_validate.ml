(** A match presentation is validated before it is compiled: what it binds,
    its arities and its types are refused when they do not agree. *)
open Graded
open Check

let syntax = Theory.syntax (Theory.import ~name:(Theory_name.of_string "Matches") (Foundation.create (Bootstrap.create ())) [])

let alpha = Kernel.alpha_type
let variable name = Match_spec.Variable (name, alpha)
let name_term name = Kernel.make_variable (name, alpha)

let spec signature clauses : Match_spec.t =
  {name = Ident.of_string "Matches.f"; signature; clauses; context = []}

let clause arguments body : Match_spec.clause = {arguments; guard = None; body}

let binary = Syntax.make_function_type (alpha, Syntax.make_function_type (alpha, alpha))

let () =
  run "a well-formed presentation is accepted" (fun () ->
      succeeds "one argument" (fun () ->
          Match_validate.validate syntax (spec (Syntax.make_function_type (alpha, alpha)) [clause [variable "x"] (name_term "x")]));
      succeeds "two arguments" (fun () ->
          Match_validate.validate syntax (spec binary [clause [variable "x"; variable "y"] (name_term "y")])));
  run "a malformed presentation is refused for its shape" (fun () ->
      let refuses name expected specification =
        refused_with name expected (fun () -> Match_validate.validate syntax specification) in
      refuses "no clause" "match: expected at least one clause" (spec binary []);
      refuses "a name bound twice" "match: pattern binds x more than once"
        (spec binary [clause [variable "x"; variable "x"] (name_term "x")]);
      refuses "a body naming what no pattern binds" "match: unbound pattern variable z"
        (spec binary [clause [variable "x"; variable "y"] (name_term "z")]);
      refuses "clauses of different arities" "match: clauses have different arities"
        (spec binary [clause [variable "x"; variable "y"] (name_term "y"); clause [variable "x"] (name_term "x")]);
      refuses "a body of another type" "match: body has another type"
        (spec (Syntax.make_function_type (alpha, Kernel.prop_type)) [clause [variable "x"] (name_term "x")]);
      refuses "an argument of another type" "match: argument has another type"
        (spec (Syntax.make_function_type (Kernel.prop_type, alpha)) [clause [variable "x"] (name_term "x")]));
  finish ()
