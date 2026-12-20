[@@@warning "+4"]

let apart = Pattern_match.apart
let constructor_name = Pattern_match.constructor_name
let is_constructor (syntax : Syntax_context.t) = Datatype_registry.is_constructor syntax.datatypes
let apply_constant = Recursive_expression.apply_constant
let tree_variables = Function_induction.tree_variables
let map_tree = Match_tree.map_tree
let cases_with_equations = Pattern_match.cases_with_equations
let complete_equations = Pattern_match.complete_equations
