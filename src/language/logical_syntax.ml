[@@@warning "+4"]

(** The logic's notation is read from the same declarations a theory would
    write, in dependency order: the type arrow first, since the typed
    constants of the rest are written with it. It belongs to the built-in
    base theory, so its names are in the [Foundation] namespace. *)

let declarations = [
  {|notation type Foundation.function : infixr "→" | "->" at 0 = fun|};
  {|notation Foundation.truth : "⊤" | "true" at 1001 = @c("T", prop)|};
  {|notation Foundation.falsity : "⊥" | "false" at 1001 = @c("F", prop)|};
  {|notation Foundation.equivalence : infixr "⇔" | "<=>" at 1 = @c("=", prop → prop → prop)|};
  {|notation Foundation.implication : infixr "⇒" | "==>" at 2 = @c("==>", prop → prop → prop)|};
  {|notation Foundation.disjunction : infixr "∨" | "\\/" at 3 = @c("\\/", prop → prop → prop)|};
  {|notation Foundation.conjunction : infixr "∧" | "/\\" at 4 = @c("/\\", prop → prop → prop)|};
  {|notation Foundation.negation : prefix "¬" | "~" at 5 = @c("~", prop → prop)|};
  {|notation Foundation.equality : infixr "=" at 6 = @c("=", α → α → prop)|};
  {|notation Foundation.inequality : left:7 "≠" | "<>" right:6 at 6 = ¬(left = right)|};
  {|notation Foundation.universal : binder "∀" | "!" = @c("!", (α → prop) → prop)|};
  {|notation Foundation.existential : binder "∃" | "?" = @c("?", (α → prop) → prop)|};
  {|notation Foundation.unique_existential : binder "∃!" | "?!" = @c("?!", (α → prop) → prop)|};
]

let initial =
  List.fold_left (fun (context : Syntax_context.t) text ->
      let source = Source.make ~uri:"<logical syntax>" ~version:0 text in
      let notation = Notation_syntax.parse context ~scope:Namespace.empty (Source.whole source) in
      {context with notation = Notation.activate_mixfix context.notation notation})
    Syntax_context.empty declarations
