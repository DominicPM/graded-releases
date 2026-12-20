(** Kernel observations only, with no proof construction. *)

[@@@warning "+4"]
module K = Kernel

let same compare left right =
  let rec equal left right =
    Work_budget.step ();
    match left, right with
    | [], [] -> true
    | left :: xs, right :: ys -> compare left right = 0 && equal xs ys
    | _ -> false in
  equal left right

let equal expected actual =
  same K.term_compare (K.context expected) (K.context actual)
  && same K.alpha_compare (K.hypotheses expected) (K.hypotheses actual)
  && K.alpha_equal (K.conclusion expected) (K.conclusion actual)
  && World.equal (K.grade expected) (K.grade actual)
  && same String.compare (K.axiom_dependencies expected) (K.axiom_dependencies actual)
