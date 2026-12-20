/* All fields are chosen before constructing the record, so every choice
   temporary remains live until the constructor call. */
struct ManyChoices = {
  a : bool, b : bool, c : bool, d : bool, e : bool, f : bool,
  g : bool, h : bool, i : bool, j : bool, k : bool, l : bool
}

val NewChoices : unit -> ManyChoices
function NewChoices () = undefined

/* A live source variable occupies the first numbered fallback. */
val Collision : bool -> (bool, bool, bool, bool, bool, bool, bool, bool, bool, bool, bool, bool, bool)
function Collision undefined_bool_2 =
  (undefined, undefined, undefined, undefined, undefined, undefined,
   undefined, undefined, undefined, undefined, undefined, undefined, undefined_bool_2)
