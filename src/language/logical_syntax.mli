(** The logic's own concrete syntax, declared as notation.

    The connectives, the quantifiers, the truth values and the function type
    arrow are ordinary {!Mixfix} declarations, read from concrete notation
    text exactly as a theory's are, and activated so that they are in scope
    everywhere. Nothing about them is built into the grammar or the printer.

    {v
    →  ->    type arrow, right-associative, 0
    ⇔  <=>   1      ⇒  ==>   2      ∨  \/   3      ∧  /\   4
    ¬  ~     5, prefix
    =        6      ≠  <>    6, abbreviating ¬(s = t)
    ∀  !     ∃  ?     ∃!  ?!     binders
    ⊤  true     ⊥  false     truth values
    v}

    Every infix associates to the right. [⇔] is equality at [prop]. *)

val initial : Syntax_context.t
(** The kernel's initial signature with the logic's notation in scope. *)
