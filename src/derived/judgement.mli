(** Exact comparison of the judgements two theorems state. *)
val equal : Kernel.thm -> Kernel.thm -> bool
(** Compare exact contexts, alpha-equivalent hypotheses and conclusions,
    grades and actual kernel axiom dependencies. Every list element charges
    the caller's {!Work_budget}. *)
