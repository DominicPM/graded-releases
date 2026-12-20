(** Whether a signature declares everything a theorem mentions, as
    {!Kernel.Signature.admits} decides it, remembering the theorems it
    admitted. Every goal of an open locale holds the locale's facts, so the
    same signature is asked about the same tens of thousands of theorems by
    each lemma, and more than once by each proof.

    What is remembered is the kernel's own answer, under that signature object
    for that theorem object: a theorem built anew, as a lemma's assumptions
    are, or a signature extended by a declaration, is decided afresh. It says
    nothing of the theorem's grade, hypotheses or variables, which depend on
    the goal and are checked against each goal. *)

val admits : Kernel.signature -> Kernel.thm -> bool
