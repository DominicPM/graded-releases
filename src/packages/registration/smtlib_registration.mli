(** The handler of [register smtlib_vocabulary]: the decisions and laws that
    the Graded statement of an SMT-LIB script is read with
    ([Smtlib_statement]), and that a proof of it cites.

    The statement decides a condition by a truth value: a comparison or an
    equation by the vocabulary's decisions, and any other condition
    classically. A proof by [smt] reads a decision only through its law,
    which it cites by the name the vocabulary's declaration gives it, so
    that the prover names no law of the library.

    The term roles, each required:
    - [less], [less_equal] and [equal]: the decisions of [<], [≤] and [=],
      of type [α → α → B], where [B] is the truth values;
    - [lift]: the proposition a truth value denotes, of type [B → prop];
    - [drop]: the classical truth value of a proposition, of type
      [prop → B].

    The laws, each required and placed by the shape of its statement, a
    fact that conjoins laws, as a function's equations do, giving each, with
    [d] the decision of its role and [t] the truth value that [lift] takes
    to [⊤]:
    - [less] and [less_equal]: [(d x y = t) ⇔ R x y], for a relation [R];
    - [equal]: [(d x y = t) ⇔ x = y];
    - [lift_true] and [lift_false]: [lift t = ⊤] and [lift f = ⊥];
    - [drop]: [lift (drop p) ⇔ p].

    A fact of no such shape, a decision that is none of the three, a law
    given twice, a law missing, and a decision whose truth value is not
    [lift]'s true one are each refused, naming the fact or the law. *)

include Registration_handler.S

val laws : string list
(** The roles of the laws, in the order the registry stores them. *)
