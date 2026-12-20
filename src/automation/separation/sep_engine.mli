(** The separation entailment method: it proves an entailment [P ⊢ Q]
    between assertions of a registered separation logic ({!Sep_vocabulary})
    by cancelling the atoms of [Q] against those of [P].

    The engine searches and the registered laws prove. It
    - reads both sides as separating conjunctions of atoms, up to
      associativity, commutativity and the unit, each normalisation a
      bi-entailment of the laws;
    - moves each pure atom [⌜p⌝] of [P] into the assumptions, by the pure
      elimination law, and fixes the witness of each existential atom of
      [P], by the existential laws;
    - opens each existential atom of [Q] with an unknown witness, which the
      cancellation determines, and proves each pure atom of [Q] by the
      discharger;
    - cancels each atom of [Q] against an atom of [P] it matches, trying
      the atoms of [P] in order and backtracking, and else rewrites atoms of
      [P] by a [[sep]] rule ({!Sep_rules}) whose side conditions the
      discharger proves;
    - frames what is left of [P] into an atom [true] of [Q] where the logic
      has one, or into an existential assertion's witness that [Q] leaves
      as a bare atom.

    The discharger tries, in the order given, the tactics it is given on
    each pure condition, with the goal's premises and the pure facts of [P]
    as assumptions. A side condition of a law that none proves, a pure atom
    of [Q] none proves, and hypothesis atoms left over with no frame, as the
    residual [F ⊢ emp] where the logic eliminates its unit, are returned as
    subgoals. A goal atom nothing cancels fails the method, the message
    naming the atom and why each candidate failed. *)

open Kernel

type discharger = string * Tactics.tactic
(** A named tactic for pure conditions, which must close the goal it is
    given. *)

type config = {
  control : Search_control.t;
  specs : Wp_rules.t;  (** Contract entailments. *)
  rules : Sep_rules.t;  (** The [[sep]] rules of the call. *)
  depth : int;  (** The [[sep]] rule applications allowed on one branch. *)
  dischargers : discharger list;  (** In the order they are tried. *)
  show : term -> string;  (** How the failure report prints a term. *)
}

val tactic : ?wp:(Tactics.goal -> thm option) -> ?defer_wp:(term -> bool) -> config -> Syntax_context.t -> Tactics.tactic
(** Prove the entailment goal, leaving the subgoals described above.
    [wp] may prove a final program assertion revealed by structural steps,
    under the hypotheses and witnesses those steps introduced. [defer_wp] can
    instead expose such an obligation, binding its local facts and variables. *)
