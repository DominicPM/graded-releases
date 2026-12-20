(** The simplification of translated Graded terms: the rewrites of a term
    that {!Terms} builds from a Sail expression into the shorter term that
    a generated theory prints, which mean the same. *)

(** The number of free occurrences of a name in a term. *)
val occurrences : string -> Graded.term -> int

(** The names that a pattern binds. *)
val pattern_names : Graded.pattern -> string list

(** A comparison of a term with a constructor, or a disjunction of them:
    the term and the constructor patterns. The translated data types have no
    equality test, so such a comparison is a case analysis. *)
val constructor_tests : Graded.term -> (Graded.term * Graded.pattern list) option

(** The case analysis that chooses the second term for the constructors
    and the third for every other value. *)
val constructor_case : Graded.term * Graded.pattern list -> Graded.term -> Graded.term -> Graded.term

(** The simplified term. *)
val simplify : Graded.term -> Graded.term

(** Keep the arms up to and including the first catch-all, if any. *)
val reachable_arms : (Graded.pattern * Graded.term) list -> (Graded.pattern * Graded.term) list
