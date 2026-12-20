(** The derived natural-deduction rules of the paper's Figure 3, and
    helpers for iterated connectives.  Nothing here is trusted.  Each rule
    is a proforma theorem, proved once from the kernel's connective
    definitions and then instantiated, so a rule's grade is the join of its
    premises' grades with the support of any new syntax. *)

open Kernel

(** {1 The connective definitions} *)

(** The definition of one of the logic's constants, as recorded in
    {!Kernel.Signature.initial}; raises [Not_found] for any other name. *)
val the_definition : string -> thm

(** [⊢ ⊤ = ((λp. p) = (λp. p))]. *)
val t_def : thm

(** [⊢ (∧) = λp q. (λf. f p q) = (λf. f ⊤ ⊤)]. *)
val and_def : thm

(** [⊢ (⇒) = λp q. (p ∧ q) = p]. *)
val imp_def : thm

(** [⊢ (∀) = λP. P = (λx. ⊤)]. *)
val forall_def : thm

(** [⊢ (∃) = λP. ∀q. (∀x. P x ⇒ q) ⇒ q]. *)
val exists_def : thm

(** [⊢ (∨) = λp q. ∀r. (p ⇒ r) ⇒ (q ⇒ r) ⇒ r]. *)
val or_def : thm

(** [⊢ ⊥ = ∀p. p]. *)
val f_def : thm

(** [⊢ (¬) = λp. p ⇒ ⊥]. *)
val not_def : thm

(** [⊢ (∃!) = λP. (∃) P ∧ ∀x y. P x ∧ P y ⇒ x = y]. *)
val uexists_def : thm

(** {1 Truth} *)

(** TrueI: [⊢ ⊤]. *)
val truth : thm

(** From [⊢ p = ⊤] derive [⊢ p]. *)
val from_equals_truth : thm -> thm

(** From [⊢ p] derive [⊢ p = ⊤]. *)
val to_equals_truth : thm -> thm

(** {1 Conjunction} *)

(** ConjI: from [⊢ p] and [⊢ q] derive [⊢ p ∧ q]. *)
val conj : thm -> thm -> thm

(** ConjE1: from [⊢ p ∧ q] derive [⊢ p]. *)
val left_conjunct : thm -> thm

(** ConjE2: from [⊢ p ∧ q] derive [⊢ q]. *)
val right_conjunct : thm -> thm

(** Both conjuncts. *)
val conjunct_pair : thm -> thm * thm

(** {1 Implication} *)

(** ImpE: from [⊢ p ⇒ q] and [⊢ p] derive [⊢ q]. *)
val modus_ponens : thm -> thm -> thm

(** ImpI: [discharge p th] derives [G − p ⊢ p ⇒ q] from [G ⊢ q]. *)
val discharge : term -> thm -> thm

(** Discharge every hypothesis. *)
val discharge_all : thm -> thm

(** From [⊢ p ⇒ q] derive [p ⊢ q]. *)
val undischarge : thm -> thm

(** Undischarge every leading antecedent. *)
val undischarge_all : thm -> thm

(** Add a hypothesis. *)
val add_assum : term -> thm -> thm

(** From [⊢ p ⇒ q] and [⊢ q ⇒ p] derive [⊢ p = q]. *)
val implication_antisymmetry_rule : thm -> thm -> thm

(** From [⊢ p = q] derive [⊢ p ⇒ q] and [⊢ q ⇒ p]. *)
val equality_implication_rule : thm -> thm * thm

(** From [⊢ p ⇒ q] and [⊢ q ⇒ r] derive [⊢ p ⇒ r]. *)
val imp_trans : thm -> thm -> thm

(** {1 Quantifiers} *)

(** The rules accept quantifier constants applied to any predicate of the
    appropriate type, including eta-contracted predicates without an explicit
    lambda abstraction. *)

(** ForallE: [specialise t th] derives [⊢ P t] from [⊢ ∀x. P x], joining the
    support of [t]. *)
val specialise : term -> thm -> thm

(** Specialise several outer universals in turn. *)
val specialise_list : term list -> thm -> thm

(** ForallI: [generalise x th] derives [G ⊢ ∀x. P] from [G ⊢ P], for [x] free in
    no hypothesis; [x] leaves the context. *)
val generalise : term -> thm -> thm

(** Generalise several variables, the first outermost. *)
val generalise_list : term list -> thm -> thm

(** ExistsI: [exists (∃x. P x) t th] derives [⊢ ∃x. P x] from
    [th : ⊢ P t]; the witness's variables remain in the context. *)
val exists : term -> term -> thm -> thm

(** From [⊢ P] derive [⊢ ∃v. P] with witness [v]. *)
val simple_exists : term -> thm -> thm

(** ExistsE: [choose v th1 th2] derives [G ⊢ Q] from [th1 : ⊢ ∃x. P x] and
    [th2 : G, P v ⊢ Q], for [v] free in neither [Q] nor the rest of [G]. *)
val choose : term -> thm -> thm -> thm

(** {1 Disjunction, negation and falsity} *)

(** DisjI1: [left_disjunction th q] derives [⊢ p ∨ q] from [th : ⊢ p]. *)
val left_disjunction : thm -> term -> thm

(** DisjI2: [right_disjunction p th] derives [⊢ p ∨ q] from [th : ⊢ q]. *)
val right_disjunction : term -> thm -> thm

(** DisjE: from [⊢ p ∨ q], [G1, p ⊢ r] and [G2, q ⊢ r] derive [⊢ r], joining
    the grades of all three premises. *)
val disj_cases : thm -> thm -> thm -> thm

(** From [⊢ ¬p] derive [⊢ p ⇒ ⊥]. *)
val not_elim : thm -> thm

(** From [⊢ p ⇒ ⊥] derive [⊢ ¬p]. *)
val not_intro : thm -> thm

(** From [⊢ ¬p] derive [⊢ p = ⊥]. *)
val to_equals_falsity : thm -> thm

(** From [⊢ p = ⊥] derive [⊢ ¬p]. *)
val from_equals_falsity : thm -> thm

(** FalseE: [contradiction p th] derives [⊢ p] from [th : ⊢ ⊥]. *)
val contradiction : term -> thm -> thm

(** {1 Unique existence} *)

(** From [⊢ ∃!x. P x] derive [⊢ ∃x. P x]. *)
val existence : thm -> thm

(** From [⊢ ∃!x. P x] derive [⊢ ∀x y. P x ∧ P y ⇒ x = y], beta-reduced. *)
val uniqueness : thm -> thm

(** From [⊢ ∃x. P x] and [⊢ ∀x y. P x ∧ P y ⇒ x = y] derive [⊢ ∃!x. P x];
    the uniqueness theorem is compared after beta-normalisation. *)
val uexists_intro : thm -> thm -> thm

(** {1 Iterated connectives} *)

(** The conjuncts of an iterated conjunction, splitting fully. *)
val conjuncts : thm -> thm list

(** The right-nested conjunction of a list of theorems; [⊢ ⊤] for none. *)
val list_conj : thm list -> thm

(** The [k] conjuncts of a right-nested conjunction of [k] parts: none for
    [k = 0], the theorem itself for [k = 1]. A negative [k] raises
    [Invalid_argument]. *)
val conj_parts : int -> thm -> thm list

(** [exists_chain (∃x1 ... xn. P) [w1; ...; wn] th] derives the chain from
    [th : ⊢ P[w1/x1, ..., wn/xn]]. *)
val exists_chain : term -> term list -> thm -> thm

(** [choose_chain_fresh avoid k th cont] eliminates the [k] outer
    existentials of [th], passing fresh witnesses (avoiding [avoid]) and the
    assumed body to [cont]. *)
val choose_chain_fresh : term list -> int -> thm -> (term list -> thm -> thm) -> thm

(** [choose_chain k th cont] eliminates the [k] outer existentials of [th],
    passing the assumed body to [cont]. *)
val choose_chain : int -> thm -> (thm -> thm) -> thm

(** [disj_inject ds i th] injects a proof of the [i]th of the disjuncts [ds],
    counting from zero, into their right-nested disjunction. Fails when [i]
    is out of range or [th] does not prove that disjunct. *)
val disj_inject : term list -> int -> thm -> thm

(** [disj_elim ds th cont 0] eliminates a proof [th] of the right-nested
    disjunction of [ds]; [cont i th_i] proves the goal from the [i]th
    disjunct. *)
val disj_elim : term list -> thm -> (int -> thm -> thm) -> int -> thm

(** [disj_map ds th f] derives the right-nested disjunction of the
    conclusions of [f i th_i], counting from zero, from a proof [th] of the
    right-nested disjunction of [ds], where [th_i] assumes the [i]th
    disjunct. It takes a number of rules linear in the disjuncts, where
    {!disj_elim} with a {!disj_inject} in each case takes a quadratic one. *)
val disj_map : term list -> thm -> (int -> thm -> thm) -> thm

(** {1 Specialisation and generalisation} *)

(** Predict the fresh parameters and resulting statement of
    {!specialise_all_variables}, without deriving a theorem. The parameters
    are named apart from the same hypotheses, context and [avoid] terms,
    including shadowed binders and names shared across types. This syntax
    preview grants no proof authority; a consumer must specialise the actual
    theorem to these exact parameters and check the resulting statement. *)
val specialise_all_preview : term list -> thm -> term list * term

(** [specialise_all_variables avoid th] specialises every outer universal of
    [th] to a fresh variable, named apart from every variable free in [avoid]
    and in the theorem's hypotheses and context whatever its type, and returns
    the variables. *)
val specialise_all_variables : term list -> thm -> term list * thm

(** Specialise every outer universal to a fresh variable. *)
val specialise_all : thm -> thm

(** [rename_outer_universals fresh th] renames the outer universals of [th],
    one new variable for each in order, without changing what the theorem
    says: the two statements differ only in the names of bound variables.
    No new variable may occur free in the theorem's conclusion, and the new
    variables must be distinct. Where two binders are one variable, the inner
    is the one the body means and the outer is vacuous, as before.
    @raise Invalid_argument if the lists differ in length. *)
val rename_outer_universals : term list -> thm -> thm

(** Generalise every free variable of the conclusion that is free in no
    hypothesis. *)
val generalise_all : thm -> thm

(** Specialise a universal theorem at a term, first matching the type of its
    bound variable against the term's type. *)
val specialise_matching : term -> thm -> thm

(** Specialise a universal prefix at several terms, matching all witness types
    simultaneously before one theorem instantiation. Later witnesses cannot
    change the actual types of earlier ones; inconsistent shared type matches
    are rejected. *)
val specialise_matching_list : term list -> thm -> thm

(** [p = q] from derivations in both directions. *)
val prove_iff : term -> term -> (thm -> thm) -> (thm -> thm) -> thm
