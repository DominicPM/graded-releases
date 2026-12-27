(** Which mechanisms a piece of checking used: the proof methods it called
    and the automation engines it entered.

    A regression run for a prover change checks the theories whose proofs
    used the mechanism changed. A method's name alone does not say that:
    [auto], [clarsimp], [force] and [sep] run the simplifier without calling
    [simp], and [arith] falls back on the omega test. So each engine notes
    itself where it is entered, whichever method entered it, and the
    proof-method layer notes each method it calls; a recording collects both.

    Recording is per domain. With no recording open, a note is one
    domain-local read; with one open, an engine's note sets a bit and a
    method's note is one table insert. Noting never changes what a method
    or an engine does. *)

(** An automation engine, named by what it is rather than by the methods
    that run it. *)
type engine =
  | Simplifier  (** Conditional rewriting with a simpset, splits and simplification procedures. *)
  | Reasoner  (** The classical rule reasoner behind [safe], [clarify], [clarsimp], [fast], [best], [force] and [auto]. *)
  | Tableau  (** The classical tableau search behind [blast]. *)
  | Intuitionistic_search  (** The intuitionistic proof search behind [iprover]. *)
  | Superposition  (** Saturation over first-order clauses, behind [resolution]. *)
  | Backchaining  (** Backward resolution with unification, behind [backchain]. *)
  | Linear_arithmetic  (** Fourier–Motzkin elimination and the simplex over ordered rings and fields. *)
  | Omega_test  (** Integer linear arithmetic by the omega test and the generated integer search. *)
  | Ring_normaliser  (** Normalisation of commutative ring and semiring expressions to polynomials. *)
  | Field_normaliser  (** Clearing denominators in a commutative field. *)
  | Boolean_ring  (** Normalisation of bitwise expressions in a Boolean ring. *)
  | Numeral_evaluation  (** Arithmetic and comparisons on numerals, computed on binary digits. *)
  | Computation  (** Evaluation of closed terms by the equations of the functions they call. *)
  | Certified_search  (** Registered certified searches whose certificates are checked by computation. *)
  | Native_search  (** A certified search run natively by a registered provider. *)
  | Smt_engine  (** The extracted SMT engine, whose refutations the kernel replays. *)
  | Sat_engine  (** Propositional SAT search, whose refutations the kernel replays. *)
  | Bitvector_compilation  (** Compilation of fixed-width word equations to propositional problems. *)
  | Separation  (** Entailment by cancellation in a registered separation logic. *)
  | Weakest_precondition  (** Backward reasoning through registered weakest-precondition rules. *)

val engines : engine list
(** Every engine, in declaration order. *)

val engine_name : engine -> string
(** The engine's name as a recording reports it: its constructor in lower
    case, such as ["simplifier"] or ["omega_test"]. No engine's name is that
    of a built-in proof method, and a method macro or extension is named by
    its qualified name, so the two vocabularies never meet. *)

val note_engine : engine -> unit
(** Note that this domain entered the engine, in the innermost recording
    open on it. Nothing when none is open. *)

val note : string -> unit
(** Note a method by its name, in the innermost recording open on this
    domain. Nothing when none is open. *)

val note_all : string list -> unit
(** Note several names, as if each had been noted: for work taken from a
    store that recorded what it used when it ran. Engine names are taken as
    they are. Nothing when no recording is open. *)

val recording : (unit -> 'a) -> 'a * string list
(** Run the action, collecting what is noted on this domain meanwhile: the
    names of the methods and of the engines, each once, sorted. Recordings
    nest, and an enclosing recording also receives what each recording
    within it collects, whether or not its action returns. The recording is
    closed on every exit; an exception the action raises propagates, and its
    names are not returned. *)
