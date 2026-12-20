(** A finite Kripke oracle for propositional formulas, independent of the
    kernel's rules.  A frame lists, for each stage, its future as a bit set
    (including itself); truth values at the root are upsets. *)

open Graded

(** A finite frame: stage [i]'s future, as a bit set over the stages. *)
type frame = { future : int list }

(** {1 Frames} *)

(** Two stages, one above the other. *)
val chain : frame

(** Three stages in a line. *)
val three_chain : frame

(** A root with two incomparable successors. *)
val fork : frame

(** A root with three incomparable successors. *)
val three_fork : frame

(** A root, two incomparable stages above it, and one above both. *)
val diamond : frame

(** One stage: the classical frame. *)
val point : frame

(** {1 Truth} *)

(** The truth value of every stage. *)
val top : frame -> int

(** The upsets of a frame, the truth values a proposition may take. *)
val upsets : frame -> int list

(** The truth value of an implication between two truth values. *)
val implication : frame -> int -> int -> int

(** [eval frame env formula] is the truth value of a propositional formula
    under [env], a value for each of its free variables. *)
val eval : frame -> (Kernel.term * int) list -> Kernel.term -> int

(** Whether a closed formula holds at every stage of a frame. *)
val validates : frame -> Kernel.term -> bool

(** Whether every valuation of a theorem's context validates its sequent. *)
val sequent_valid : frame -> Kernel.thm -> bool

(** {1 Worlds} *)

(** The propositional worlds, each with the axiom whose validity in a frame
    admits the theorems of that world. *)
val propositional_worlds : (World.t * string option) list

(** The strongest propositional world whose axiom a frame validates. *)
val frame_world : frame -> World.t
