(** Kernel scenarios whose supports and laws the formalisation must reproduce.

    A scenario drives the kernel's three definition principles (and the primitive rules that
    produce their inputs) over the initial signature, building constants and comprehension types of
    assorted supports, and records what the kernel computed: the support of each declared symbol and
    of enumerated terms and types, and the laws each principle returned. {!support_theory_text}
    renders the scenario as a Graded theory stating that the formal tables, supports and laws of
    [Logic.Graded.Declarations.Support] and [Logic.Graded.Derivation.Provided] agree. *)

open Graded

(** A declaration as the formalisation writes it. *)
type formal =
  | Define of { name : string; ty : Kernel.simple_type; body : Kernel.term }
  | Specify of { name : string; ty : Kernel.simple_type; predicate : Kernel.term; level : World.t }
  | Define_type of { name : string; rep : string; params : Kernel.simple_type list;
                     host : Kernel.simple_type; predicate : Kernel.term }

(** A declaration with what the kernel returned for it. *)
type declaration = {
  formal : formal;
  support : World.t;  (** The support the kernel gives the declared symbol (and the representation constant). *)
  laws : Kernel.thm list;  (** The theorems the principle returned. *)
}

(** A scenario. *)
type t = {
  signature : Kernel.signature;  (** The signature after every declaration. *)
  declarations : declaration list;  (** In the order of declaration. *)
  terms : (string * Kernel.term) list;  (** Terms, with a label, over {!signature}. *)
  types : (string * Kernel.simple_type) list;  (** Types, with a label, over {!signature}. *)
}

(** The scenario: a specification at each of the twenty-two worlds, specifications whose
    theorem and predicate have incomparable worlds, comprehension types of several worlds and
    parameters, and definitions that use them in bodies, binders and instances. *)
val scenario : unit -> t

(** [support_theory_text ~name scenario] is a Graded theory that states: the kernel's [World.leq]
    and [World.join] on all pairs of worlds; for each declaration, that [declaration_support] of
    the formal declaration in the theory before it is the kernel's support and that the kernel's laws
    are the formal laws; and for each listed term and type, that [term_support] and [type_support]
    in the final theory are the kernel's. Each lemma is named for its subject. With [~rows:false] the order and join of worlds are left out; with
    [~prefix:n] only the first [n] declarations are stated and no term or type. *)
val support_theory_text : ?rows:bool -> ?prefix:int -> name:string -> t -> string

(** The label of a declaration, as in the lemma names, for diagnostics. *)
val label : declaration -> string
