(** Original implementation choices, before any source normalisation. *)
type t
type receipt = private {
  constant : Graded.Kernel.term;
  equations : Graded.Kernel.thm list;
  implementation : (string * Equation_bundle.origin) option;
  origin : Equation_bundle.origin;
  context : Graded.Theory.t option;
  (** The retained theory declaring the constant, or [None] for a constant of
      the foundation which every retained context shares. *)
  dictionary_classes : Graded.Ident.t list;
  presentation : Graded.Ident.t option;
  (** The checked fact of the declaring theory that presents the constant
      at a stronger class's registered instance, when no executable
      equation is selected for the constant itself. *)
  instance : Graded.Kernel.term option;
  (** The constant applied to the closed dictionaries at which instance code
      equations present it, when they are the selection; [context] is then
      the selection's theory, whose code registry holds them. *)
}
type declaring =
  | Theory of Graded.Theory.t
  | Foundation
  | Unretained
val declares : Graded.Theory.t -> Graded.Kernel.term -> bool
(** Whether the theory's signature declares the constant's own identity. The
    theory need not declare the types of the instance at which the constant
    is used, which may come from a theory importing it. *)

val create : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> contexts:Graded.Theory.t list ->
  Graded.Theory.t -> t
val declaring : t -> Graded.Kernel.term -> declaring
(** Where the constant's own identity is declared: the retained context with
    the longest theory name prefixing the constant's name among those whose
    signature declares it; otherwise [Foundation] when every retained context
    declares it, being a constant of the foundation they all extend, such as
    the eliminator [nat.case] of the primitive numbers; otherwise
    [Unretained]. Each lookup charges the selection's request control. *)

val resolve : t -> Graded.Kernel.term -> (receipt, Problem.t list) result
(** Explicit choices win, including reflexive/cyclic equations. A failed
    selection never falls back. Default equations come only from the actual
    executable registry. Neither source hints nor witnesses grant execution
    authority. Exact declaring context, nominal identity and world are checked. *)

val presentation : t -> Graded.Kernel.term -> (Graded.Theory.fact * Graded.Kernel.thm) list
(** The closed, world-admissible theorems of the constant's declaring theory,
    in declaration order, offered as presentations at a stronger class's
    instance when the constant has no selected executable equations. Each is
    only a candidate: its consumer must instantiate and reconstruct it. A
    datatype's distinctness rules derived where first cited present no
    constant and are not offered. *)

val presented : t -> Graded.Kernel.term -> Graded.Theory.fact -> Graded.Kernel.thm ->
  (receipt, Problem.t list) result
(** The selection of one {!presentation} candidate as the constant's source.
    Refused when the constant has selected executable equations, which
    always take precedence. *)

val instance_code : t -> Graded.Kernel.term -> Graded.Kernel.thm option
(** The instance code equations registered, in the selection's theory, for
    the constant at exactly the dictionaries the given call applies it to. *)

val instance_coded : t -> Graded.Kernel.term -> (receipt, Problem.t list) result
(** The selection of {!instance_code} as the source of the call: closed,
    admitted and within the selected world. Instance code equations take
    precedence over every other presentation at their instance. *)

val validate : t -> receipt -> (unit, Problem.t list) result
(** Re-resolve against the current original selection and compare actual
    equations, choice provenance and declared dictionary constraints. *)
