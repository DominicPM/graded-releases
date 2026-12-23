(** Nonuniform datatypes, derived by conservative extension.

    A datatype is nonuniform when a recursive occurrence applies it to other
    arguments than its declared parameters, as [seq (α × α)] does in
    [data seq α = Nil | Cons α (seq (α × α))]. Its values are built at
    infinitely many instances of the parameter at once, so no least set of
    values at one type describes them. Following Minamide, Traytel and
    Blanchette (LICS 2017), the type is cut out of a uniform one by an
    invariant:

    - the {e shape} type [data shape α = Leaf α | Layer_j (G_j (shape α))],
      a regular datatype nested through the certified containers [G_j] at
      which the type recurs, one layer for each, records the value of the
      parameter at any instance [G_j (G_i … α)] as a tree of layers;
    - the {e level} type [data level = Top | Under_j level] names an
      instance: [Top] is [α] and [Under_j u] is [G_j] applied to the
      instance [u];
    - the {e raw} type is the datatype's own declaration with every value of
      the parameter replaced by a shape and every recursive occurrence by
      the raw type itself, so regular;
    - [well_formed u s] holds when the shape [s] has exactly the layers of
      the level [u], and [ok r u] when every shape of the raw value [r] is
      well formed at the level its position calls for, a recursive argument
      at [G_j] being one layer further, [Under_j u].

    The datatype is the comprehension of the raw values [ok] at [Top]. A
    recursive argument of type [T (G_j α)] is stored by [unflat_j], which
    puts the layer [G_j] beneath the others of each of its shapes. The
    constructors' injectivity needs [unflat_j] injective on well-formed
    shapes, and their cases that every shape well formed one layer further
    down is an image: both through the container laws restricted to the
    values a predicate holds of, {!Container_map.injective_on} and
    {!Container_map.lift_on}, so that no element of any type is invented and
    everything holds at grade [I] for constructive fields.

    Only one parameter may vary, each recursive occurrence applying a type
    constructor built from it, which must mention it, and keeping the other
    parameters; a field that mentions the varying parameter must store it in
    a certified container. A nonuniform datatype is declared alone, and
    stores no recursive occurrence inside another type. *)

open Kernel

(** What the construction needs from the datatype package that runs it. *)
type callbacks = {
  environment : Environment.t;
  declare : Datatype_spec.t -> Datatype_registry.t;
      (** Declare a regular, internal datatype of one sort, nested arguments
          resolved, and return its entry, which is not registered for
          simplification. *)
  resolve : name:Ident.t -> hole:simple_type -> simple_type -> Datatype_registry.nesting;
      (** [resolve ~name ~hole body] certifies [body] as a container in
          [hole], declaring under [name]'s internal namespace. *)
}

(** The datatype as the package registers it. *)
type t = {
  subtype : Subtype.t;  (** The comprehension of the raw values [ok] at [Top]. *)
  constants : term list;  (** The constructors, in declared order. *)
  arguments : (string * Datatype_registry.arg list) list;
      (** Each constructor's canonical name and arguments as the registry
          records them: a recursive argument at the declared parameters is
          [Rec] in the specification but, like a nonuniform one, a field of
          its own type here, since structural recursion over the datatype
          does not reach it. *)
  injectivity : thm list;
      (** [⊢ ∀xs ys. (c xs = c ys) = (x₁ = y₁ ∧ …)], for each constructor
          with arguments. *)
  distinct : thm list;
      (** [⊢ ∀xs ys. (c xs = c' ys) = ⊥] for each ordered pair of distinct
          constructors. *)
  distinct_at : int -> int -> thm;
      (** The member of {!field-distinct} for the constructors of indices
          [i] and [i'], which must differ. *)
  cases : thm;  (** [⊢ ∀d. ∨_c ∃xs. d = c xs]. *)
  induction : thm;
      (** {!field-cases} as an induction principle without hypotheses,
          [⊢ ∀p. (∀xs. p (c₁ xs)) ∧ … ⇒ ∀d. p d], from which the package
          derives the case principle, the datatype's recursion theorem. *)
}

val applies : Datatype_spec.t -> bool
(** Whether some recursive occurrence of the specification is nonuniform. *)

val declare : callbacks -> Datatype_spec.t -> t
(** Declare the nonuniform datatype of a specification of one sort, as
    described above. Refused, naming the occurrence, when it varies more
    than one parameter or different ones, when an occurrence's argument does
    not mention the parameter it replaces, when a field stores the varying
    parameter outside a certified container, or when a constructor nests a
    recursive occurrence inside another type. *)
