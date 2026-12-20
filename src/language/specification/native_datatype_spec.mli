(** The vocabulary of a datatype's native presentation, as a [native_mapping]
    declaration writes it: the presentation it claims, the operations it
    binds by laws and the backends it names. Nothing here is checked; the
    package {!Native_datatype_package} checks a declaration against the
    actual datatype and its law facts. *)

type presentation =
  | Boolean of {falsity : Kernel.term; truth : Kernel.term; reflection : Kernel.term}
      (** Two nullary constructors presented as native [false] and [true]. The
          reflection [τ → prop] sends [truth] to [⊤] and [falsity] to [⊥]. *)
  | Option of {none : Kernel.term; some : Kernel.term}
      (** A nullary and a unary constructor, presented as the target's own
          option of the present constructor's field type. *)
  | List of {nil : Kernel.term; cons : Kernel.term}
      (** An empty and a cons constructor with an element and recursive tail,
          presented as the target's native ordered collection. *)
  | Tuple of {constructor : Kernel.term}
      (** The one constructor, with at least two fields, presented as a native
          tuple of its fields in order. *)

type target = {backend : string; origin : Source.range option}
(** A backend for which a presentation is declared. *)

type connective =
  | Conjunction
      (** [conjunction_law conjoin]: [conjoin falsity b = falsity] and
          [conjoin truth b = b]. *)
  | Disjunction
      (** [disjunction_law disjoin]: [disjoin truth b = truth] and
          [disjoin falsity b = b]. *)

type scan =
  | Exists
      (** [exists_law scan]: [scan P nil = falsity]; on [cons h t],
          [truth] when [P h = truth], and [scan P t] when [P h = falsity]. *)
  | For_all
      (** [for_all_law scan]: [scan P nil = truth]; on [cons h t],
          [falsity] when [P h = falsity], and [scan P t] when [P h = truth]. *)

type operation =
  | Connective of connective
  | Scan of scan
  | Alternative
      (** [alternative_law choose] for an option: [choose none b = b] and
          [choose (some x) b = some x], the first operand when it is present
          and otherwise the second. *)
(** An operation a presentation binds by its law: a Boolean's connective, a
    list's scan or an option's alternative. *)

val connectives : connective list
(** Every connective, in the order a declaration lists its laws. *)

val scans : scan list
(** Every scan, in the order a declaration lists its laws. *)

val keyword : operation -> string
(** The declaration keyword of an operation: [conjunction], [disjunction],
    [exists], [for_all] or [or_else]. *)

val kind : presentation -> string
(** The declaration keyword of a presentation: [boolean], [option], [list] or [tuple]. *)
