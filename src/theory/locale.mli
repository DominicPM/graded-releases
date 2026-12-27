(** Hypothetical theory contexts and checked interpretations. A locale is a
    parameterised proposition, never a signature extension or an axiom. *)
type t

val make : Kernel.signature -> parameters:Kernel.term list ->
  assumptions:(string * Kernel.term) list -> t
(** Parameters have distinct names. Every assumption is a proposition whose
    free variables are among those parameters and belongs to the signature.
    The locale keeps its parameters and assumptions made of interned nodes
    ({!Kernel.share_term}), equal to those given, so that it is represented
    alike however it was obtained, from source or from a theory image. *)

val parameters : t -> Kernel.term list
val assumptions : t -> (string * Kernel.term) list
val equivalent : t -> t -> bool
(** The same parameters, and the same assumption labels in the same order
    with alpha-equivalent propositions. *)

val equivalent_theorems : Kernel.thm -> Kernel.thm -> bool
(** The equivalence under which facts reached along different routes, or
    imported from different theories, are the same fact: alpha-equivalent
    conclusions and hypotheses, the same variable context and the same grade.
    Binder names, the proof that produced a theorem and the declarations it
    was checked against are not compared. *)

val opened : t -> Kernel.thm -> Kernel.thm
(** Specialise an exported template at the locale parameters, leaving its
    assumptions as premises: the template in the locale's context. Reject a
    template that does not quantify over the parameters. *)

val consequent : t -> Kernel.thm -> Kernel.term
(** What an {!opened} template concludes after its assumptions, which
    {!localise_opened} would leave it concluding. *)

val localise_opened : t -> Kernel.thm -> Kernel.thm
(** Discharge the leading premises of an {!opened} template with hypothetical
    assumptions. Reject a mismatched prefix. *)

val localise : t -> Kernel.thm -> Kernel.thm
(** Specialise an exported template at the locale parameters and discharge its
    leading premises with hypothetical assumptions: {!opened} then
    {!localise_opened}. Reject a mismatched prefix. *)

val export : t -> Kernel.thm -> Kernel.thm
(** Discharge the locale assumptions and generalise all its parameters. The
    caller must also validate the resulting theorem before publishing it. *)

type instance

val instantiate : ?name:string -> t -> Kernel.term list -> instance
(** Match all parameter types simultaneously. Target type variables remain
    rigid across arguments. A wrong number of arguments, an argument whose
    type is no instance of its parameter's and an argument inconsistent with
    the earlier ones are each rejected with a message naming the argument
    and, when given, the locale's [name]. *)

val obligation : instance -> Kernel.term
(** The conjunction of instantiated assumptions, or truth for an empty list. *)

val arguments : instance -> Kernel.term list

val support : instance -> World.t
(** The join of the supports of the instance's arguments, types included:
    the least grade allowance at which {!certify} admits them, whatever the
    grade of the proof of the obligation, which need not mention them. *)

val instance_assumptions : instance -> (string * Kernel.term) list
(** Named assumptions after simultaneous instantiation, in declaration order.
    These are obligations, never proofs. *)

type interpretation

val certify : Kernel.signature -> Tactics.goal -> instance -> Kernel.thm -> interpretation
(** Check an actual proof against precisely the instance obligation, including
    signature, hypotheses, variable context and grade. Arguments must also be
    available in the goal context, and their {!support} within the goal's
    bound, even if absent from the assumptions. *)

(** What an interpretation is certified from: the locale, its arguments, the
    certified premises, one for each assumption, and the variables and
    assumptions of the goal they were proved in. *)
type parts = {
  locale : t;
  arguments : Kernel.term list;
  premises : Kernel.thm list;
  variables : Kernel.term list;
  assumed : Kernel.term list;
}

val parts : interpretation -> parts

val of_parts : parts -> interpretation
(** The interpretation {!certify} made from these parts, as a theory image
    records it: the premises are its own, already certified. *)

val equivalent_interpretations : interpretation -> interpretation -> bool
(** Interpretations of equivalent locales at alpha-equivalent arguments whose
    certified premises are {!equivalent_theorems}: they transport every
    template to equivalent facts. *)

val restore_binders : Kernel.term -> Kernel.thm -> Kernel.thm
(** [restore_binders source th] renames the bound variables of [th]'s
    conclusion to those of [source] wherever the two have the same shape and
    the original name can capture nothing. Transport renames a binder that an
    argument would capture; a later transport, where no capture is possible,
    uses this to give back the name the template was written with. *)

val transport : interpretation -> Kernel.thm -> Kernel.thm
(** Instantiate a locale template and discharge its assumptions using the
    certified interpretation. Context and grade dependencies are retained.
    Only the locale's own type variables are instantiated: one of the
    template's own whose name the instantiation's types, arguments or target
    context use is renamed apart first, so the fact stays polymorphic in it. *)

val transport_term : interpretation -> Kernel.term -> Kernel.term
(** Instantiate a captured term using the same parameter and type substitution
    as the certified interpretation. This produces syntax, never a theorem.
    Reject terms with free variables outside the source locale's parameters. *)

val bridged : generalised:Kernel.term list -> target:t option -> interpretation -> bool
(** Whether templates can be transported across the interpretation by
    {!transport_exported}, {!transport_opened} and {!transport_localised}:
    where its proof leaves no hypotheses besides the target's assumptions,
    and no variable of the arguments is left for a target to generalise.
    [generalised] are the free variables of the arguments the target does
    not fix, and [target] is the interpretation's target locale, if any. *)

type transport_stage = Exported | Opened | Localised
type prepared_transport

val prepare_transport : ?pristine:Kernel.term -> generalised:Kernel.term list -> target:t option ->
  interpretation -> Kernel.thm -> prepared_transport
(** Instantiate a bridged source template and restore the binder names of
    its conclusion. The result is reusable for the three transport stages
    of this exact interpretation and source template. *)

val transport_prepared : transport_stage -> prepared_transport -> Kernel.thm
(** Derive the selected target sequent by the same checked transport as
    the corresponding one-stage operation below. *)

val transport_exported : ?pristine:Kernel.term -> generalised:Kernel.term list -> target:t option ->
  interpretation -> Kernel.thm -> Kernel.thm
(** [transport_exported ~generalised ~target interpretation template], for
    an {!opened} template of the source locale and a {!bridged}
    interpretation, is what {!transport} gives for its export, then
    [generalise_list generalised] and [export target]: the same statement,
    hypotheses, context and grade, derived with a constant number of
    inferences besides the generalisation of the target's parameters,
    instead of one for each parameter and assumption of the locales.
    [pristine] is as for {!restore_binders}. A template that does not fit
    the interpretation is refused with {!Refusal.Refused}, and the caller falls back on {!transport}; an
    interpretation that is not bridged is a defect of the caller, raising
    [Invalid_argument]. *)

val transport_opened : ?pristine:Kernel.term -> generalised:Kernel.term list -> target:t option ->
  interpretation -> Kernel.thm -> Kernel.thm
(** The transported template in the target's context, as {!opened} gives
    for its export. *)

val transport_localised : ?pristine:Kernel.term -> generalised:Kernel.term list -> target:t option ->
  interpretation -> Kernel.thm -> Kernel.thm
(** The transported template localised in the target, as {!localise} gives
    for its export; outside a locale, as {!transport_opened}. *)
