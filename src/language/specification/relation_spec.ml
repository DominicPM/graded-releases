[@@@warning "+4"]

(** A typed presentation of positive inductive or coinductive relations,
    defined together. *)
type kind = Inductive | Coinductive

(** A relation of the group: its name and its type, a predicate. *)
type relation = { name : Ident.t; signature : Kernel.simple_type }

(** A rule as stated, with an optional name under the relation it concludes. *)
type rule = { label : string option; statement : Kernel.term }

type t = {
  kind : kind;
  relations : relation list;
  context : Ident.t list;
  parameters : (string * Kernel.simple_type) list;
  rules : rule list;
}
(** [relations] are defined together, as one group, and a relation alone is
    the group of one. Each takes the [parameters] as its first arguments.
    Rules are propositions, with rule-local variables universally
    quantified. Their only free variables are the relations (each at its
    [signature]) and the explicit parameters, whose order determines the
    constants' arguments. A rule concludes one relation of the group and
    may use any of them in its premises.

    [context] names the classes whose dictionaries lead [parameters], one
    leading parameter for each class, in order. They are ordinary
    parameters to the constants and to the kernel; what the classes add is
    that a later use supplies them from the type rather than writing them,
    exactly as for a constrained definition. *)
