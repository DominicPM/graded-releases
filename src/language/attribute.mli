(** Declarative registrations for already checked theorem bundles. [Algebra]
    offers a class law or lemma of the arithmetic operations to the [ring]
    and [evaluate] methods, which find the laws they compute with among the
    facts so registered. [Code] offers unconditional equations headed by one
    constant, such as computation laws of a specification, as that constant's
    executable presentation; code generation still reconstructs their
    correspondence and termination. [Recursion] offers recursive
    definitions a law of an operation that applies a function only to the
    values a container stores: its naturality in the container's map, [op G
    (map f v) = op (λx. G (f x)) v], by which a call under the operation is
    read through the map, or a membership law, [member y (g v) ⇒ member (h
    y) v], by which a value taken from the operation's result is found
    stored in its source. [Sep] offers an entailment of a registered
    separation logic to the separation entailment method as a rule for
    cancelling atoms ({!Sep_rules}). [Wp] offers a backward introduction rule
    for an assertion, indexed by its program syntax ({!Wp_rules}). [Spec] supplies a contract entailment
    whose precondition pays for its conclusion within a separating frame.
    [Set s] adds a fact to the rule set [s] a theory declares, whose name then
    denotes its members wherever a fact is cited; the prover knows no set by
    name. A parsed [Set] carries its name as written, which the theory
    resolves to the set's canonical name before registering. *)
type t = Simp | Cong | Intro | Elim | Dest | Split | Trans | Sym | Algebra | Code | Recursion | Sep | Wp | Spec
  | Set of Ident.t

val builtin : string list
(** The spellings of every attribute but [Set], which no rule set may take. *)

val of_string : string -> t
(** Parse one built-in attribute name; reject any other name. *)

val of_name : Ident.t -> t
(** A built-in attribute spelled by the name, or else the rule set it names. *)

val to_string : t -> string
