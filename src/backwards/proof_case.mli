(** Untrusted presentation metadata for a pending proof branch. *)
type hypothesis = Ordinary | Induction | Both of hypothesis * hypothesis
(** Structure in the rule before predicate instantiation. An induction
    hypothesis that later expands to a conjunction remains entirely an IH. *)

type t = { name : string; premises : hypothesis list }
(** Premise descriptions correspond to successive implications in the rule.
    Additional premises exposed by instantiation are ordinary assumptions. *)

val ordinary : string -> t
