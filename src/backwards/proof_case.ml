(** Untrusted presentation metadata for pending proof branches. *)

type hypothesis = Ordinary | Induction | Both of hypothesis * hypothesis

type t = { name : string; premises : hypothesis list }

let ordinary name = {name; premises = []}
