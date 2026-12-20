[@@@warning "+4"]

open Kernel

module Engine = Graded_solvers.Smt_engine
module Table = Engine.Logic.SMT.Terms.Table
module Blast = Engine.Logic.SMT.BitVector.Theory.Blast.Certificate

type t = {
  natural : Graded_rational.natural -> term;
  sort : Engine.Logic.SMT.Terms.Sort.sort -> term;
  operator : Engine.Logic.SMT.Terms.Operator.operator -> term;
  node : Table.node -> term;
  table : Table.table -> term;
  numbering : Graded_rational.natural option list -> term;
  bit_operator : Engine.Logic.SMT.BitVector.Theory.Operator.operator -> term;
  naturals : Graded_rational.natural list -> term;
  entries : Blast.entry list -> term;
  blast_certificate : Blast.blast_certificate -> term;
  blast_lemma : Engine.blast_lemma -> term;
  clause : Graded_rational.natural Engine.literal list -> term;
}

let create ~signature ~numerals =
  let module Host = (val Term_host.make ~note:ignore ~signature ~numerals ~evaluate:Fun.id) in
  let module Codec = Engine.Term_codec (Host) in
  let variables = Codec.vector (Codec.maybe Codec.natural) in
  {natural = Codec.natural.write;
   sort = (Codec.sort ()).write;
   operator = (Codec.operator ()).write;
   node = (Codec.node ()).write;
   table = (Codec.table ()).write;
   numbering = (fun numbering ->
       variables.write {Engine.Data.Vector.Basic.storage = Engine.Persistent_array.of_list numbering;
                        size = Graded_rational.natural_of_small (List.length numbering)});
   bit_operator = (Codec.theory_operator ()).write;
   naturals = (Codec.list Codec.natural).write;
   entries = (Codec.list (Codec.entry ())).write;
   blast_certificate = (Codec.blast_certificate ()).write;
   blast_lemma = (Codec.blast_lemma ()).write;
   clause = (Codec.list (Codec.literal Codec.natural)).write}

(* Writing an array traverses it natively, which counts work in a scope;
   the work is that of reading data already built, so it is not charged. A
   codec's refusal is the prover's refusal of the value. *)
let scoped write value =
  try Solver_control.unbudgeted (fun () -> write value)
  with Term_view.Refused reason -> Refusal.refuse reason

let natural r = scoped r.natural
let sort r = scoped r.sort
let operator r = scoped r.operator
let node r = scoped r.node
let table r = scoped r.table
let numbering r = scoped r.numbering
let bit_operator r = scoped r.bit_operator
let naturals r = scoped r.naturals
let entries r = scoped r.entries
let blast_certificate r = scoped r.blast_certificate
let blast_lemma r = scoped r.blast_lemma
let clause r = scoped r.clause
