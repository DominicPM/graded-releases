(** Kernel terms of the engine's certificate data, as values of the library
    datatypes the generated engine was extracted from.

    A reflective replay evaluates the library's own checkers, such as
    [Logic.SMT.BitVector.Theory.Blast.Check.blast_check] and
    [Logic.SMT.BitVector.Theory.Rewrite.Table.validate_equation], in the kernel
    ({!Computation}) on the data of a certificate: its term table, the numbering
    of its variables, its bit-blasting telescope and its clauses. This module
    writes that data back as closed kernel terms through the engine's generated
    term codecs ([Smt_engine.Term_codec]) over {!Term_host}: each value is the
    constructor of the library datatype that the engine's value is the
    extraction of, applied to the terms of its fields, and each number the
    numeral evaluator's value, which it reads in binary.

    Nothing here has proof authority: a term is data that a checker's
    evaluation and a soundness theorem give meaning to. A value with no term,
    such as a string operator over characters, is refused with
    {!Refusal.Refused}. *)

open Kernel

module Engine = Graded_solvers.Smt_engine

type t
(** The codecs over the constants of a signature that declares the library
    datatypes, and the numerals of an evaluator. *)

val create : signature:signature -> numerals:Evaluation.numerals -> t

val natural : t -> Graded_rational.natural -> term

val sort : t -> Engine.Logic.SMT.Terms.Sort.sort -> term

val operator : t -> Engine.Logic.SMT.Terms.Operator.operator -> term

val node : t -> Engine.Logic.SMT.Terms.Table.node -> term

val table : t -> Engine.Logic.SMT.Terms.Table.table -> term
(** A table with its nodes and its indices. *)

val numbering : t -> Graded_rational.natural option list -> term
(** The vector, in order of variable, of the node of each atom variable and
    [Nothing] for each wire: its constructor applied to the array of the
    list and the list's length, as the library's [of_list] builds it. *)

val bit_operator : t -> Engine.Logic.SMT.BitVector.Theory.Operator.operator -> term
(** The kernel term of a bit-vector operator. *)

val naturals : t -> Graded_rational.natural list -> term
(** The list of the numerals of naturals. *)

val entries : t -> Engine.Logic.SMT.BitVector.Theory.Blast.Certificate.entry list -> term
(** The list of a telescope's entries, in order. *)

val blast_certificate : t -> Engine.Logic.SMT.BitVector.Theory.Blast.Certificate.blast_certificate -> term

val blast_lemma : t -> Engine.blast_lemma -> term

val clause : t -> Graded_rational.natural Engine.literal list -> term
(** A clause over the variables, its literals in order. *)
