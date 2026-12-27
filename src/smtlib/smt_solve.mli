(** The generated SMT engine ([Graded_solvers.Smt_engine]) on an SMT-LIB 2
    script, as the SMT benchmarks and [graded_cli smtlib] run it. The
    generated front end elaborates the script, and its queries are solved in
    turn on one engine ([Logic.SMT.SMTLIB.Solve.solve_script], through
    [Engine.solve_next]), under the caller's deadline checked in the work
    hook. The deadline and the seconds are read from a clock, by default the
    wall clock. The engine's own limits stay deterministic. *)

module Generated = Graded_solvers.Smt_engine
module Elaboration = Generated.Logic.SMT.SMTLIB.Elaboration.Basic

(** A model's values, as a certificate writes them down. *)
module Model : sig
  type value =
    | Truth of bool
    | Integer of Z.t
    | Real of Z.t * Z.t  (** A numerator and a positive denominator, in lowest terms. *)
    | Word of int * Z.t  (** A bit-vector's width and the natural its bits spell. *)
    | Element of int * int  (** An element of the declared sort with the first number, by the second. *)

  type entry = {
    symbol : string;  (** A declared constant or function, by its name. *)
    arguments : value list;  (** The values of its arguments, none for a constant. *)
    result : value;  (** Its value there. *)
  }
  (** The value that a model gives a declared symbol at the values of its
      arguments in one application. *)
end

(** How far the runner checked a model that the engine gives. *)
type model_check =
  | Passed  (** Every formula is true in it, and nothing was read on trust. *)
  | Partial of int
      (** Every formula is true in it, given the values of this many terms
          that the check read from the model as leaves, on trust. *)
  | Unchecked of int  (** This many formulas have no value in it. *)

(** The answer that a script's last query claims, with how far it was
    checked. *)
type answer =
  | Unsat of string option
      (** A refutation that the generated checker of the engine's export
          accepted, with [None] when the independent checker
          ({!Smt_independent}) accepted it as well, or why it judged
          nothing: it did not finish within {!independent_limit}, or the
          two exports are out of date with each other. *)
  | Sat of model_check  (** A model that the runner's check does not refute. *)
  | Unknown of string  (** The engine leaves the query undecided, for this reason. *)
  | Invalid_model  (** A model in which a formula is false or a function has two values. *)
  | Invalid_refutation of string
      (** A refutation that the independent checker refuses, or cannot read,
          as described. *)
  | Timeout  (** The deadline passed. *)
  | Unsupported of string  (** The front end refuses the script, with its error. *)

val answer_text : answer -> string
(** The answer as the SMT benchmarks record it: ["sat"], ["unsat"] or
    ["unknown"] for the engine's claim, however far it was checked, which
    the [fields] of {!run} give; ["invalid-model"]; ["invalid-refutation"];
    ["timeout"]; or ["unsupported"]. *)

type run = {
  answer : answer;
  expected : string option;  (** The status declared for that query, ["sat"] or ["unsat"]. *)
  logic : string option;  (** The logic the script sets. *)
  seconds : float;  (** Solving, on the run's clock; the independent check is apart. *)
  ticks : int;  (** Work-hook steps. *)
  fields : (string * Graded_wire.Json.t) list;
      (** For an elaborated script, the numbers of its queries and term nodes
          and of the last query's assertions and facts. Then the statistics of
          a refutation's certificate, with its lemmas counted by kind and each
          string lemma by its constructor ([string_unfold_lemmas] and the
          others), and the independent checker's verdict on it
          ([independent]: ["accepted"], ["refused"], ["failed"], with
          [independent_reason], when a codec failed, or ["timeout"]) and the
          processor seconds it took ([independent_seconds]), of which
          [independent_transfer_seconds] carried the problem and certificate
          across; the check of a model,
          with the values it gives the declared constants when asked for; or
          the reason for unknown. For a
          refused script, the error's constructor, its offset and the front
          end's response to it. *)
  model : Model.entry list option;
      (** For a [Sat Passed] answer, the value
          the model gives each declared symbol at each application in the
          script, each once, when every such value has a {!Model.value}
          form: the truth values, integers, reals, bit-vectors and the
          elements of declared sorts. *)
}

val run : ?clock:(unit -> float) -> ?eager_blasting:bool -> ?solve_equations:bool ->
  ?models:bool -> steps:int -> deadline:float -> string -> run
(** The run of the engine on the text of a script, with at most [steps]
    steps of its CDCL loop for each query, eager or lazy bit-blasting as
    [eager_blasting] says, the assertions solved for their definitions when
    [solve_equations] holds (a model then gives each eliminated constant the
    value of its right side), and the engine's default limits otherwise. An
    [Unsat] answer's certificate has passed the generated checker of the
    engine's export. Once solving ends, outside its deadline, the independent
    checker of {!Smt_independent} judges it again within
    {!independent_limit} seconds of the process's processor time: an
    [Unsat] answer whose [independent] verdict is ["timeout"] or ["stale"]
    was not checked again and says why, and one the checker refuses or
    cannot read is [Invalid_refutation]. A model
    is checked here, untrusted, against the query's assertions and
    assumptions. The Boolean connectives, equality, distinctness,
    conditionals, arithmetic and comparisons, division and SMT-LIB's [div]
    and [mod] by nonzero values, absolute values, integer parts,
    integrality and divisibility, the bit-vector operators and comparisons
    as SMT-LIB defines them, reads, writes and constant arrays, datatype
    constructions, tests and selections, and the string operations as
    SMT-LIB 2.6 defines them, with membership in a ground regular language
    and its replacements on words of at most 32 characters, are evaluated
    over the values the model gives to the other terms. Arrays are equal when they agree at
    every index either one updates and in their defaults, or when those
    indices cover a finite index sort. A free constant's value, and a
    function's value at its arguments, are what the model defines, and
    applications of one function to arguments of the same values must have
    one value. Any other term, a formula or not, such as a quantified
    formula, a division by zero, a selection from another constructor's
    value or a regular language's operation on a longer word, is read from
    the model as a leaf. Membership in a regular language and its
    replacements are thus decided only on words of at most 32 characters:
    on a longer word the model's value is taken on trust, and the check is
    partial.
    [model_check] is ["failed"] when a formula is false or a function has
    two values, and the answer is then [Invalid_model];
    otherwise it is ["unchecked"] when a formula has no value, ["partial"]
    when leaves were read, and ["passed"] otherwise, as the answer's
    {!model_check} says, with the counts
    [model_violations], [model_unchecked] and [model_leaves], and
    [model_unvalued], the terms left without a value by their operators,
    when there are any. With [models], the field [model] gives the value of
    each declared constant whose sort has SMT-LIB literals, the Booleans,
    the numbers, the bit-vectors and the strings, by the constant's name, as
    the literal of that value, so that a solver outside can check the model
    against the script. *)

val independent_limit : float
(** The processor seconds, 60, within which the independent checker judges a
    refutation once solving ends. *)

(** {1 The front end's data} *)

val small : Graded_rational.natural -> int
(** A natural as an [int], or [max_int] beyond it. *)

val bytes_of : string -> Generated.Data.Bytes.Basic.bytes
(** The bytes of a text, as the front end's byte string. *)

val text_of : Graded_rational.natural list -> string
(** The text of the codes that the front end prints, which are bytes. *)

val error_name : Elaboration.elaboration_error -> string * Graded_rational.natural option
(** The constructor of an elaboration error, and its offset unless it is a
    syntax error, whose offset lies in its own reason. *)

val monitored : ?clock:(unit -> float) -> deadline:float -> (unit -> 'a) -> 'a option * int * float
(** The result of the work, or [None] once [clock] passes the deadline,
    which is checked every 65536 steps of the work hook; and the steps and
    seconds the work took on [clock]. *)
