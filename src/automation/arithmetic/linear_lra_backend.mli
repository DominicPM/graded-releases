(** The generated LRA export as the passive backend expected by
    {!Linear_simplex}. Generated answers remain untrusted numeric proposals and
    acquire no theorem authority through this adapter. *)

type 'a literal = 'a Graded_solvers.Lra.literal = Positive of 'a | Negative of 'a

type ('a, 'b) constraint_type =
  ('a, 'b)
    Graded_solvers.Lra.Algebra.LinearInequalities.Sparse.Certificate.constraint_type = {
    form : ('a * 'b) list;
    strict : bool;
    bound : 'b;
  }

type 'a array = 'a Graded_solvers.Lra.Linear_array.t
type model = Graded_solvers.Lra.unit = Unit

module Arrays : sig
  val of_list : 'a list -> 'a array
  val to_list : 'a array -> 'a list
end

module Logic : sig
  module Propositional : sig
    module CNF : sig
      module Verdict : sig
        type ('a, 'b, 'c) verdict =
          ('a, 'b, 'c) Graded_solvers.Lra.Logic.Propositional.CNF.Verdict.verdict =
          | Consistent of 'a
          | Conflict of 'b literal list * 'c
          | Unknown
      end
    end
  end
end

val propose_rational :
  Graded_rational.natural ->
  Graded_rational.natural ->
  (Graded_rational.natural, Graded_rational.rational) constraint_type array ->
  Graded_rational.natural literal list ->
  ( model,
    Graded_rational.natural,
    (Graded_rational.rational * Graded_rational.natural literal) list )
  Logic.Propositional.CNF.Verdict.verdict
(** Invoke the monitored checked-source proposer exported in
    {!Graded_solvers.Lra}. The caller must install work and exact-arithmetic
    scopes and validate every returned conflict against its original inputs. *)
