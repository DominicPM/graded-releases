[@@@warning "+4"]

(** The generated LRA export as the passive backend expected by
    {!Linear_simplex}. Generated answers remain untrusted numeric proposals. *)

module Native = Graded_solvers.Lra

type 'a literal = 'a Native.literal = Positive of 'a | Negative of 'a

type ('a, 'b) constraint_type =
  ('a, 'b) Native.Algebra.LinearInequalities.Sparse.Certificate.constraint_type = {
    form : ('a * 'b) list;
    strict : bool;
    bound : 'b;
  }

type 'a array = 'a Native.Linear_array.t
type model = Native.unit = Unit

module Arrays = struct
  let of_list = Native.Linear_array.of_list
  let to_list = Native.Linear_array.to_list
end

module Logic = Native.Logic

let propose_rational = Native.refute
