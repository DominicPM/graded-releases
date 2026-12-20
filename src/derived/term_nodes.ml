[@@@warning "+4"]

(** Hash tables keyed by term nodes up to physical identity; see the
    interface. *)

include Hashtbl.Make (struct
  type t = Kernel.term
  let equal = ( == )
  let hash = Kernel.node_hash
end)

let visit f terms =
  let seen = create 32 in
  let rec scan = function
    | [] -> ()
    | term :: rest ->
        Work_budget.step ();
        if mem seen term then scan rest
        else begin
          add seen term ();
          f term;
          match term with
          | Kernel.Application (left, right, _) -> scan (left :: right :: rest)
          | Kernel.Abstraction (variable, body, _) -> scan (Kernel.var_term variable :: body :: rest)
          | Kernel.Constant _ | Kernel.Variable _ -> scan rest
        end in
  scan terms
