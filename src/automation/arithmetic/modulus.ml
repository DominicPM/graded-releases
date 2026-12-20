[@@@warning "+4"]

(** The characteristic of a carrier: see the interface. *)

open Kernel
open Syntax

type source = Registered | Assumed

let statements (env : Algebra_laws.environment) (goal : Tactics.goal) ~scope ty ~assumptions =
  let registered = List.filter_map (fun th ->
      if Algebra_laws.vanishing_shape (conclusion th) && World.leq (grade th) goal.bound then
        Option.map (fun th -> (th, Registered))
          (Algebra_laws.at_instance ~resolve:env.resolve ~is_class:env.is_class ~dictionaries:env.dictionaries
             ~scope ty th)
      else None) env.laws in
  let assumed =
    if not assumptions then []
    else List.filter_map (fun (_, th) ->
        if Algebra_laws.vanishing_shape (conclusion th) then Some (th, Assumed) else None) goal.asl in
  registered @ assumed

let count ~scale ~one ~zero th =
  match as_equation (conclusion th) with
  | Some (l, r) when alpha_equal r zero ->
      (match Algebra_terms.app2o (Some scale) l with
       | Some (m, o) when alpha_equal o one -> Some m
       | _ -> None)
  | Some _ -> None
  | None -> None

let smallest size candidates =
  List.fold_left (fun best found ->
      match best with
      | Some kept when Big_natural.compare (size kept) (size found) <= 0 -> best
      | _ -> Some found) None candidates
