(* What the automaton knows of the stack below each state. *)

let past_symbols (model : Model.t) =
  let rec is_prefix shorter longer =
    match shorter, longer with [], _ -> true | a :: s, b :: l -> a = b && is_prefix s l | _ :: _, [] -> false
  in
  Array.mapi
    (fun index (s : Model.state) ->
      match s.incoming with
      | None -> []
      | Some _ -> (
          (* The prefixes [α] of the kernel items, nearest first, and the longest. *)
          let prefixes =
            List.map (fun (production, dot) -> List.rev (List.filteri (fun i _ -> i < dot) model.productions.(production).rhs)) s.items
          in
          let longest = List.fold_left (fun best alpha -> if List.length alpha > List.length best then alpha else best) [] prefixes in
          if not (List.for_all (fun alpha -> is_prefix alpha longest) prefixes) then
            failwith (Printf.sprintf "the kernel items of state %d disagree on the top of the stack" index);
          match longest with _ :: past -> past | [] -> []))
    model.states

let past_states (model : Model.t) past =
  let count = Array.length model.states in
  let predecessors = Array.make count [] in
  Array.iteri
    (fun source (s : Model.state) ->
      List.iter (fun (_, target) -> predecessors.(target) <- source :: predecessors.(target)) (s.shifts @ s.gotos))
    model.states;
  let predecessors = Array.map (List.sort_uniq compare) predecessors in
  Array.mapi
    (fun index (s : Model.state) ->
      match s.incoming with
      | None -> []
      | Some _ ->
          let depth = List.length past.(index) + 1 in
          let rec sets current n =
            if n = 0 then []
            else
              let next = List.sort_uniq compare (List.concat_map (fun t -> predecessors.(t)) current) in
              next :: sets next (n - 1)
          in
          sets [ index ] depth)
    model.states
