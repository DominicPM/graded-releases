[@@@warning "+4"]

type 'a item = {modules : string list; name : string; dependencies : int list; value : 'a}
type 'a node = Declaration of 'a | Module of string * 'a node list | Part of string * string * 'a node list
type cycle = {problem : Problem.t; closing : int list}
module Integers = Set.Make (Int)
(* Ready members, ordered by when they became ready: a stamp, then the member. *)
module Stamped = Set.Make (struct type t = int * int let compare = compare end)
exception Refused of cycle

let order ?control ?(split = false) items =
  let control = Graded.Search_control.resolve control in
  let items = Array.of_list items in
  let key depth index = match List.nth_opt items.(index).modules depth with
    | None -> `Item index | Some name -> `Module name in
  let rec scope prefix members =
    let depth = List.length prefix in
    (* A member's group: the expanded modules it lies within, then its own
       declaration or the unexpanded module that holds it. *)
    let keyof expanded =
      let expanded_paths = Hashtbl.create 16 in
      List.iter (fun path -> Hashtbl.replace expanded_paths path ()) expanded;
      fun index ->
        let rec descend depth path = match key depth index with
          | `Module name when Hashtbl.mem expanded_paths (path @ [name]) -> descend (depth + 1) (path @ [name])
          | whole -> path, whole in
        descend depth [] in
    (* A module whose parts the surrounding scope needs at different times
       is placed in parts: its children join the scope, and so on down while
       a cycle remains through a module that is not yet expanded. *)
    let rec attempt expanded first =
      match arrange prefix members (keyof expanded) with
      | Ok ordered -> ordered
      | Error (blocked, refusal) ->
          let refusal = Option.value first ~default:refusal in
          let fresh = List.filter (fun path -> not (List.mem path expanded)) blocked in
          if not split || fresh = [] then raise (Refused (refusal ()))
          else attempt (expanded @ fresh) (Some refusal) in
    attempt [] None
  and arrange prefix members keyof =
    let groups = Hashtbl.create 16 and next = ref 0 in
    let keys = ref [] in
    let membership = Hashtbl.create (List.length members) in
    List.iter (fun index ->
        Graded.Search_control.step control;
        let key = keyof index in
        let number, previous = match Hashtbl.find_opt groups key with
          | Some group -> group
          | None -> let number = !next in incr next; keys := key :: !keys; number, [] in
        Hashtbl.replace groups key (number, index :: previous);
        Hashtbl.add membership index number) members;
    let keys = Array.of_list (List.rev !keys) in
    let count = Array.length keys in
    let dependencies = Array.make count Integers.empty in
    List.iter (fun index ->
        let owner = Hashtbl.find membership index in
        List.iter (fun dependency ->
            Graded.Search_control.step control;
            if dependency < 0 || dependency >= Array.length items then invalid_arg "OCaml scope dependency";
            match Hashtbl.find_opt membership dependency with
            | Some target when target <> owner ->
                dependencies.(owner) <- Integers.add target dependencies.(owner)
            | _ -> ()) items.(index).dependencies) members;
    let reverse = Array.make count [] in
    let pending = Array.map Integers.cardinal dependencies in
    Array.iteri (fun owner targets -> Integers.iter (fun target ->
        Graded.Search_control.step control;
        reverse.(target) <- owner :: reverse.(target)) targets) dependencies;
    let ordered = ref [] and placed = Array.make count false in
    (* A module named like the first component of an outer path that a
       sibling's contents refer to, as a module [Order] beside one that
       refers to a top-level [Order], would shadow that path in the sibling
       placed after it. Such a module waits for those siblings while anything
       else is ready. *)
    let rec common xs ys = match xs, ys with
      | x :: xs, y :: ys when String.equal x y -> 1 + common xs ys
      | _ -> 0 in
    let rec starts prefix path = match prefix, path with
      | [], _ -> true
      | x :: prefix, y :: path -> String.equal x y && starts prefix path
      | _ :: _, [] -> false in
    let lookups = Hashtbl.create 64 in
    List.iter (fun index ->
        let modules = items.(index).modules and owner = Hashtbl.find membership index in
        List.iter (fun dependency ->
            Graded.Search_control.step control;
            let target = items.(dependency).modules in
            let shared = common modules target in
            Option.iter (fun first -> Hashtbl.add lookups first (owner, modules, shared))
              (List.nth_opt target shared)) items.(index).dependencies) members;
    let shadowed = Array.init count (fun index -> match keys.(index) with
        | path, `Module name ->
            let scope = prefix @ path in
            let depth = List.length scope in
            List.sort_uniq compare (List.filter_map (fun (owner, modules, shared) ->
                if owner <> index && shared < depth && starts scope modules then Some owner else None)
                (Hashtbl.find_all lookups name))
        | _, `Item _ -> []) in
    let awaited index = List.exists (fun owner -> not placed.(owner)) shadowed.(index) in
    (* The members ready to be placed, in the order they became ready, and
       those of each module separately, so that the next to place is found
       and removed in logarithmic time. *)
    let parent index = fst keys.(index) in
    let ready = ref Stamped.empty and ready_in = Hashtbl.create 16 and stamps = Array.make count 0 and clock = ref 0 in
    let make_ready index =
      incr clock; stamps.(index) <- !clock;
      ready := Stamped.add (!clock, index) !ready;
      let siblings = Option.value ~default:Stamped.empty (Hashtbl.find_opt ready_in (parent index)) in
      Hashtbl.replace ready_in (parent index) (Stamped.add (!clock, index) siblings) in
    let make_placed index =
      ready := Stamped.remove (stamps.(index), index) !ready;
      Hashtbl.replace ready_in (parent index) (Stamped.remove (stamps.(index), index) (Hashtbl.find ready_in (parent index))) in
    Array.iteri (fun index remaining -> if remaining = 0 then make_ready index) pending;
    let first ready allowed = Option.map snd (Seq.find (fun (_, index) -> allowed index) (Stamped.to_seq ready)) in
    (* In order of readiness, except that a module's children stay together
       while any is ready, so that it is placed in as few parts as may be. *)
    let take () =
      let unshadowing = first !ready (fun index -> not (awaited index)) in
      (* Every ready member awaits a sibling only when none is free to place. *)
      let allowed = if Option.is_some unshadowing then (fun index -> not (awaited index)) else (fun _ -> true) in
      let preferred = match !ordered with
        | last :: _ when parent last <> [] ->
            Option.bind (Hashtbl.find_opt ready_in (parent last)) (fun siblings -> first siblings allowed)
        | _ -> None in
      let index = match preferred, unshadowing with
        | Some index, _ | None, Some index -> index
        | None, None -> snd (Stamped.min_elt !ready) in
      make_placed index; index in
    while not (Stamped.is_empty !ready) do
      Graded.Search_control.step control;
      let index = take () in
      ordered := index :: !ordered;
      placed.(index) <- true;
      List.iter (fun dependent ->
          pending.(dependent) <- pending.(dependent) - 1;
          if pending.(dependent) = 0 then make_ready dependent) (List.rev reverse.(index))
    done;
    if List.length !ordered <> count then
      let cyclic = List.filter_map (fun index -> match keys.(index) with
          | path, `Module name when pending.(index) > 0 -> Some (path @ [name]) | _ -> None) (List.init count Fun.id) in
      Error (cyclic, fun () ->
      let describe = function
        | [], `Item index -> items.(index).name
        | path, `Module name -> "module " ^ String.concat "." (path @ [name])
        | path, `Item index -> "module " ^ String.concat "." path ^ " (" ^ items.(index).name ^ ")" in
      let blocked index = pending.(index) > 0 in
      (* Whether [source] reaches [target] through blocked groups. *)
      let reaches source target =
        let seen = Array.make count false in
        let rec visit index =
          Graded.Search_control.step control;
          index = target || (not seen.(index) && (seen.(index) <- true;
            Integers.exists (fun next -> blocked next && visit next) dependencies.(index))) in
        Integers.exists (fun next -> blocked next && visit next) dependencies.(source) in
      let witnesses owner target = List.filter (fun index ->
          Graded.Search_control.step control;
          Hashtbl.find membership index = owner &&
          List.exists (fun dependency -> Hashtbl.find_opt membership dependency = Some target)
            items.(index).dependencies) members in
      (* Every edge on a cycle, with the items that induce it; the edge with
         the fewest such items is the cheapest to break. *)
      let edges = List.concat (List.init count (fun owner -> if not (blocked owner) then [] else
          Integers.elements dependencies.(owner) |> List.filter_map (fun target ->
              if blocked target && reaches target owner then Some (owner, target, witnesses owner target) else None))) in
      let owner, target, closing = List.fold_left (fun ((_, _, least) as best) ((_, _, found) as edge) ->
          if List.length found < List.length least then edge else best) (Graded.Internal_error.head edges) (Graded.Internal_error.tail edges) in
      let blocked = List.filter_map (fun index -> if blocked index then Some (describe keys.(index)) else None)
          (List.init count Fun.id) in
      let location = if prefix = [] then "the compilation unit" else "module " ^ String.concat "." prefix in
      {closing; problem = Problem.make Problem.FunctionalLayoutCycle
        ("OCaml placement introduces a dependency cycle in " ^ location ^ ": " ^ String.concat ", " blocked ^
         "; " ^ String.concat ", " (List.map (fun index -> items.(index).name) closing) ^ " in " ^
         describe keys.(owner) ^ " needs " ^ describe keys.(target) ^ ", which needs it in turn" ^
         "; co-locate the dependencies or choose an acyclic module layout")})
    else
    let members_of key = List.rev (snd (Hashtbl.find groups key)) in
    (* Consecutive members of one expanded module form one part of it. *)
    let rec runs = function
      | [] -> []
      | index :: rest -> match keys.(index) with
        | [], `Item item -> `Declaration item :: runs rest
        | [], `Module name -> `Run (name, members_of keys.(index)) :: runs rest
        | name :: _, _ ->
            let rec take found = function
              | next :: rest when (match keys.(next) with other :: _, _ -> other = name | [], _ -> false) ->
                  take (members_of keys.(next) :: found) rest
              | rest -> List.concat (List.rev found), rest in
            let found, rest = take [] (index :: rest) in
            `Run (name, found) :: runs rest in
    let runs = runs (List.rev !ordered) in
    let siblings = List.filter_map (function `Run (name, _) -> Some name | `Declaration _ -> None) runs in
    let taken = ref siblings in
    let rec part name index =
      let candidate = name ^ "_part_" ^ string_of_int index in
      if List.mem candidate !taken then part name (index + 1) else (taken := candidate :: !taken; candidate) in
    let rec place = function
      | [] -> []
      | `Declaration item :: rest -> Declaration items.(item).value :: place rest
      | `Run (name, members) :: rest ->
          let children = scope (prefix @ [name]) members in
          (* Only the last part of a module bears its name. *)
          if List.exists (function `Run (other, _) -> other = name | `Declaration _ -> false) rest
          then Part (name, part name 1, children) :: place rest
          else Module (name, children) :: place rest in
    Ok (place runs) in
  try Ok (scope [] (List.init (Array.length items) Fun.id))
  with Refused cycle -> Error cycle
