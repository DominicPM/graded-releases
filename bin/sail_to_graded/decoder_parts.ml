module G = Graded

type signature = {
  constraints : string;
  parameters : (string * string) list;
  result : string;
}

type part = {
  name : string;
  typ : string;
  body : G.term;
  references : string list;
}

type split = {
  parts : part list;
  dispatch : G.term;
}

let present_role = "sail constructor Some"
let absent_role = "sail constructor None"
let option_role = "sail type option"

let pure term = G.Apply (G.Library "pure", [term])

let optional_case present absent = function
  | G.Case (tested,
      [ (G.Constructor_pattern (some, [G.Variable bound]) as success),
        G.Apply (G.Library "pure", [G.Name result]);
        (G.Constructor_pattern (none, []) as failure), tail ])
    when some = present && none = absent && bound = result ->
      let successful = pure (G.Apply (G.Library present_role, [G.Name bound])) in
      Some ((fun next -> G.Case (tested, [success, successful; failure, next])), tail)
  | _ -> None

let cut ~minimum ~present ~absent term =
  let rec prefix remaining frames bound rest =
    let bind frame pattern body =
      let bound = G.pattern_names pattern @ bound in
      prefix remaining (frame :: frames) bound body in
    match rest with
    | G.Let (pattern, value, body) ->
        bind (fun next -> G.Let (pattern, value, next)) pattern body
    | G.Bind (pattern, value, body) ->
        bind (fun next -> G.Bind (pattern, value, next)) pattern body
    | _ ->
        (match optional_case present absent rest with
         | None -> None
         | Some (frame, tail) ->
             let frames = frame :: frames in
             let independent () =
               match bound with
               | [] -> true
               | _ ->
                   let tail_names = G.free_names tail in
                   not (List.exists (fun name -> List.mem name tail_names) bound) in
             if remaining <= 1 && independent () then Some (List.fold_left (fun term frame -> frame term)
                 (pure (G.Library absent_role)) frames, tail)
             else prefix (remaining - 1) frames bound tail)
  in
  prefix minimum [] [] term

let split ~minimum ~reserved ~name signature original =
  if minimum <= 0 then invalid_arg "Decoder_parts.split: minimum must be positive";
  if not (List.for_all Library.has [present_role; absent_role; option_role; "pure"])
  then None
  else
    let present = Library.name present_role and absent = Library.name absent_role in
    let parameters = List.map fst signature.parameters in
    let unavailable = parameters @ G.free_names original in
    let rec fresh used candidate =
      if reserved candidate || List.mem candidate unavailable || List.mem candidate used
      then fresh used (candidate ^ "_")
      else candidate in
    let typ =
      let value = signature.result in
      let value = if String.contains value ' ' then "(" ^ value ^ ")" else value in
      let result = "machine (" ^ Library.name option_role ^ " " ^ value ^ ")" in
      signature.constraints ^ String.concat " → "
        (List.map snd signature.parameters @ [result]) in
    let rec collect index used previous term =
      match cut ~minimum ~present ~absent term with
      | None -> List.rev previous, used, term
      | Some (body, tail) ->
          let label = fresh used (name ^ "_part_" ^ string_of_int index) in
          let references = G.free_names body
            |> List.filter (fun name -> not (List.mem name parameters))
            |> List.sort_uniq String.compare in
          let part = {name = label; typ; body; references} in
          collect (index + 1) (label :: used) (part :: previous) tail in
    let parts, used, tail = collect 1 [] [] original in
    match parts with
    | [] | [_] -> None
    | _ ->
        let answer = fresh used "decoder_answer" in
        let result = fresh (answer :: used) "decoder_result" in
        let arguments = List.map (fun parameter -> G.Name parameter) parameters in
        let dispatch = List.fold_right (fun part next ->
          let call = match arguments with [] -> G.Name part.name
            | _ -> G.Apply (G.Name part.name, arguments) in
          G.Bind (G.Variable answer, call,
            G.Case (G.Name answer,
              [G.Constructor_pattern (present, [G.Variable result]), pure (G.Name result);
               G.Constructor_pattern (absent, []), next])))
          parts tail in
        Some {parts; dispatch}
