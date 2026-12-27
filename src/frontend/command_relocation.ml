type move = { was : Source.range; move : Source.range -> Source.range option }

let moved ~(was : Source.range) ~(now : Source.range) =
  let shift = now.start - was.start in
  {was; move = fun range -> Some (Source.range now.source (range.start + shift) (range.stop + shift))}

let around ~(was : Source.range) ~(now : Source.range) ~(edited : Source.range) =
  if edited.start < was.start || edited.stop > was.stop || edited.start > edited.stop then
    invalid_arg "Command_relocation.around: the edited range lies outside its command";
  let before = now.start - was.start and after = now.stop - was.stop in
  let position offset =
    if offset <= edited.start then Some (offset + before)
    else if offset >= edited.stop then Some (offset + after)
    else None in
  {was; move = fun range -> match position range.start, position range.stop with
     | Some start, Some stop -> Some (Source.range now.source start stop)
     | _ -> None}

let relocation previous moves =
  let moves = Array.of_list moves in
  fun (range : Source.range) ->
    if range.source != previous then range
    else
      (* The last move starting at or before the range. *)
      let rec find lo hi =
        if lo >= hi then lo - 1
        else let mid = lo + (hi - lo) / 2 in
          if moves.(mid).was.start <= range.start then find (mid + 1) hi else find lo mid in
      let index = find 0 (Array.length moves) in
      if index < 0 then invalid_arg "cached command provenance precedes the reused commands";
      let {was; move} = moves.(index) in
      if range.stop > was.stop then invalid_arg "cached command provenance escapes its reused command";
      match move range with
      | Some range -> range
      | None -> invalid_arg "cached command provenance lies in an edited proof"
