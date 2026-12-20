[@@@warning "+4"]

(** The brackets still open are kept innermost first, each with its index. *)

type ending = Stopped of int | Unclosed of { opener : int; closing : string; stop : int } | Unexpected of int

let scan ?(squares = false) ?(constructs = true) ?(unmatched_stops = false) ?(visit = ignore)
    ?(cancelled = fun () -> false) ~spelling ~stop start =
  let steps = ref 0 in
  let poll () =
    incr steps;
    if !steps mod 256 = 0 then (
      if cancelled () then raise Control_exception.Cancelled;
      Work_budget.step ()) in
  if cancelled () then raise Control_exception.Cancelled;
  (* This wrapper also polls inside [Keywords.construct_end], which can
     inspect a whole construct before returning to the outer scanner. *)
  let spelling index = poll (); spelling index in
  (* A non-square closer may pass unmatched square openers, just as
     [Keywords.close] does. Return the remaining original stack directly. *)
  let rec close word = function
    | (expected, _) :: rest when expected = word -> Some rest
    | ("]", _) :: rest when word <> "]" -> poll (); Work_budget.step (); close word rest
    | _ -> None in
  let rec go i open_ arms =
    Work_budget.step ();
    match spelling i with
    | None -> (match open_ with [] -> Stopped i | (closing, opener) :: _ -> Unclosed {opener; closing; stop = i})
    | Some word ->
        match if constructs then Keywords.construct_end (fun k -> spelling (i + k)) 0 else None with
        | Some after -> go (i + after) open_ (arms || (open_ = [] && word = "case"))
        | None ->
            if open_ = [] && stop ~arms i then Stopped i
            else (
              if open_ = [] then visit i;
              let enclosing = match open_ with [] -> [] | (closing, _) :: _ -> [closing] in
              match Keywords.bracket ~squares enclosing word with
              | Opens closing -> go (i + 1) ((closing, i) :: open_) arms
              | Closes ->
                  (match close word open_ with
                   | Some rest -> go (i + 1) rest arms
                   | None when open_ = [] && unmatched_stops -> Stopped i
                   | None -> Unexpected i)
              | Plain -> go (i + 1) open_ arms) in
  go start [] false

