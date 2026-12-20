[@@@warning "+4"]

(** Alternatives separated by bars, where a bar may also be notation. *)

type reader = int -> (int -> bool) -> bool

let token matches : reader = fun i k -> matches i && k (i + 1)

let sequence first second : reader = fun i k -> first i (fun j -> second j k)

let optional reader : reader = fun i k -> reader i k || k i

let rec repeated reader : reader = fun i k ->
  reader i (fun j -> j > i && repeated reader j k) || k i

let term ~ends ~complete : reader = fun i k ->
  List.exists (fun e -> complete i e && k e) (ends i)

let memo complete =
  let table = Hashtbl.create 16 in
  fun i e -> match Hashtbl.find_opt table (i, e) with
    | Some known -> known
    | None -> let known = complete i e in Hashtbl.add table (i, e) known; known

(* Whether the rest reads is asked of each bar at most once. *)
let alternatives ~bar ~stop piece =
  let table = Hashtbl.create 8 in
  let rec rest j = match Hashtbl.find_opt table j with
    | Some known -> known
    | None ->
        let known = piece j (fun e -> e = stop || (e < stop && bar e && rest (e + 1))) in
        Hashtbl.add table j known; known in
  rest

(* Whether the rest reads after a bar is asked first: it is answered once
   per bar, and a term with no alternatives after it answers at once, where
   [complete] may parse and elaborate the whole prefix. *)
let extent ~ends ~complete ~bar ~rest start =
  List.find_opt (fun e -> (not (bar e) || rest (e + 1)) && complete start e) (ends start)

(* The next index, from [i], at which a term could stop: outside parentheses,
   braces and term constructs, a bar (unless a case expression's arms have begun)
   or one of [stops], an unmatched closing parenthesis or brace, or the end. *)
let next ?cancelled ~spelling ~stops i =
  let stop ~arms i = match spelling i with
    | Some w -> (w = "|" && not arms) || List.mem w stops
    | None -> false in
  match Fragment.scan ?cancelled ~unmatched_stops:true ~spelling ~stop i with
  | Stopped e | Unclosed {stop = e; _} | Unexpected e -> e

let ends ?cancelled ~spelling ~stops start =
  let rec collect i acc =
    let e = next ?cancelled ~spelling ~stops i in
    if spelling e = Some "|" && not (List.mem "|" stops) then collect (e + 1) (e :: acc)
    else List.rev (e :: acc) in
  collect start []

let stop ?cancelled ~spelling ~stops start =
  let rec go i =
    let e = next ?cancelled ~spelling ~stops i in
    if spelling e = Some "|" && not (List.mem "|" stops) then go (e + 1) else e in
  go start
