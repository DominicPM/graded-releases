(* The positive numbers that key the automaton's tables. *)

type t = { terminal : int array; nonterminal : int array; order : int list; base : int; states : int }

let make (model : Model.t) (terminals : Terminals.t) =
  let terminal = Array.make (Array.length model.terminals) 0 in
  List.iteri (fun position (t : Terminals.terminal) -> terminal.(t.index) <- position + 1) terminals;
  (* The start symbols in the order of their start productions, then the
     others by name. *)
  let start_rank i =
    match List.find_opt (fun (e : Model.entry) -> model.productions.(e.start_production).lhs = i) model.entries with
    | Some e -> e.start_production
    | None -> max_int
  in
  let order =
    List.stable_sort
      (fun i j ->
        let a = model.nonterminals.(i) and b = model.nonterminals.(j) in
        match a.start, b.start with
        | true, true -> compare (start_rank i) (start_rank j)
        | true, false -> -1
        | false, true -> 1
        | false, false -> compare a.nonterminal_name b.nonterminal_name)
      (List.init (Array.length model.nonterminals) Fun.id)
  in
  let nonterminal = Array.make (Array.length model.nonterminals) 0 in
  List.iteri (fun position i -> nonterminal.(i) <- position + 1) order;
  let states = Array.length model.states in
  let rec base b = if b >= states then b else base (2 * b) in
  { terminal; nonterminal; order; base = base 8; states }

let terminal codes index =
  if codes.terminal.(index) = 0 then invalid_arg (Printf.sprintf "Codes.terminal: the terminal %d has no code" index);
  codes.terminal.(index)

let nonterminal codes index = codes.nonterminal.(index)

let nonterminal_order codes = codes.order

let production index = index + 1

let state codes index = codes.base + index

let blocks codes =
  let size = codes.base / 8 in
  List.filter_map
    (fun j ->
      let first = j * size in
      if first < codes.states then Some (j, first, min codes.states (first + size) - 1) else None)
    (List.init 8 Fun.id)
