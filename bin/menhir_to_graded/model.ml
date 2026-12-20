(* The grammar and automaton of a .cmly file, read through MenhirSdk's
   high-level interface and copied into plain records, so that the theory
   writers never depend on MenhirSdk. *)

type terminal_kind = Regular | Error | End

type terminal = { terminal_name : string; terminal_kind : terminal_kind; alias : string option; payload : string option }

type nonterminal = { nonterminal_name : string; start : bool }

type symbol = Terminal of int | Nonterminal of int

type production = { lhs : int; rhs : symbol list }

type state = {
  incoming : symbol option;
  shifts : (int * int) list;
  gotos : (int * int) list;
  default_reduction : int option;
  reductions : (int * int) list;
  items : (int * int) list;
}

type entry = { entry_nonterminal : int; start_production : int; initial_state : int }

type t = {
  terminals : terminal array;
  nonterminals : nonterminal array;
  productions : production array;
  states : state array;
  entries : entry list;
}

(* An alias is written as an OCaml string literal; read it as one. *)
let unquote alias = try Scanf.sscanf alias "%S%!" Fun.id with Scanf.Scan_failure _ | End_of_file | Failure _ -> alias

module Of_grammar (G : MenhirSdk.Cmly_api.GRAMMAR) = struct
  open G

  let fail fmt = Printf.ksprintf failwith fmt

  let symbol = function T t -> Terminal (Terminal.to_int t) | N n -> Nonterminal (Nonterminal.to_int n)

  let declared_tokens = Surface.Syntax.tokens Surface.before_inlining

  let terminal t =
    let name = Terminal.name t in
    let kind = match Terminal.kind t with `REGULAR | `EOF -> Regular | `ERROR -> Error | `PSEUDO -> End in
    let alias = Option.bind (List.assoc_opt name declared_tokens) (fun token -> Option.map unquote (Surface.Token.alias token)) in
    { terminal_name = name; terminal_kind = kind; alias; payload = Terminal.typ t }

  let nonterminal n = { nonterminal_name = Nonterminal.name n; start = Nonterminal.kind n = `START }

  let production p = { lhs = Nonterminal.to_int (Production.lhs p); rhs = Array.to_list (Array.map (fun (s, _, _) -> symbol s) (Production.rhs p)) }

  let by_key list = List.sort (fun (a, _) (b, _) -> compare a b) list

  let state s =
    let index = Lr1.to_int s in
    let shifts, gotos =
      List.partition_map
        (fun (sym, target) ->
          match sym with T t -> Left (Terminal.to_int t, Lr1.to_int target) | N n -> Right (Nonterminal.to_int n, Lr1.to_int target))
        (Lr1.transitions s)
    in
    let shifts = by_key shifts and gotos = by_key gotos in
    let default_reduction = Option.map Production.to_int (Lr1.default_reduction s) in
    let reductions = by_key (List.map (fun (t, p) -> (Terminal.to_int t, Production.to_int p)) (Lr1.get_reductions s)) in
    let reductions = if default_reduction = None then reductions else [] in
    if default_reduction <> None && shifts <> [] then fail "state %d has a default reduction and a shift" index;
    let rec distinct = function
      | (a, _) :: ((b, _) :: _ as rest) -> if a = b then fail "state %d has two reductions on one terminal" index else distinct rest
      | _ -> ()
    in
    distinct reductions;
    List.iter (fun (t, _) -> if List.mem_assoc t shifts then fail "state %d has an unresolved conflict on %s" index (Terminal.name (Terminal.of_int t))) reductions;
    let items = List.map (fun (p, dot) -> (Production.to_int p, dot)) (Lr0.items (Lr1.lr0 s)) in
    { incoming = Option.map symbol (Lr0.incoming (Lr1.lr0 s)); shifts; gotos; default_reduction; reductions; items }

  let model =
    {
      terminals = Array.init Terminal.count (fun i -> terminal (Terminal.of_int i));
      nonterminals = Array.init Nonterminal.count (fun i -> nonterminal (Nonterminal.of_int i));
      productions = Array.init Production.count (fun i -> production (Production.of_int i));
      states = Array.init Lr1.count (fun i -> state (Lr1.of_int i));
      entries =
        List.map
          (fun (n, p, s) -> { entry_nonterminal = Nonterminal.to_int n; start_production = Production.to_int p; initial_state = Lr1.to_int s })
          Grammar.entry_points;
    }
end

let read path =
  match
    let module G = MenhirSdk.Cmly_read.Read (struct let filename = path end) in
    let module M = Of_grammar (G) in
    M.model
  with
  | model -> model
  | exception MenhirSdk.Cmly_read.Error message -> failwith (Printf.sprintf "%s: %s" path message)
  | exception Failure message -> failwith (Printf.sprintf "%s: %s" path message)
