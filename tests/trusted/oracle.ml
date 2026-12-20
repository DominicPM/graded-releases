(* A finite Kripke oracle for propositional formulas, independent of the
   kernel's rules.  A frame lists, for each stage, its future as a bit set
   (including itself); truth values at the root are upsets. *)

open Graded
open Kernel

type frame = { future : int list }

let chain = { future = [ 0b11; 0b10 ] }

let three_chain = { future = [ 0b111; 0b110; 0b100 ] }

let fork = { future = [ 0b111; 0b010; 0b100 ] }

let three_fork = { future = [ 0b1111; 0b0010; 0b0100; 0b1000 ] }

let diamond = { future = [ 0b1111; 0b1010; 0b1100; 0b1000 ] }

let point = { future = [ 1 ] }

let top f = (1 lsl List.length f.future) - 1

(* The upsets of a frame, computed once per frame. *)
let upsets =
  let known = Hashtbl.create 8 in
  fun f -> match Hashtbl.find_opt known f.future with
    | Some sets -> sets
    | None ->
        let sets = List.filter
            (fun set -> List.for_all (fun (i, fut) -> set land (1 lsl i) = 0 || fut land lnot set = 0)
                (List.mapi (fun i fut -> (i, fut)) f.future))
            (List.init (top f + 1) Fun.id) in
        Hashtbl.replace known f.future sets;
        sets

let implication f a c =
  List.fold_left (fun acc (i, fut) -> if fut land a land lnot c = 0 then acc lor (1 lsl i) else acc) 0
    (List.mapi (fun i fut -> (i, fut)) f.future)

let rec eval f env tm =
  match tm with
  | Constant ({ name = "T"; _ }, _) -> top f
  | Constant ({ name = "F"; _ }, _) -> 0
  | Variable { var_ty = ty; _ } when type_equal ty prop_type -> (
      match List.find_map (fun (v, value) -> if term_equal v tm then Some value else None) env with Some v -> v | None -> failwith "oracle: unbound variable")
  | Application (Constant ({ name = "~"; _ }, _), x, _) -> implication f (eval f env x) 0
  | Application (Constant ({ name = "!"; _ }, _), Abstraction (v, b, _), _) ->
      List.fold_left (fun acc u -> acc land eval f ((var_term v, u) :: env) b) (top f) (upsets f)
  | Application (Constant ({ name = "?"; _ }, _), Abstraction (v, b, _), _) ->
      List.fold_left (fun acc u -> acc lor eval f ((var_term v, u) :: env) b) 0 (upsets f)
  | Application (Application (Constant ({name = op; _}, ty), l, _), r, _) -> (
      let a = eval f env l and c = eval f env r in
      match op with
      | "/\\" -> a land c
      | "\\/" -> a lor c
      | "==>" -> implication f a c
      | "=" when type_equal ty (Syntax.make_function_type (prop_type, Syntax.make_function_type (prop_type, prop_type))) ->
          implication f a c land implication f c a
      | _ -> failwith "oracle: unsupported connective")
  | _ -> failwith "oracle: only propositional syntax"

let validates f tm = eval f [] tm = top f

(* Every valuation of the context validates the sequent. *)
let sequent_valid f th =
  let ctx, asl, c, _ = destruct_theorem th in
  let rec envs vars env =
    match vars with
    | [] -> [ env ]
    | v :: rest -> List.concat_map (fun u -> envs rest ((v, u) :: env)) (upsets f)
  in
  List.for_all
    (fun env ->
      let h = List.fold_left (fun acc a -> acc land eval f env a) (top f) asl in
      h land lnot (eval f env c) = 0)
    (envs ctx [])

(* The propositional worlds, each with the axiom whose validity in a frame
   admits the theorems of that world. *)
let propositional_worlds =
  [ World.intuitionistic, None; World.kreisel_putnam, Some "kreisel_putnam";
    World.weak_excluded_middle, Some "weak_excluded_middle"; World.prelinearity, Some "prelinearity";
    World.smetanich, Some "smetanich"; World.classical, Some "excluded_middle" ]

(* The strongest propositional world whose axiom a frame validates; the
   axioms entail one another in this order, so the frame validates every
   weaker one too. *)
let frame_world f =
  List.fold_left (fun world (w, axiom) -> match axiom with
      | Some name when validates f (conclusion (Graded.Schemas.the_axiom name)) -> w
      | _ -> world) World.intuitionistic propositional_worlds
