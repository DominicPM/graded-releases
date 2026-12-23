[@@@warning "+4"]

open Graded
open Kernel
module Types = Map.Make (struct type t = simple_type let compare = type_compare end)
module Indices = Set.Make (Int)
type t = {indices : int Types.t; components : int array; closed : bool array;
          dependency_order : simple_type list list}
let build ?control vertices =
  let control = Search_control.resolve control in
  let vertices = Array.of_list vertices in
  let count = Array.length vertices in
  let indices = ref Types.empty in
  Array.iteri (fun index (ty, _) ->
      Search_control.step control;
      if Types.mem ty !indices then invalid_arg "duplicate type graph vertex";
      indices := Types.add ty index !indices) vertices;
  let reverse = Array.make count [] and unknown = Array.make count false in
  let edges = Array.mapi (fun parent (_, fields) ->
      let children = List.fold_left (fun children field ->
          Search_control.step control;
          match Types.find_opt field !indices with
          | None -> unknown.(parent) <- true; children
          | Some child -> Indices.add child children) Indices.empty fields |> Indices.elements in
      List.iter (fun child -> reverse.(child) <- parent :: reverse.(child)) children;
      children) vertices in
  (* Explicit enter/leave frames retain DFS finishing order without growing
     the OCaml stack on long datatype chains. *)
  let seen = Array.make count false and order = ref [] in
  for root = 0 to count - 1 do
    let pending = ref [false, root] in
    while not (List.is_empty !pending) do
      Search_control.step control;
      let leaving, node = Internal_error.head !pending in
      pending := Internal_error.tail !pending;
      if leaving then order := node :: !order
      else if not seen.(node) then begin
        seen.(node) <- true;
        pending := List.fold_left (fun pending child -> (false, child) :: pending)
            ((true, node) :: !pending) edges.(node)
      end
    done
  done;
  let components = Array.make count (-1) and component = ref 0 in
  List.iter (fun root -> if components.(root) < 0 then begin
      let pending = ref [root] in
      while not (List.is_empty !pending) do
        Search_control.step control;
        let node = Internal_error.head !pending in
        pending := Internal_error.tail !pending;
        if components.(node) < 0 then begin
          components.(node) <- !component;
          pending := List.rev_append reverse.(node) !pending
        end
      done;
      incr component
    end) !order;
  (* Least fixed point: unknown leaves and cycles never enter the queue.
     Reverse edges share the result across every parent of a common subtree. *)
  let remaining = Array.mapi (fun node children ->
      List.length children + if unknown.(node) then 1 else 0) edges in
  let ready = Queue.create () and closed = Array.make count false in
  Array.iteri (fun node remaining -> if remaining = 0 then Queue.add node ready) remaining;
  while not (Queue.is_empty ready) do
    Search_control.step control;
    let node = Queue.take ready in
    closed.(node) <- true;
    List.iter (fun parent ->
        Search_control.step control;
        remaining.(parent) <- remaining.(parent) - 1;
        if remaining.(parent) = 0 then Queue.add parent ready) reverse.(node)
  done;
  (* Kosaraju numbers the condensation graph from dependants to dependencies.
     Reverse that order, retaining input order inside each recursive group. *)
  let groups = Array.make !component [] in
  for node = count - 1 downto 0 do
    Search_control.step control;
    let ty, _ = vertices.(node) in
    let component = components.(node) in
    groups.(component) <- ty :: groups.(component)
  done;
  {indices = !indices; components; closed;
   dependency_order = List.rev (Array.to_list groups)}
let same_component graph ~parent ~field =
  match Types.find_opt parent graph.indices, Types.find_opt field graph.indices with
  | Some parent, Some field -> graph.components.(parent) = graph.components.(field)
  | _ -> false
let closed_acyclic graph ty =
  Option.fold ~none:false ~some:(Array.get graph.closed) (Types.find_opt ty graph.indices)
let dependency_order graph = graph.dependency_order
