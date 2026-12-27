(** This registry lives only in the worker; it cannot publish host facts. *)
module Protocol = Graded.Extension_protocol

module Names = Map.Make (String)

type argument = Term of Kernel.term | Facts of Kernel.thm list

type goal = {
  arguments : argument list;
  context : Kernel.term list;
  assumptions : (string * Kernel.thm) list;
  conclusion : Kernel.term;
  bound : Graded.World.t;
}

type method_ = Connection.t -> goal -> Kernel.thm

type t = { mutable methods : method_ Names.t; mutable serving : bool; mutable advanced : int option }

let create () = {methods = Names.empty; serving = false; advanced = None}

let register registry name implementation =
  if registry.serving then invalid_arg "extension registration is already frozen";
  let key = Graded.Ident.to_string name in
  if Names.mem key registry.methods then invalid_arg ("duplicate extension method " ^ key);
  registry.methods <- Names.add key implementation registry.methods

(* Every reference the goal carries is imported in one round trip. *)
let import_goal connection (goal : Protocol.goal) =
  let arguments = List.concat_map (function Protocol.Term reference -> [reference] | Facts references -> references) goal.arguments in
  let values = ref (Kernel.import connection (arguments @ goal.context @ List.map snd goal.assumptions @ [goal.conclusion])) in
  let next convert = match !values with
    | value :: rest -> values := rest; convert value
    | [] -> raise (Connection.Error "kind reply has the wrong number of results") in
  let arguments = List.map (function
      | Protocol.Term _ -> Term (next Kernel.as_term)
      | Protocol.Facts references -> Facts (List.map (fun _ -> next Kernel.as_theorem) references)) goal.arguments in
  let context = List.map (fun _ -> next Kernel.as_term) goal.context in
  let assumptions = List.map (fun (label, _) -> label, next Kernel.as_theorem) goal.assumptions in
  let conclusion = next Kernel.as_term in
  {arguments; context; assumptions; conclusion; bound = goal.bound}

exception Stopped

(* A method is the author's own OCaml, which may fail with [Failure message]
   as readily as with a refusal; its message is the invocation's failure. *)
let describe = function
  | Failure message | Graded.Refusal.Refused {reason = message; _} | Connection.Error message -> message
  | error -> Printexc.to_string error

let listen connection registry stage =
  if registry.serving then invalid_arg "extension registry already serving";
  registry.serving <- true;
  Fun.protect ~finally:(fun () -> registry.serving <- false) (fun () ->
      let send message = Connection.send connection (Protocol.message.encode message) in
      let names = Names.bindings registry.methods |> List.map (fun (name, _) -> Graded.Ident.of_string name) in
      send (match stage with None -> Protocol.Ready names | Some stage -> Protocol.Checkpoint (stage, names));
      let running = ref true in
      while !running do
        match Protocol.message.decode (Connection.receive connection) with
        | Stop -> raise Stopped
        | Advance actual when stage = Some actual -> registry.advanced <- stage; running := false
        | Invoke {id; method_name; goal} ->
            let result =
              try
                let key = Graded.Ident.to_string method_name in
                let method_ = match Names.find_opt key registry.methods with
                  | Some method_ -> method_
                  | None -> Graded.Refusal.refuse ("unknown extension method " ^ key) in
                let theorem = method_ connection (import_goal connection goal) in
                Protocol.Returned (id, Kernel.theorem_reference theorem)
              with
              | error -> Protocol.Failed (id, describe error) in
            send result
        | _ -> raise (Connection.Error "unexpected extension lifecycle message")
      done)

let serve connection registry = try listen connection registry None with Stopped -> ()

let checkpoint ~stage connection registry =
  if stage < 0 then invalid_arg "negative extension stage";
  listen connection registry (Some stage)

let initialiser_failed connection registry error =
  match registry.advanced with
  | Some stage -> Connection.send connection (Protocol.message.encode (Initialiser_failed (stage, describe error)))
  | None -> raise error

let quotation connection index =
  Connection.send connection (Protocol.message.encode (Quote index));
  match Protocol.message.decode (Connection.receive connection) with
  | Quoted (actual, values) when actual = index -> values
  | Quote_failed (actual, message) when actual = index -> raise (Connection.Error message)
  | _ -> raise (Connection.Error "antiquotation response does not match its request")

let quote_one import connection index =
  match quotation connection index with
  | [reference] -> import connection reference
  | _ -> raise (Connection.Error "expected one antiquoted object")

let quote_type = quote_one Kernel.import_type

let quote_term = quote_one Kernel.import_term

let quote_theorem = quote_one Kernel.import_theorem

let quote_theorems connection index = List.map Kernel.as_theorem (Kernel.import connection (quotation connection index))
