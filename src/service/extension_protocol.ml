(** The extension protocol is data, with no executable or theorem payload. *)
open Graded_wire
open Codec

type argument = Term of Kernel_request.reference | Facts of Kernel_request.reference list

type goal = {
  arguments : argument list;
  context : Kernel_request.reference list;
  assumptions : (string * Kernel_request.reference) list;
  conclusion : Kernel_request.reference;
  bound : World.t;
}

type message =
  | Ready of Ident.t list
  | Checkpoint of int * Ident.t list
  | Advance of int
  | Quote of int
  | Quoted of int * Kernel_request.reference list
  | Quote_failed of int * string
  | Invoke of { id : int; method_name : Ident.t; goal : goal }
  | Returned of int * Kernel_request.reference
  | Failed of int * string
  | Initialiser_failed of int * string
  | Stop

let name = map (fun parts -> try Ident.make parts with Refusal.Refused {reason = message; _} -> reject message) Ident.components (list string)

let argument = variant [
  case "term" Kernel_rpc.reference (fun term -> Term term) (function Term term -> Some term | _ -> None);
  case "facts" (list Kernel_rpc.reference) (fun facts -> Facts facts) (function Facts facts -> Some facts | _ -> None);
]

let goal = map
    (fun (arguments, (context, assumptions), (conclusion, bound)) -> {arguments; context; assumptions; conclusion; bound})
    (fun goal -> goal.arguments, (goal.context, goal.assumptions), (goal.conclusion, goal.bound))
    (triple (list argument) (pair (list Kernel_rpc.reference) (list (pair string Kernel_rpc.reference)))
       (pair Kernel_rpc.reference Kernel_rpc.world))

let unit = {
  encode = (fun () -> Json.Null);
  decode = (function Json.Null -> () | _ -> reject "expected null");
}

let message = variant [
  case "ready" (list name) (fun names -> Ready names)
    (function Ready names -> Some names | _ -> None);
  case "checkpoint" (pair integer (list name)) (fun (stage, names) -> Checkpoint (stage, names))
    (function Checkpoint (stage, names) -> Some (stage, names) | _ -> None);
  case "advance" integer (fun stage -> Advance stage) (function Advance stage -> Some stage | _ -> None);
  case "quote" integer (fun index -> Quote index) (function Quote index -> Some index | _ -> None);
  case "quoted" (pair integer (list Kernel_rpc.reference)) (fun (index, values) -> Quoted (index, values))
    (function Quoted (index, values) -> Some (index, values) | _ -> None);
  case "quote_failed" (pair integer string) (fun (index, reason) -> Quote_failed (index, reason))
    (function Quote_failed (index, reason) -> Some (index, reason) | _ -> None);
  case "invoke" (triple integer name goal)
    (fun (id, method_name, goal) -> Invoke {id; method_name; goal})
    (function Invoke {id; method_name; goal} -> Some (id, method_name, goal) | _ -> None);
  case "returned" (pair integer Kernel_rpc.reference) (fun (id, theorem) -> Returned (id, theorem))
    (function Returned (id, theorem) -> Some (id, theorem) | _ -> None);
  case "failed" (pair integer string) (fun (id, reason) -> Failed (id, reason))
    (function Failed (id, reason) -> Some (id, reason) | _ -> None);
  case "initialiser_failed" (pair integer string) (fun (stage, reason) -> Initialiser_failed (stage, reason))
    (function Initialiser_failed (stage, reason) -> Some (stage, reason) | _ -> None);
  case "stop" unit (fun () -> Stop) (function Stop -> Some () | _ -> None);
]
