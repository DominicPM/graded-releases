(** Extension results cross the same finalisation boundary as native tactics. *)
open Graded
open Graded_wire

exception Error of string

exception Method_failed of string

let stop_grace = 0.5

type t = {
  process : Worker_process.t;
  service : Kernel_service.t;
  mutable names : Ident.t list;
  mutable stage : int option;
  quotations : int -> (Kernel_request.reference list, string) result;
  mutable next_id : int;
}

(** A worker paused in its serving loop exits on [Stop]; one that does not
    exit promptly is killed. *)
let close ?(grace = stop_grace) worker =
  (try Worker_process.send ~deadline:(Deadline.after grace) worker.process
         (Extension_protocol.message.encode Stop)
   with Worker_process.Error _ | Worker_process.Cancelled -> ());
  Worker_process.close ~grace worker.process

let status worker = Worker_process.status worker.process

let methods worker = worker.names

let stage worker = worker.stage

let log worker = Worker_process.log worker.process

let checked = function
  | Ok value -> value
  | Error (error : Kernel_service.error) -> raise (Error error.message)

let protect process action =
  try action () with
  | Method_failed _ as error -> raise error
  | error ->
    let backtrace = Printexc.get_raw_backtrace () in
    Worker_process.close process;
    Printexc.raise_with_backtrace error backtrace

let rec receive ?cancelled ~deadline service quotations process =
  let message = Worker_process.receive ?cancelled ~deadline process in
  match message with
  | Json.Object _ ->
      let poll () =
        if Option.fold ~none:false ~some:(fun cancelled -> cancelled ()) cancelled then
          raise Worker_process.Cancelled;
        if Deadline.expired deadline then raise (Worker_process.Error "the worker did not respond in time") in
      Worker_process.send ?cancelled ~deadline process (Kernel_rpc.handle ~poll service message);
      receive ?cancelled ~deadline service quotations process
  | _ ->
      let decoded =
        try Extension_protocol.message.decode message with
        | Json.Schema {path; message} ->
            raise (Error ("invalid worker lifecycle message: " ^ Json.schema_message path message)) in
      match decoded with
      | Quote index ->
          let response = match quotations index with
            | Ok references -> Extension_protocol.Quoted (index, references)
            | Error message -> Quote_failed (index, message) in
          Worker_process.send ?cancelled ~deadline process (Extension_protocol.message.encode response);
          receive ?cancelled ~deadline service quotations process
      | message -> message

let manifest names =
  let keys = List.map Ident.to_string names in
  if List.length keys <> List.length (List.sort_uniq String.compare keys) then
    raise (Error "worker advertised duplicate method names")

let start ?cancelled ?(quotations = fun _ -> (Error "no antiquotation context" : (_, string) result)) ~deadline ~service ~program ~arguments () =
  let process = Worker_process.start ~program ~arguments in
  protect process (fun () ->
      Kernel_service.transaction service (fun () ->
          match receive ?cancelled ~deadline service quotations process with
          | Ready names ->
              manifest names;
              {process; service; names; stage = None; quotations; next_id = 0}
          | Checkpoint (stage, names) when stage = 0 ->
              manifest names;
              {process; service; names; stage = Some stage; quotations; next_id = 0}
          | _ -> raise (Error "worker did not advertise its methods")))

let export_goal service arguments (goal : Tactics.goal) =
  let term value = checked (Kernel_service.publish_term service value) in
  let theorem value = checked (Kernel_service.publish_theorem service value) in
  Extension_protocol.{
    arguments = List.map (function
        | Proof_method.Term value -> Term (term value)
        | Proof_method.Facts values -> Facts (List.map theorem values)) arguments;
    context = List.map term goal.ctx;
    assumptions = List.map (fun (label, proof) -> label, theorem proof) goal.asl;
    conclusion = term goal.w;
    bound = goal.bound;
  }

let prove ?cancelled ~deadline ~arguments worker name goal =
  protect worker.process (fun () ->
      if not (List.exists (fun candidate -> Ident.components candidate = Ident.components name) worker.names) then
        raise (Error ("unknown extension method " ^ Ident.to_string name));
      if worker.next_id = max_int then raise (Error "extension invocation identity space exhausted");
      let id = worker.next_id in
      worker.next_id <- id + 1;
      let state = Proof_state.start (Theory.signature (Kernel_service.theory worker.service)) goal in
      let mark = Worker_process.mark worker.process in
      Kernel_service.invocation worker.service (fun () ->
          let message = Extension_protocol.Invoke {id; method_name = name; goal = export_goal worker.service arguments goal} in
          Worker_process.send ?cancelled ~deadline worker.process (Extension_protocol.message.encode message);
          match receive ?cancelled ~deadline worker.service worker.quotations worker.process with
          | Returned (reply_id, reference) when reply_id = id ->
              let theorem = checked (Kernel_service.theorem worker.service reference) in
              Proof_state.apply (Tactics.accept_as ("method " ^ Ident.to_string name) theorem) state |> Proof_state.theorem
          | Failed (reply_id, message) when reply_id = id ->
              raise (Method_failed (Worker_process.annotate worker.process ~since:mark message))
          | _ -> raise (Error "worker response does not match the proof invocation")))

let advance ?cancelled ~deadline worker =
  protect worker.process (fun () ->
      let stage = match worker.stage with Some stage -> stage | None -> raise (Error "worker has no remaining source stage") in
      let mark = Worker_process.mark worker.process in
      Kernel_service.transaction worker.service (fun () ->
          Worker_process.send ?cancelled ~deadline worker.process (Extension_protocol.message.encode (Advance stage));
          let names, next = match receive ?cancelled ~deadline worker.service worker.quotations worker.process with
            | Checkpoint (next, names) when next = stage + 1 -> names, Some next
            | Ready names -> names, None
            | Initialiser_failed (failed, message) when failed = stage ->
                raise (Error (Worker_process.annotate ~wait:0.5 worker.process ~since:mark
                    ("OCaml initialiser raised " ^ message)))
            | _ -> raise (Error "worker did not advance to the next source stage") in
          manifest names;
          if not (List.for_all (fun name -> List.mem name names) worker.names) then
            raise (Error "a source stage removed an existing proof method");
          worker.names <- names;
          worker.stage <- next))
