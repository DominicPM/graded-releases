(** Extension I/O is local to one connection and one worker domain. *)
open Graded_wire

exception Error of string

type t = {
  input : in_channel;
  output : out_channel;
  decoder : Framing.t;
  mutable pending : string list;
  mutable request_id : int;
  mutable closed : bool;
  owner : Domain.id;
}

let create ~input ~output = {
  input; output; decoder = Limits.decoder Limits.worker; pending = [];
  request_id = 0; closed = false; owner = Domain.self ();
}

let check connection =
  if connection.closed then raise (Error "extension connection is closed");
  if Domain.self () <> connection.owner then raise (Error "extension connection belongs to another domain")

let stdio () =
  flush stdout;
  (* The protocol moves to descriptors that programs the worker runs do not
     inherit; what they read is empty and what they print is diagnostic. *)
  let output = Unix.dup ~cloexec:true Unix.stdout and input = Unix.dup ~cloexec:true Unix.stdin in
  Unix.dup2 Unix.stderr Unix.stdout;
  let empty = Unix.openfile "/dev/null" [Unix.O_RDONLY; Unix.O_CLOEXEC] 0 in
  Unix.dup2 ~cloexec:false empty Unix.stdin;
  Unix.close empty;
  create ~input:(Unix.in_channel_of_descr input) ~output:(Unix.out_channel_of_descr output)

let close connection =
  if not connection.closed then (
    check connection;
    connection.closed <- true;
    close_in_noerr connection.input;
    close_out_noerr connection.output)

let receive connection =
  check connection;
  let rec read () =
    match connection.pending with
    | first :: rest -> connection.pending <- rest; Limits.parse Limits.worker first
    | [] ->
        let chunk = Bytes.create 4096 in
        let count = input connection.input chunk 0 (Bytes.length chunk) in
        if count = 0 then (
          Framing.finish connection.decoder;
          raise (Error "kernel service closed the connection"));
        connection.pending <- Framing.feed connection.decoder (Bytes.sub_string chunk 0 count);
        read () in
  try read () with
  | Json.Error error -> raise (Error error.message)
  | Json.Schema {path; message} -> raise (Error (Json.schema_message path message))
  | Framing.Error message -> raise (Error message)

let send connection message =
  check connection;
  (* Diagnostic output precedes the message it explains. *)
  flush stdout;
  flush stderr;
  let body = Limits.encode Limits.worker message in
  output_string connection.output (Framing.header body);
  output_string connection.output body;
  flush connection.output

let call connection request =
  check connection;
  if connection.request_id = max_int then raise (Error "request identity space exhausted");
  let id = connection.request_id in
  connection.request_id <- id + 1;
  send connection (Graded.Kernel_rpc.encode_request ~id request);
  let response = receive connection in
  try
    if Json.member_opt "version" response <> Some (Json.integer 1)
       || Json.member_opt "id" response <> Some (Json.integer id) then
      raise (Error "kernel reply does not match the request");
    match Json.member_opt "error" response with
    | Some error ->
        let code = Codec.member "code" Codec.string error and message = Codec.member "message" Codec.string error in
        raise (Error (code ^ ": " ^ message))
    | None -> Codec.member "result" (Graded.Kernel_rpc.reply request) response
  with Json.Schema {path; message} -> raise (Error ("malformed kernel reply: " ^ Json.schema_message path message))
