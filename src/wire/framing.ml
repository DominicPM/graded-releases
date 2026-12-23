[@@@warning "+4"]

(** A framing decoder owns one bounded buffer and accepts arbitrary chunking. *)
exception Error of string

(* [Skip (remaining, size)] discards the rest of an oversized body of [size]
   bytes, whose declared length still marks the next frame's boundary. *)
type phase = Header | Body of int | Skip of int * int | Failed

type t = {
  buffer : Buffer.t;
  mutable phase : phase;
  mutable delimiter : int;
  max_header : int;
  max_body : int;
  on_oversized : (int -> unit) option;
}

let create ?(max_header = 8192) ?(max_body = 1_048_576) ?on_oversized () =
  if max_header < 4 || max_body < 0 then invalid_arg "framing: invalid limits";
  { buffer = Buffer.create 128; phase = Header; delimiter = 0; max_header; max_body; on_oversized }

let fail decoder message =
  decoder.phase <- Failed;
  Buffer.clear decoder.buffer;
  raise (Error message)

let content_length decoder =
  let header = Buffer.contents decoder.buffer in
  let length = ref None in
  String.split_on_char '\n' header |> List.iter (fun line ->
      if line <> "" then (
        if line.[String.length line - 1] <> '\r' then fail decoder "header requires CRLF";
        let line = String.sub line 0 (String.length line - 1) in
        if line <> "" then (
          if not (String.for_all (fun char -> char = '\t' || (char >= ' ' && char <= '~')) line) then
            fail decoder "header fields must contain printable ASCII";
          let colon = match String.index_opt line ':' with
            | Some colon -> colon
            | None -> fail decoder "malformed header field" in
          let name = String.sub line 0 colon |> String.lowercase_ascii in
          let value = String.sub line (colon + 1) (String.length line - colon - 1) |> String.trim in
          if name = "content-length" then (
            if !length <> None then fail decoder "duplicate Content-Length header";
            if value = "" || not (String.for_all (function '0' .. '9' -> true | _ -> false) value) then
              fail decoder "invalid Content-Length";
            match int_of_string_opt value with
            | Some size when size <= decoder.max_body || Option.is_some decoder.on_oversized -> length := Some size
            | _ -> fail decoder "frame body limit exceeded")))) ;
  match !length with Some length -> length | None -> fail decoder "missing Content-Length header"

let feed decoder chunk =
  if decoder.phase = Failed then raise (Error "decoder is unusable after a malformed frame");
  let completed = ref [] in
  let complete () =
    completed := Buffer.contents decoder.buffer :: !completed;
    if Buffer.length decoder.buffer > 65536 then Buffer.reset decoder.buffer else Buffer.clear decoder.buffer;
    decoder.phase <- Header;
    decoder.delimiter <- 0 in
  let length = String.length chunk in
  let expected = "\r\n\r\n" in
  (* Headers are scanned byte by byte for their delimiter; bodies are copied
     in one piece per chunk. *)
  let rec consume index =
    if index < length then
      match decoder.phase with
      | Failed -> raise (Error "decoder is unusable after a malformed frame")
      | Body remaining ->
          let count = min remaining (length - index) in
          Buffer.add_substring decoder.buffer chunk index count;
          if count = remaining then complete () else decoder.phase <- Body (remaining - count);
          consume (index + count)
      | Skip (remaining, size) ->
          let count = min remaining (length - index) in
          if count = remaining then (
            decoder.phase <- Header;
            decoder.delimiter <- 0;
            Option.iter (fun report -> report size) decoder.on_oversized)
          else decoder.phase <- Skip (remaining - count, size);
          consume (index + count)
      | Header ->
          if Buffer.length decoder.buffer = decoder.max_header then fail decoder "frame header limit exceeded";
          let char = chunk.[index] in
          Buffer.add_char decoder.buffer char;
          decoder.delimiter <-
            if char = expected.[decoder.delimiter] then decoder.delimiter + 1
            else if char = '\r' then 1 else 0;
          if decoder.delimiter = 4 then (
            let length = content_length decoder in
            Buffer.clear decoder.buffer;
            if length > decoder.max_body then decoder.phase <- Skip (length, length)
            else (
              decoder.phase <- Body length;
              if length = 0 then complete ()));
          consume (index + 1) in
  consume 0;
  List.rev !completed

let finish decoder =
  match decoder.phase with
  | Header when Buffer.length decoder.buffer = 0 -> ()
  | Header | Body _ | Skip _ -> fail decoder "truncated frame"
  | Failed -> raise (Error "decoder is unusable after a malformed frame")

let header body = Printf.sprintf "Content-Length: %d\r\n\r\n" (String.length body)

let encode body = header body ^ body
