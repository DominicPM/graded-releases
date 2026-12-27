[@@@warning "+4"]

type t = Directory of string | Http of string

let variable = "GRADED_REMOTE_CACHE"

let directory path = Directory (if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path)

let parse text =
  let text = String.trim text in
  let has prefix = String.starts_with ~prefix text in
  let after prefix = String.sub text (String.length prefix) (String.length text - String.length prefix) in
  let rec strip url = if String.ends_with ~suffix:"/" url then strip (String.sub url 0 (String.length url - 1)) else url in
  if text = "" then Error "a remote cache is named by a URL or a directory, but the name is empty"
  else if has "http://" || has "https://" then
    if String.length (after (if has "http://" then "http://" else "https://")) = 0 then
      Error (Printf.sprintf "the remote cache URL %s names no server" text)
    else Ok (Http (strip text))
  else if has "file://" then
    let path = after "file://" in
    if Filename.is_relative path then Error (Printf.sprintf "the remote cache URL %s does not name an absolute path" text)
    else Ok (Directory path)
  else
    match String.index_opt text ':' with
    | Some at when at + 2 < String.length text && String.sub text at 3 = "://" ->
        Error (Printf.sprintf "the remote cache URL %s is neither http, https nor file" text)
    | Some _ | None -> Ok (directory text)

let to_string = function Directory directory -> directory | Http url -> url

let key_path key = "keys/" ^ key
let pack_path file = "packs/" ^ file

type failure = Absent | Unreachable of string | Refused of string

let describe = function
  | Absent -> "it does not hold the file"
  | Unreachable reason -> "it cannot be reached: " ^ reason
  | Refused reason -> reason

type request = { path : string; destination : string; max_bytes : int }

(* A new private file beside [destination], to be renamed onto it. *)
let temporary destination =
  Filename.concat (Filename.dirname destination)
    (Printf.sprintf ".remote-%d-%d-%s" (Unix.getpid ()) (Domain.self () :> int)
       (Digest.BLAKE256.to_hex (Digest.BLAKE256.string (destination ^ string_of_float (Unix.gettimeofday ())))))

let remove path = try Unix.unlink path with Unix.Unix_error _ -> ()

let unix_reason error = String.uncapitalize_ascii (Unix.error_message error)

(* {2 Directories} *)

let buffer_bytes = 64 * 1024

let with_descriptor path flags mode action =
  let descriptor = Unix.openfile path (Unix.O_CLOEXEC :: flags) mode in
  Fun.protect ~finally:(fun () -> Unix.close descriptor) (fun () -> action descriptor)

(* Copy at most [max_bytes] from one file to a new one, a buffer at a time;
   [false] if the source holds more. *)
let copy_file ~source ~target ~mode ~max_bytes =
  with_descriptor source [Unix.O_RDONLY] 0 (fun input ->
      with_descriptor target [Unix.O_WRONLY; O_CREAT; O_EXCL] mode (fun output ->
          if mode <> 0o600 then Unix.fchmod output mode;
          let buffer = Bytes.create buffer_bytes in
          let rec copy total =
            match Unix.read input buffer 0 buffer_bytes with
            | 0 -> true
            | count when total + count > max_bytes -> false
            | count ->
                let rec write offset =
                  if offset < count then write (offset + Unix.write output buffer offset (count - offset)) in
                write 0;
                copy (total + count) in
          copy 0))

let reachable directory =
  match Unix.stat directory with
  | stat when stat.st_kind = Unix.S_DIR -> Ok ()
  | _ -> Error (Unreachable (directory ^ " is not a directory"))
  | exception Unix.Unix_error (error, _, _) -> Error (Unreachable (directory ^ ": " ^ unix_reason error))

let fetch_file directory request =
  Result.bind (reachable directory) (fun () ->
      let source = Filename.concat directory request.path in
      match Unix.stat source with
      | exception Unix.Unix_error (Unix.ENOENT, _, _) -> Error Absent
      | exception Unix.Unix_error (error, _, _) -> Error (Unreachable (source ^ ": " ^ unix_reason error))
      | stat when stat.st_kind <> Unix.S_REG -> Error (Refused (source ^ " is not a regular file"))
      | stat when stat.st_size > request.max_bytes -> Error (Refused (source ^ " is larger than its bound"))
      | _ ->
          let staged = temporary request.destination in
          match copy_file ~source ~target:staged ~mode:0o600 ~max_bytes:request.max_bytes with
          | true -> Unix.rename staged request.destination; Ok ()
          | false -> remove staged; Error (Refused (source ^ " is larger than its bound"))
          | exception Unix.Unix_error (error, _, _) ->
              remove staged; Error (Unreachable (source ^ ": " ^ unix_reason error)))

(* A directory cache is created if absent, as a builder's first
   publication makes it. *)
let publish_file directory ~path ~source =
  let target = Filename.concat directory path in
  match Graded_core.File.make_directory (Filename.dirname target) with
  | exception Sys_error reason -> Error (Unreachable reason)
  | () ->
      let staged = temporary target in
      match copy_file ~source ~target:staged ~mode:0o644 ~max_bytes:max_int with
      | true | false -> Unix.rename staged target; Ok ()
      | exception Unix.Unix_error (error, _, _) -> remove staged; Error (Unreachable (target ^ ": " ^ unix_reason error))

(* {2 HTTP} *)

let connect_seconds = 10
let slowest_bytes_per_second = 1024
let stall_seconds = 30

(* How long [curl] may run in all, beyond which it is killed: a transfer
   that keeps moving but never ends. *)
let longest_transfer = 3600.
let longest_request = 120.

let url base path = base ^ "/" ^ path

let common = [
  "--silent"; "--show-error"; "--proto"; "=http,https"; "--proto-redir"; "=http,https"; "--location"; "--max-redirs"; "5";
  "--netrc-optional"; "--connect-timeout"; string_of_int connect_seconds;
  "--speed-limit"; string_of_int slowest_bytes_per_second; "--speed-time"; string_of_int stall_seconds;
  "--write-out"; "%{http_code}"]

(* Run [curl] for each argument list, at most [transfers] at once, in a
   private directory removed afterwards, and interpret each answer: the
   HTTP status it reports, or why it gave up. *)
let transfers = 4

type answer = Status of int | Failed of failure

let curl ~timeout argument_lists =
  match Helper_process.find "curl" with
  | None ->
      List.map (fun _ -> Failed (Unreachable "curl, which speaks HTTP for Graded, was not found in an absolute directory of PATH"))
        argument_lists
  | Some program ->
      let directory = Filename.temp_dir ~perms:0o700 "graded-remote-" "" in
      Fun.protect ~finally:(fun () -> Graded_core.File.remove_tree directory) (fun () ->
          let interpret = function
            | Helper_process.Timed_out -> Failed (Unreachable (Printf.sprintf "curl did not finish within %g seconds" timeout))
            | Signalled -> Failed (Unreachable "curl was stopped by a signal")
            | Exited {status = 0; output; _} ->
                (match int_of_string_opt (String.trim output) with
                 | Some code -> Status code
                 | None -> Failed (Unreachable "curl reported no HTTP status"))
            | Exited {status = 63; _} -> Failed (Refused "the file is larger than its bound")
            | Exited {complaint; _} -> Failed (Unreachable (Helper_process.first_line complaint)) in
          let pending = Queue.create () and answers = Array.make (List.length argument_lists) (Status 0) in
          let finish () =
            let index, running = Queue.pop pending in
            answers.(index) <- interpret (Helper_process.finish running) in
          List.iteri (fun index arguments ->
              if Queue.length pending >= transfers then finish ();
              match Helper_process.start ~program (common @ arguments) ~directory ~name:(string_of_int index) ~timeout () with
              | running -> Queue.push (index, running) pending
              | exception Unix.Unix_error (error, _, _) -> answers.(index) <- Failed (Unreachable ("curl: " ^ unix_reason error)))
            argument_lists;
          while not (Queue.is_empty pending) do finish () done;
          Array.to_list answers)

let answered code = Unreachable (Printf.sprintf "the server answered HTTP %d" code)

(* Each file is staged in a private file made before [curl] writes it,
   which keeps its mode. *)
let fetch_http base requests =
  let staged = List.map (fun request ->
      let staged = temporary request.destination in
      Unix.close (Unix.openfile staged [Unix.O_WRONLY; O_CREAT; O_EXCL; O_CLOEXEC] 0o600);
      staged) requests in
  let answers = curl ~timeout:longest_transfer (List.map2 (fun request staged ->
      ["--max-filesize"; string_of_int request.max_bytes; "--output"; staged; url base request.path]) requests staged) in
  List.map2 (fun (request, staged) answer ->
      let outcome = match answer with
        | Status 200 ->
            (match Unix.stat staged with
             | stat when stat.st_size <= request.max_bytes -> Unix.rename staged request.destination; Ok ()
             | _ -> Error (Refused "the file is larger than its bound")
             | exception Unix.Unix_error (error, _, _) -> Error (Unreachable (unix_reason error)))
        | Status (404 | 410) -> Error Absent
        | Status code -> Error (answered code)
        | Failed failure -> Error failure in
      if Result.is_error outcome then remove staged;
      outcome) (List.combine requests staged) answers

(* {2 Either} *)

let fetch_all cache requests = match cache with
  | Directory directory -> List.map (fetch_file directory) requests
  | Http base -> fetch_http base requests

let fetch cache request = List.hd (fetch_all cache [request])

let holds cache path = match cache with
  | Directory directory ->
      (match Unix.stat (Filename.concat directory path) with
       | stat -> Ok (stat.st_kind = Unix.S_REG)
       | exception Unix.Unix_error (Unix.ENOENT, _, _) -> Ok false
       | exception Unix.Unix_error (error, _, _) -> Error (Unreachable (unix_reason error)))
  | Http base ->
      match curl ~timeout:longest_request [["--head"; "--output"; "/dev/null"; url base path]] with
      | [Status 200] -> Ok true
      | [Status (404 | 410)] -> Ok false
      | [Status code] -> Error (answered code)
      | [Failed failure] -> Error failure
      | [] | _ :: _ :: _ -> Error (Unreachable "curl gave no answer")

let publish cache ~path ~source = match cache with
  | Directory directory -> publish_file directory ~path ~source
  | Http base ->
      match curl ~timeout:longest_transfer [["--upload-file"; source; "--output"; "/dev/null"; url base path]] with
      | [Status code] when code >= 200 && code < 300 -> Ok ()
      | [Status code] -> Error (answered code)
      | [Failed failure] -> Error failure
      | [] | _ :: _ :: _ -> Error (Unreachable "curl gave no answer")
