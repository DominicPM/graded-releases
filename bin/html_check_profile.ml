open Graded

module J = Graded_wire.Json

type row = {
  mutable marks : (string * J.t) list;
  mutable session : bool option;
  mutable installed : bool option;
  mutable proofs : (int * int) option;
  mutable publication : string option;
  mutable presentation_ended : bool;
}

type t = {
  clock : Deadline.timer;
  active : bool Atomic.t;
  output : out_channel;
  lock : Mutex.t;
  open_rows : (Theory_name.t, row) Hashtbl.t;
  finished : (Theory_name.t * row * string) Queue.t;
  imports : (Theory_name.t, Theory_name.t list) Hashtbl.t;
  mutable steps : int option;
  mutable closure_size : int option;
}

let integer = J.integer
let string text = J.String text
let name theory = string (Theory_name.to_string theory)
let optional encode = function Some value -> encode value | None -> J.Null
let seconds_us seconds = integer (int_of_float (seconds *. 1_000_000.))
let now profile = seconds_us (Deadline.elapsed profile.clock)

let warn reason =
  try Printf.eprintf "graded_cli html: theory profile unavailable: %s\n%!" reason
  with Sys_error _ | Unix.Unix_error _ -> ()

let write profile action =
  if Atomic.get profile.active then
    try action ()
    with
    | Sys_error reason | J.Unencodable reason ->
        Atomic.set profile.active false;
        warn reason
    | Unix.Unix_error (error, operation, _) ->
        Atomic.set profile.active false;
        warn (operation ^ ": " ^ Unix.error_message error)

let line profile fields =
  let text = J.encode (J.Object fields) in
  output_string profile.output text;
  output_char profile.output '\n'

let start ~root ~theories ~source_fingerprint ~jobs ~proof_cache ~image_mode =
  match Sys.getenv_opt "GRADED_HTML_THEORY_PROFILE" with
  | None -> None
  | Some path ->
      match open_out_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o600 path with
      | exception (Sys_error reason | Invalid_argument reason) -> warn reason; None
      | output ->
          let clock = Deadline.start () in
          let wall = Unix.gettimeofday () in
          let anchor_span = Deadline.elapsed clock in
          let profile = {clock; active = Atomic.make true; output;
                         lock = Mutex.create (); open_rows = Hashtbl.create 256;
                         finished = Queue.create (); imports = Hashtbl.create 256;
                         steps = None; closure_size = None} in
          write profile (fun () ->
              line profile ["kind", string "header"; "schema", integer 1;
                            "build", string Graded_build.Build_identity.digest;
                            "frontend", string Frontend_identity.digest;
                            "trusted", string Trusted_identity.digest;
                            "unixEpochUs", seconds_us (wall -. anchor_span /. 2.);
                            "clockAnchorSpanUs", seconds_us anchor_span;
                            "wordBytes", integer (Sys.word_size / 8);
                            "root", string root; "theories", J.Array (List.map name theories);
                            "sourceInventory", string (source_fingerprint ()); "jobs", integer jobs;
                            "proofCache", optional string proof_cache; "imageMode", string image_mode];
              flush output);
          if Atomic.get profile.active then Some profile else (close_out_noerr output; None)

let row profile theory =
  match Hashtbl.find_opt profile.open_rows theory with
  | Some row -> row
  | None ->
      let row = {marks = []; session = None; installed = None; proofs = None;
                 publication = None; presentation_ended = false} in
      Hashtbl.add profile.open_rows theory row;
      row

let update profile theory action =
  if Atomic.get profile.active then
    Mutex.protect profile.lock (fun () -> action (row profile theory))

let mark profile theory label =
  if Atomic.get profile.active then (
    let at = now profile in
    update profile theory (fun row -> row.marks <- (label, at) :: row.marks))

let steps profile count =
  if Atomic.get profile.active then
    Mutex.protect profile.lock (fun () -> profile.steps <- Some count)

(* Called under the observer lock, after the last worker-side callback
   that can contribute to the row. The terminal drain handles a passed
   theory for which no presentation consumer was called. *)
let enqueue profile theory row outcome =
  Hashtbl.remove profile.open_rows theory;
  Queue.push (theory, row, outcome) profile.finished

let publish profile theory outcome =
  let at = now profile in
  update profile theory (fun row ->
      row.marks <- ("publishedUs", at) :: ("steps", optional integer profile.steps) :: row.marks;
      profile.steps <- None;
      row.publication <- Some outcome;
      if outcome = "failed" || row.presentation_ended then enqueue profile theory row outcome)

let activity profile : Theory_loader.activity -> unit = function
  | Closure count ->
      Mutex.protect profile.lock (fun () -> profile.closure_size <- Some count)
  | Queued theory -> mark profile theory "queuedUs"
  | Checking theory -> mark profile theory "checkingUs"
  | Finished theory -> mark profile theory "finishedUs"
  | Checked theory -> publish profile theory "passed"
  | Check_failed theory -> publish profile theory "failed"
  | Discovering _ | Commands _ | Surveying _ | Waiting _ | Acquired _ | Awaiting _ | Warned _ -> ()

let verifier profile verify (input : Theory_loader.verification_input) =
  if not (Atomic.get profile.active) then verify input else
  let theory = input.verification_document.name in
  mark profile theory "lookupStartUs";
  let found = verify input in
  let at = now profile in
  update profile theory (fun row ->
      row.session <- Some (Option.is_some found);
      row.marks <- ("lookupEndUs", at) :: row.marks);
  Option.map (fun (session : Theory_loader.verification_session) ->
      let authored = ref 0 and certified = ref 0 in
      {session with
       observe_proved = (fun obligation ->
           session.observe_proved obligation;
           incr (if obligation.source_checked then authored else certified));
       install = (fun document initial ->
           mark profile theory "installStartUs";
           let installed = session.install document initial in
           let at = now profile in
           update profile theory (fun row ->
               row.installed <- Some (Option.is_some installed);
               row.marks <- ("installEndUs", at) :: row.marks);
           installed);
       complete_theory = (fun checked ->
           mark profile theory "recordStartUs";
           session.complete_theory checked;
           mark profile theory "recordEndUs");
       close_verification = (fun () ->
           session.close_verification ();
           update profile theory (fun row ->
               if row.installed <> Some true then row.proofs <- Some (!authored, !certified)))}) found

let presentation profile theory action =
  mark profile theory "presentationStartUs";
  let ended outcome =
    let at = now profile in
    update profile theory (fun row ->
        row.marks <- ("presentationEndUs", at) :: ("presentationOutcome", string outcome) :: row.marks;
        row.presentation_ended <- true;
        Option.iter (enqueue profile theory row) row.publication) in
  match action () with
  | () -> ended "finished"
  | exception error ->
      let backtrace = Printexc.get_raw_backtrace () in
      ended "interrupted";
      Printexc.raise_with_backtrace error backtrace

let write_row profile (theory, row, outcome) =
  let proofs = optional (fun (authored, certified) ->
      J.Object ["authored", integer authored; "certified", integer certified]) row.proofs in
  line profile (["kind", string "theory"; "theory", name theory; "outcome", string outcome;
                 "verificationSession", optional (fun value -> J.Bool value) row.session;
                 "installedWhole", optional (fun value -> J.Bool value) row.installed;
                 "obligations", proofs] @ List.rev row.marks)

let tick profile =
  write profile (fun () ->
      let at = now profile in
      let gc = Gc.quick_stat () in
      let completed = Queue.create () in
      Mutex.protect profile.lock (fun () -> Queue.transfer profile.finished completed);
      Queue.iter (write_row profile) completed;
      line profile ["kind", string "gc"; "atUs", at;
                    "majorCollections", integer gc.major_collections;
                    "forcedMajorCollections", integer gc.forced_major_collections;
                    "compactions", integer gc.compactions;
                    "heapWords", integer gc.heap_words; "liveWords", integer gc.live_words];
      flush profile.output)

let imports profile theory dependencies =
  if Atomic.get profile.active then Hashtbl.replace profile.imports theory dependencies

let closure profile statuses =
  write profile (fun () ->
      List.iter (fun (theory, (status : Theory_loader.status)) ->
          let outcome, blocker = match status with
            | Passed -> "passed", J.Null
            | Failed _ -> "failed", J.Null
            | Blocked dependency -> "blocked", name dependency in
          line profile ["kind", string "closure"; "theory", name theory; "outcome", string outcome;
                        "blockedBy", blocker;
                        "imports", optional (fun names -> J.Array (List.map name names))
                          (Hashtbl.find_opt profile.imports theory)])
        statuses)

let finish profile outcome =
  write profile (fun () ->
      Hashtbl.iter (fun theory row ->
          let outcome = Option.value ~default:"unpublished" row.publication in
          write_row profile (theory, row, outcome)) profile.open_rows;
      line profile ["kind", string "end"; "outcome", string outcome;
                    "discovered", optional integer profile.closure_size; "atUs", now profile];
      flush profile.output)

let run profile check =
  Fun.protect ~finally:(fun () -> close_out_noerr profile.output) (fun () ->
      tick profile;
      match check () with
      | Ok statuses as result ->
          tick profile;
          closure profile statuses;
          let outcome = if List.for_all (fun (_, status) -> status = Theory_loader.Passed) statuses
            then "passed" else "failed" in
          finish profile outcome;
          result
      | Error _ as result ->
          tick profile;
          finish profile "rejected";
          result
      | exception error ->
          let backtrace = Printexc.get_raw_backtrace () in
          tick profile;
          finish profile "interrupted";
          Printexc.raise_with_backtrace error backtrace)
