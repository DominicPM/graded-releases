(* Assertion helpers shared by the test executables. *)

open Graded
open Kernel

let () = Printexc.record_backtrace true

(* Every counter is atomic, so that assertions made in several domains are
   all counted. *)
let failures = Atomic.make 0

let assertions = Atomic.make 0

let fail () = Atomic.incr failures

(* A block running now: its qualified name, which names each failure inside
   it, the assertions made in it and in the blocks it encloses, and the block
   enclosing it. An assertion's own name need only be unique within its
   block. Each domain has its own innermost block, and one spawned inside a
   block counts its assertions to that block. *)
type frame = { name : string; asserted : int Atomic.t; outer : frame option }

let block = Domain.DLS.new_key ~split_from_parent:Fun.id (fun () -> None)

let current () = Option.map (fun frame -> frame.name) (Domain.DLS.get block)

let qualified name = match current () with None -> name | Some outer -> outer ^ ": " ^ name

let asserted () =
  Atomic.incr assertions;
  let rec count = function
    | None -> ()
    | Some frame -> Atomic.incr frame.asserted; count frame.outer in
  count (Domain.DLS.get block)

let check name cond =
  asserted ();
  if not cond then (
    fail ();
    Printf.printf "FAIL: %s\n%!" (qualified name))

(* A failure reporting what was expected and what happened instead, so it is
   diagnosable from the log alone. *)
let mismatch name ~expected ~actual =
  fail ();
  Printf.printf "FAIL: %s\n  expected: %s\n  actual:   %s\n%!" (qualified name) expected actual

let check_eq ?(equal = ( = )) name ~show expected actual =
  asserted ();
  if not (equal expected actual) then mismatch name ~expected:(show expected) ~actual:(show actual)

let verbose = match Sys.getenv_opt "GRADED_TEST_VERBOSE" with None | Some ("" | "0") -> false | Some _ -> true

let measure format = Printf.ksprintf (fun text -> if verbose then Printf.printf "%s\n%!" text) format

(* How many blocks ran, and the names of those no assertion ran in. *)
let blocks = Atomic.make 0

let unasserted = Atomic.make []

let rec note_unasserted name =
  let seen = Atomic.get unasserted in
  if not (Atomic.compare_and_set unasserted seen (name :: seen)) then note_unasserted name

(* Every exception is counted and reported, so an unexpected one fails its own
   block rather than aborting the executable and hiding later blocks. *)
let run name f =
  let outer = Domain.DLS.get block in
  let frame = { name = qualified name; asserted = Atomic.make 0; outer } in
  Domain.DLS.set block (Some frame);
  Atomic.incr blocks;
  (match f () with
   | () -> ()
   | exception error ->
       fail ();
       Printf.printf "FAIL (exception in %s): %s\n%s%!" frame.name (Printexc.to_string error)
         (Printexc.get_backtrace ()));
  if Atomic.get frame.asserted = 0 then note_unasserted frame.name;
  Domain.DLS.set block outer

(* The seed every randomised test of this executable mixes into its own,
   from [GRADED_TEST_SEED] when that is set, and whether one was used. *)
let seed = lazy (match Sys.getenv_opt "GRADED_TEST_SEED" with
    | None | Some "" -> None
    | Some text -> match int_of_string_opt (String.trim text) with
      | Some seed -> Some seed
      | None -> failwith ("GRADED_TEST_SEED is not an integer: " ^ text))

let randomised = Atomic.make false

let random_state default =
  Atomic.set randomised true;
  Random.State.make (match Lazy.force seed with
      | Some seed -> Array.append [|seed|] default
      | None -> default)

(* The watchdog counts the processor time of this process alone, so that
   neither the load of the machine nor a wait on another process, which
   [patience] bounds, brings it nearer. The handler may interrupt a write to
   a channel, so it writes to the descriptor and leaves at once. *)
let watchdog_seconds = match Sys.getenv_opt "GRADED_TEST_TIMEOUT" with
  | None | Some "" -> 1800.
  | Some text -> match float_of_string_opt (String.trim text) with
    | Some seconds when seconds >= 0. && Float.is_finite seconds -> seconds
    | Some _ | None -> failwith ("GRADED_TEST_TIMEOUT is not a number of seconds: " ^ text)

(* Each test module has the whole limit: [finish] sets the timer again. *)
let arm_watchdog () =
  if watchdog_seconds > 0. then
    ignore (Unix.setitimer Unix.ITIMER_PROF {Unix.it_interval = 0.; it_value = watchdog_seconds})

let () =
  if watchdog_seconds > 0. then (
    Sys.set_signal Sys.sigprof (Sys.Signal_handle (fun _ ->
        let report = Printf.sprintf
            "FAIL: %s\n  used %g seconds of processor time without finishing; GRADED_TEST_TIMEOUT sets the limit, and 0 removes it\n%s"
            (Option.value (current ()) ~default:"outside any block") watchdog_seconds
            (Printexc.raw_backtrace_to_string (Printexc.get_callstack 40)) in
        (try ignore (Unix.write_substring Unix.stderr report 0 (String.length report)) with Unix.Unix_error _ -> ());
        Unix._exit 3));
    arm_watchdog ())

(* How many assertions and blocks had run when the last test module
   finished, or [-1] before the first did. *)
let finished_at = Atomic.make (-1)

let progress () = Atomic.get assertions + Atomic.get blocks

(* A test module in which neither an assertion nor a block ran checked
   nothing, and each block no assertion ran in is named, since such a block
   checks something only if it raises when that fails. *)
(* The source file of [finish]'s caller, from the call stack, when the
   executable carries its debugging information. *)
let caller_file () =
  match Printexc.backtrace_slots (Printexc.get_callstack 3) with
  | Some slots when Array.length slots > 2 ->
      Option.map (fun (location : Printexc.location) -> location.filename) (Printexc.Slot.location slots.(2))
  | _ -> None

(* The processor time used when the last test module finished. *)
let finished_time = Atomic.make 0.

let finish () =
  let seconds = Sys.time () in
  measure "%s: %.1f s of processor time" (Option.value (caller_file ()) ~default:"a test module")
    (seconds -. Atomic.exchange finished_time seconds);
  let now = progress () in
  if now = max 0 (Atomic.get finished_at) then (
    fail ();
    print_endline "FAIL: a test ended without an assertion or a block");
  Atomic.set finished_at now;
  List.iter (Printf.printf "no assertion ran in: %s\n") (List.rev (Atomic.exchange unasserted []));
  flush stdout;
  arm_watchdog ()

let helping = Atomic.make false

let helper () = Atomic.set helping true

(* The verdict is given as the executable ends, by returning or by [exit],
   so that every test module linked into it runs whatever the ones before it
   found, and its exit status never hides a failure. What ran after the last
   test module finished, or in an executable in which none did, is a test
   module that ended without [finish]. The hook raises rather than exiting:
   the runtime then exits with status 2, and an exception already ending the
   executable, which the runtime reports after the exit hooks, is reported
   in its place instead of hidden. *)
let () =
  at_exit (fun () ->
      if not (Atomic.get helping) then begin
        if Atomic.get finished_at < 0 || progress () > Atomic.get finished_at then finish ();
        measure "%d assertion(s) in %d block(s)" (Atomic.get assertions) (Atomic.get blocks);
        let failed = Atomic.get failures in
        if failed > 0 then begin
          if Atomic.get randomised then
            Printf.printf "randomised tests ran with %s\n"
              (match Sys.getenv_opt "GRADED_TEST_SEED" with
               | Some text when text <> "" -> Printf.sprintf "GRADED_TEST_SEED=%s, which repeats this run" text
               | _ -> "their fixed seeds, as every run without GRADED_TEST_SEED does");
          flush stdout;
          (* The backtrace through the exit hooks says nothing; an exception
             already ending the executable keeps its own, captured before
             the hooks ran. *)
          Printexc.record_backtrace false;
          failwith (Printf.sprintf "%d failure(s)" failed)
        end
      end)

let is_constructive th = World.equal (grade th) World.intuitionistic

let at w th = World.equal (grade th) (w)

(* A theorem with no context and no hypotheses at the constructive grade. *)
let closed_constructive th =
  List.is_empty (context th) && List.is_empty (hypotheses th) && is_constructive th

(* Theorems with the same logical content: context, hypotheses, conclusion
   up to alpha-equivalence, and grade. *)
let same_theorem a b =
  let c1, h1, t1, g1 = destruct_theorem a and c2, h2, t2, g2 = destruct_theorem b in
  List.equal term_equal c1 c2 && List.equal Kernel.alpha_equal h1 h2 && Kernel.alpha_equal t1 t2 && World.equal g1 g2

let equal_type = type_equal

let equal_term = term_equal

let equal_thm = same_theorem

let equal_occurrence (left : Parser.occurrence) (right : Parser.occurrence) =
  Source.same_extent left.range right.range && match left.kind, right.kind with
  | Variable a, Variable b ->
      a.implicit = b.implicit && a.resembles = b.resembles
      && Option.equal (fun (a : Parser.inferred_type) (b : Parser.inferred_type) ->
          Kernel.type_equal a.ty b.ty && List.equal Kernel.type_equal a.flexible b.flexible)
        a.inferred b.inferred
  | Type_alias (a, types), Type_alias (b, others) ->
      String.equal a b && Option.equal (List.equal Kernel.type_equal) types others
  | Constant a, Constant b | Type_constructor a, Type_constructor b
  | Notation a, Notation b | Fact a, Fact b -> String.equal a b
  | Type_variable a, Type_variable b -> a = b
  | _ -> false

(* The same theorems in any order, each as often in one list as in the
   other. [same_theorem] is an equivalence, so removing any one match of
   each theorem of [a] from [b] decides it. *)
let same_theorems a b =
  let rec without th = function
    | [] -> None
    | other :: rest -> if same_theorem th other then Some rest else Option.map (List.cons other) (without th rest) in
  let rec matched a b = match a with
    | [] -> List.is_empty b
    | th :: rest -> match without th b with None -> false | Some b -> matched rest b in
  matched a b

let prop = prop_type

let empty_type signature (name, arity) =
  let parameters = List.init arity (fun i -> make_type_variable ("a" ^ string_of_int i)) in
  let host = List.fold_right (fun parameter host -> Syntax.make_function_type (parameter, host)) parameters prop_type in
  let predicate = make_abstraction (make_variable ("x", host), Syntax.falsity_term) in
  fst (new_basic_type_definition signature ~type_name:name ~rep_name:(name ^ "_rep") ~parameters predicate)

let pv = make_variable ("p", prop_type)

let qv = make_variable ("q", prop_type)

let rv = make_variable ("r", prop_type)

(* Waiting on another process or domain is bounded only to stop a hung
   test: no machine load delays a correct run by [patience] seconds, so
   reaching it means the awaited event will never come. A test of a limit
   itself constructs one that cannot race, such as a zero budget or a
   child that never answers. *)
let patience = 600.

(* A deadline [patience] seconds from now. *)
let patient_deadline () = Deadline.after patience

(* The result of [f] and the kernel work it charged: a measure of cost that,
   unlike elapsed time, does not depend on the machine or its load. *)
let work f =
  let charged = ref 0 in
  let result = Work_budget.with_limit ~steps:max_int ~poll:(fun () -> incr charged) f in
  result, !charged

let captured action =
  let lines = ref [] and lock = Mutex.create () in
  let result = Stderr_line.with_sink (fun line -> Mutex.protect lock (fun () -> lines := line :: !lines)) action in
  result, List.rev !lines

let contains = Text.contains

let reporting ?(permitted = []) expected action =
  let result, lines = captured action in
  List.iter (fun line ->
      check_eq "the only diagnostics are those expected" ~show:Fun.id ""
        (if List.exists (contains line) (expected @ permitted) then "" else line)) lines;
  List.iter (fun fragment -> check (Printf.sprintf "a diagnostic reports %S" fragment)
                (List.exists (fun line -> contains line fragment) lines)) expected;
  result

let succeeds_in_child ?permitted reports body =
  match Unix.fork () with
  | 0 ->
      let before = Atomic.get failures in
      (match reporting ?permitted reports body with
       | () -> Unix._exit (if Atomic.get failures > before then 1 else 0)
       | exception error -> prerr_endline (Printexc.to_string error); Unix._exit 1)
  | pid ->
      let deadline = patient_deadline () in
      let rec wait () = match Unix.waitpid [Unix.WNOHANG] pid with
        | 0, _ when not (Deadline.expired deadline) -> Unix.sleepf 0.01; wait ()
        | 0, _ -> Unix.kill pid Sys.sigkill; ignore (Unix.waitpid [] pid); false
        | _, Unix.WEXITED 0 -> true
        | _ -> false in
      wait ()

let temporary_directory = Scratch.directory

(* Unix socket paths are bounded at about 100 bytes, which a directory beneath
   macOS's per-user temporary directory exceeds, so this one is in /tmp. *)
let private_sockets () =
  let directory = Filename.temp_dir ~temp_dir:"/tmp" "graded-sockets-" "" in
  at_exit (fun () -> Scratch.remove directory);
  Unix.putenv "XDG_RUNTIME_DIR" directory

(* Read once, before a test can change directory. *)
let executable_directory =
  let executable = if Filename.is_relative Sys.executable_name then Filename.concat (Sys.getcwd ()) Sys.executable_name
    else Sys.executable_name in
  Filename.dirname executable

let built path = Filename.concat executable_directory path

(* Expected failures must identify the operation, not just any exception.
   [raises name ~expected accepted f] requires [f] to raise an exception
   that [accepted] holds of, described by [expected]; any other outcome,
   including another exception, is reported beside it. *)
let raises name ~expected accepted f =
  asserted ();
  match f () with
  | _ -> mismatch name ~expected ~actual:"no exception"
  | exception error when accepted error -> ()
  | exception error -> mismatch name ~expected ~actual:(Printexc.to_string error)

let succeeds name f =
  asserted ();
  match f () with
  | () -> ()
  | exception error -> mismatch name ~expected:"it returns" ~actual:(Printexc.to_string error)

let fails_with name expected f =
  raises name ~expected:(Printexc.to_string (Failure expected))
    (function Failure actual -> actual = expected | _ -> false) f

(* An expected refusal by a kernel operation, pinned like [fails_with]. *)
let refused_by_kernel name expected f =
  raises name ~expected:(Printexc.to_string (Kernel.Refused {origin = Kernel.Kernel_condition; reason = expected}))
    (function Kernel.Refused {reason = actual; _} -> actual = expected | _ -> false) f

(* An expected conflict between joined contexts, pinned like [fails_with]. *)
let conflicts_with name expected f =
  match f () with
  | _ -> check (name ^ " (no conflict)") false
  | exception Context_merge.Conflict actual -> check (name ^ ": " ^ actual) (actual = expected)

(* An expected refusal of what a reader wrote, pinned like [fails_with]. *)
let refused_with name expected f =
  raises name ~expected:(Printexc.to_string (Refusal.Refused {origin = Refusal.Not_applicable; reason = expected}))
    (function Refusal.Refused {reason = actual; _} -> actual = expected | _ -> false) f

(* An expected Invalid_argument, pinned like [fails_with]. *)
let invalid_with name expected f =
  raises name ~expected:(Printexc.to_string (Invalid_argument expected))
    (function Invalid_argument actual -> actual = expected | _ -> false) f

(* A failure the parser has already turned into a located diagnostic carries
   its source line and code around the message, and a refusal of a file names
   its temporary path, so only the reason is pinned. *)
let fails_reporting name expected f =
  raises name ~expected:(Printf.sprintf "Failure containing %S" expected)
    (function Failure actual -> contains actual expected | _ -> false) f

let refused_reporting name expected f =
  raises name ~expected:(Printf.sprintf "Refused containing %S" expected)
    (function Refusal.Refused {reason = actual; _} -> contains actual expected | _ -> false) f

(* A string reader's refusal is pinned by the first line of its report: the
   position [at] (line:column) and the reason with its code at the end of the
   line.  A reason listing every token the parser could have accepted is
   pinned by its tail, what it found, so notation added elsewhere does not
   disturb it. *)
let refused_at name ~at expected f =
  let prefix = "<input>:" ^ at ^ ": " in
  raises name ~expected:(Printf.sprintf "Refused whose first line starts %S and ends %S" prefix expected)
    (function
      | Refusal.Refused {reason = actual; _} ->
          let first = List.hd (String.split_on_char '\n' actual) in
          String.starts_with ~prefix first && String.ends_with ~suffix:expected first
      | _ -> false) f

(** The value of a successful step, or its diagnostic as a failure. *)
let success = function Ok value -> value | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)

let parse_theory ?on_failure source = Theory_syntax.parse ?on_failure source |> Result.map_error Theory_syntax.summary

(* A proof script parsed from the whole of [text]. *)
let script text = Proof_script.parse (Source.whole (Source.make ~uri:"file:///Proof.grd" ~version:1 text)) |> success

(* The theory [name] with [body] between its header and [end], parsed and
   checked over [initial]; a parse failure is returned like a check failure. *)
let check_theory ?extensions initial name body =
  let source = Source.make ~uri:("file:///" ^ name ^ ".grd") ~version:0
      ("theory " ^ name ^ " where\n" ^ body ^ "\n") in
  match parse_theory source with
  | Error diagnostic -> Error diagnostic
  | Ok document -> Theory_document.check ~options:{Theory_document.default_check_options with extensions = Option.value extensions ~default:[]} initial document

(* The theory [text] declares, parsed and checked as a new theory over
   [parent] and [imports]; a parse failure is returned like a check failure. *)
let check_document ?control ?extensions ?(imports = []) ?(uri = "memory:///Example.grd") ?(version = 0) parent text =
  match parse_theory (Source.make ~uri ~version text) with
  | Error diagnostic -> Error diagnostic
  | Ok document ->
      Theory_document.check ~options:{Theory_document.default_check_options with control; extensions = Option.value extensions ~default:[]} (Theory.import ~name:document.name parent imports) document

(* An outcome that must succeed, reporting the diagnostic where it does not. *)
let check_ok name outcome =
  asserted ();
  match outcome with
  | Ok _ -> ()
  | Error diagnostic -> check (name ^ ": " ^ Diagnostic.to_string diagnostic) false

(* A rejection is pinned by its code and its message, so a different check
   refusing the same text cannot pass for the one named. *)
let rejected name ~code ~message = function
  | Error (diagnostic : Diagnostic.t) ->
      check_eq name ~show:Fun.id (code ^ ": " ^ message) ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
  | Ok _ -> check (name ^ " (accepted)") false

(* A rejection whose message lists every token the parser could have
   accepted is pinned by its code and the tail of the message, what was
   found, so notation added elsewhere does not disturb it. *)
let rejected_ending name ~code ~ending = function
  | Error (diagnostic : Diagnostic.t) ->
      check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
        ((Diagnostic.code_name diagnostic.code) = code && String.ends_with ~suffix:ending diagnostic.message)
  | Ok _ -> check (name ^ " (accepted)") false
