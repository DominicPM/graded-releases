(* Assertion helpers shared by the test executables. *)

open Graded
open Kernel

let () = Printexc.record_backtrace true

let failures = ref 0

(* The block running now, which names each failure inside it: an
   assertion's own name need only be unique within its block. *)
let block = ref None

let qualified name = match !block with None -> name | Some outer -> outer ^ ": " ^ name

let check name cond =
  if not cond then (
    incr failures;
    Printf.printf "FAIL: %s\n%!" (qualified name))

(* A failure reporting what was expected and what happened instead, so it is
   diagnosable from the log alone. *)
let mismatch name ~expected ~actual =
  incr failures;
  Printf.printf "FAIL: %s\n  expected: %s\n  actual:   %s\n%!" (qualified name) expected actual

let check_eq ?(equal = ( = )) name ~show expected actual =
  if not (equal expected actual) then mismatch name ~expected:(show expected) ~actual:(show actual)

(* Every exception is counted and reported, so an unexpected one fails its own
   block rather than aborting the executable and hiding later blocks. *)
let run name f =
  let outer = !block in
  block := Some (match outer with None -> name | Some outer -> outer ^ ": " ^ name);
  (match f () with
   | () -> ()
   | exception error ->
       incr failures;
       Printf.printf "FAIL (exception in %s): %s\n%s%!" (Option.get !block) (Printexc.to_string error)
         (Printexc.get_backtrace ()));
  block := outer

(* The seed every randomised test of this executable mixes into its own,
   from [GRADED_TEST_SEED] when that is set, and whether one was used. *)
let seed = lazy (match Sys.getenv_opt "GRADED_TEST_SEED" with
    | None | Some "" -> None
    | Some text -> match int_of_string_opt (String.trim text) with
      | Some seed -> Some seed
      | None -> failwith ("GRADED_TEST_SEED is not an integer: " ^ text))

let randomised = ref false

let random_state default =
  randomised := true;
  Random.State.make (match Lazy.force seed with
      | Some seed -> Array.append [|seed|] default
      | None -> default)

let finished = ref false

let report () =
  Printf.printf "%d failure(s)\n" !failures;
  if !randomised then
    Printf.printf "randomised tests ran with %s\n"
      (match Sys.getenv_opt "GRADED_TEST_SEED" with
       | Some text when text <> "" -> Printf.sprintf "GRADED_TEST_SEED=%s, which repeats this run" text
       | _ -> "their fixed seeds, as every run without GRADED_TEST_SEED does")

let finish () =
  finished := true;
  if !failures > 0 then (report (); exit 1)

(* An executable that ends without [finish], by returning or by [exit], still
   fails when an assertion failed: its exit status never hides a failure.
   Raising from the exit hook makes the runtime report the exception and exit
   with status 2, and leaves an exception that is already ending the
   executable to be reported in its place. *)
let () =
  at_exit (fun () ->
      if not !finished && !failures > 0 then (
        finished := true;
        report ();
        failwith "an assertion failed and the executable ended without Check.finish"))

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

let contains = Text.contains

(* A directory tree, its symbolic links unlinked rather than followed. *)
let rec remove path =
  match Unix.lstat path with
  | { Unix.st_kind = Unix.S_DIR; _ } ->
      Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path);
      Unix.rmdir path
  | _ -> Sys.remove path
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> ()

let temporary_directory prefix =
  let directory = Filename.temp_dir prefix "" |> Unix.realpath in
  at_exit (fun () -> remove directory);
  directory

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
  match f () with
  | _ -> mismatch name ~expected ~actual:"no exception"
  | exception error when accepted error -> ()
  | exception error -> mismatch name ~expected ~actual:(Printexc.to_string error)

let fails_with name expected f =
  raises name ~expected:(Printexc.to_string (Failure expected))
    (function Failure actual -> actual = expected | _ -> false) f

(* An expected refusal by a kernel operation, pinned like [fails_with]. *)
let refused_by_kernel name expected f =
  raises name ~expected:(Printexc.to_string (Kernel.Refused expected))
    (function Kernel.Refused actual -> actual = expected | _ -> false) f

(* An expected conflict between joined contexts, pinned like [fails_with]. *)
let conflicts_with name expected f =
  match f () with
  | _ -> check (name ^ " (no conflict)") false
  | exception Context_merge.Conflict actual -> check (name ^ ": " ^ actual) (actual = expected)

(* An expected refusal of what a reader wrote, pinned like [fails_with]. *)
let refused_with name expected f =
  raises name ~expected:(Printexc.to_string (Refusal.Refused expected))
    (function Refusal.Refused actual -> actual = expected | _ -> false) f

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
    (function Refusal.Refused actual -> contains actual expected | _ -> false) f

(* A string reader's refusal is pinned by the first line of its report: the
   position [at] (line:column) and the reason with its code at the end of the
   line.  A reason listing every token the parser could have accepted is
   pinned by its tail, what it found, so notation added elsewhere does not
   disturb it. *)
let refused_at name ~at expected f =
  let prefix = "<input>:" ^ at ^ ": " in
  raises name ~expected:(Printf.sprintf "Refused whose first line starts %S and ends %S" prefix expected)
    (function
      | Refusal.Refused actual ->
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
let check_ok name = function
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
