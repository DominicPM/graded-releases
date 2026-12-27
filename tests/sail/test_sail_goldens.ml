(** Every golden output of the Sail translator checks as Graded.

    The translator's own tests (bin/sail_to_graded/test, run in the
    graded-sail switch) prove that its output is each fragment's golden
    [.expected] file. This test proves that each golden file is checked
    Graded: its theories, written under [Test.Sail], are checked with the
    sources of the repository's libraries as their imports, each read from
    the library that owns it, and validated as the library is, so that an
    error, a warning or missing documentation fails it. *)
open Graded
open Check

(** Goldens that do not check today, each with its reason. The list only
    shrinks: a golden on it that checks fails the test until it is removed. *)
let allowed : (string * string) list = []

(** The theory a generated file holds, from its path below the prefix. *)
let theory_of path =
  Theory_name.of_string
    (Sail_golden.prefix ^ "." ^ String.concat "." (String.split_on_char '/' (Filename.chop_suffix path ".grd")))

(** The umbrella of the prefix, which imports every generated theory. *)
let umbrella =
  Theory_name.of_string (Sail_golden.prefix ^ "." ^ List.hd (List.rev (String.split_on_char '.' Sail_golden.prefix)))

let same first second = String.equal (Theory_name.to_string first) (Theory_name.to_string second)

(** Check one golden's theories with the loader, which keeps the library's
    theories checked for the next golden; the problems found, none when it
    checks. *)
let check_golden loader name files =
  let generated = List.map (fun (path, text) ->
      theory_of path, Source.make ~uri:(Printf.sprintf "memory:///%s/%s" name path) ~version:0 text) files in
  let read theory =
    match List.find_opt (fun (generated, _) -> same generated theory) generated with
    | Some (_, source) -> Ok source
    | None -> Repository_libraries.read theory in
  match Theory_loader.check loader ~read umbrella with
  | Error diagnostic -> loader, [ Diagnostic.to_string diagnostic ]
  | Ok (checked_loader, statuses) ->
      let loader = Theory_loader.retain ~previous:loader checked_loader in
      let failures = List.filter_map (fun (theory, status) ->
          match status with
          | Theory_loader.Passed -> None
          | Theory_loader.Failed diagnostic -> Some (Theory_name.to_string theory ^ ": " ^ Diagnostic.to_string diagnostic)
          | Theory_loader.Blocked by -> Some (Theory_name.to_string theory ^ ": not checked, since " ^ Theory_name.to_string by ^ " failed"))
          statuses in
      if failures <> [] then loader, failures
      else
        let expected = List.map fst generated in
        let checked = List.filter_map (fun (theory, (entry : Theory_loader.entry)) ->
            if List.exists (same theory) expected then Option.map (fun checked -> theory, checked) (Theory_loader.checked entry)
            else None) (Theory_loader.entries checked_loader) in
        let report = Library_validation.check ~expected checked in
        loader, report.failures @ List.map (fun warning -> "warning: " ^ warning) report.warnings

let () =
  let names = Sail_golden.names () in
  let goldens = List.filter_map (fun name ->
      match Sail_golden.sources name with
      | None | Some [] -> None
      | Some files -> Some (name, files)) names in
  check "the translator goldens contain theories to check" (goldens <> []);
  List.iter (fun (name, _) ->
      check (Printf.sprintf "the allowance names a checked golden %s" name) (List.mem_assoc name goldens)) allowed;
  let loader = ref (Theory_loader.create (Foundation.create (Bootstrap.create ()))) in
  List.iter (fun (name, files) ->
      run ("the golden " ^ name ^ " checks") (fun () ->
          let next, problems = check_golden !loader name files in
          loader := next;
          match List.mem_assoc name allowed, problems with
          | false, [] -> check (Printf.sprintf "%s checks" name) true
          | true, _ :: _ -> check (Printf.sprintf "%s fails as its allowance records" name) true
          | false, problems ->
              List.iteri (fun index problem ->
                  if index < 10 then check (Printf.sprintf "%s: %s" name problem) false) problems
          | true, [] -> check (Printf.sprintf "%s checks now: remove it from the allowance" name) false)) goldens;
  finish ()
