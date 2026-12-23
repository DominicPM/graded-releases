(** Neither source resolution nor worker SDK lookup depends on logical opens. *)
type t = {
  root : string;
  jobs : int;
  sdk : string;
  compiler : Graded_host.Ml_compile.config;
  ml_timeout : float option;
  research_grace : float option;
  artefacts : [ `Off | `Cache | `Verify ];
  artefact_cache : string;
  cold : bool;
  given : string list;
}

exception Usage of string

type setup = {
  workspace : Graded_editor.Workspace.t;
  base : Graded.Theory.t;
  read : Graded.Theory_name.t -> (Graded.Source.t, string) result;
  display : string -> string;
  backend : unit -> Graded.Theory_document.backend;
  theory_images : Graded.Theory_image.t option;
}

let setup options =
  let workspace = Graded_editor.Workspace.create options.root in
  let base = Graded.Foundation.create (Graded.Bootstrap.create ()) in
  (* A file that cannot be read is named by its path beneath the root. *)
  let read name =
    let file = Graded_editor.Workspace.file name in
    let path = Filename.concat (Graded_editor.Workspace.root workspace) file in
    match Graded_editor.Workspace.read workspace name with
    | Error message when String.starts_with ~prefix:path message ->
        Error (file ^ String.sub message (String.length path) (String.length message - String.length path))
    | outcome -> outcome in
  let directory = options.artefact_cache in
  let implicit = not (List.mem "--artefacts" options.given) in
  let unavailable reason =
    (* The implicit default must never stop an engine from starting. *)
    Printf.eprintf "graded: the default theory image store %s is unavailable (%s); theory images are off\n%!" directory reason;
    None in
  (* Only cache mode admits stored theorems; verification checks every proof
     from source and writes the images it earns. *)
  if options.artefacts <> `Cache then Graded.Kernel.Image.disable ();
  let theory_images = match options.artefacts with
    | `Off -> None
    | (`Cache | `Verify) as mode ->
        (match Graded.Theory_image.create ~secret:(Graded.Theory_image.user_secret ()) ~read:(mode = `Cache)
                 ~directory:(Filename.concat directory "images") () with
         | images ->
             (* An exiting process still writes the images it has queued. *)
             at_exit (fun () -> Graded.Theory_image.close images);
             Some images
         | exception (Graded.Refusal.Refused reason | Sys_error reason) when implicit ->
             Graded.Kernel.Image.disable (); unavailable reason
         | exception Unix.Unix_error (error, _, _) when implicit ->
             Graded.Kernel.Image.disable (); unavailable (Unix.error_message error)) in
  {workspace; base; read; theory_images;
   display = Graded_editor.Workspace.relative workspace;
   backend = (fun () -> Graded_host.Ml_document.backend ?timeout:options.ml_timeout options.compiler)}

let verifier ?whole ?results setup = Option.map (Graded.Theory_image.verifier ?whole ?results) setup.theory_images

let artefact_status setup = match setup.theory_images with
  | Some images -> Graded.Theory_image.json images
  | None -> Graded.Theory_image.off_json ()

let report_artefacts setup =
  Option.iter (fun images ->
      Graded.Theory_image.drain images;
      let usage = Graded.Theory_image.usage images in
      Printf.eprintf "graded: theory images%s: %d theories installed whole (%d failed), %d with proofs from images, %d partly, %d from source; %d hits, %d misses, %d unusable, %d declined; %d obligations from images, %d refused, %d missing; %d images written (%d bytes), %d write failures\n%!"
        (if Graded.Theory_image.reads images then "" else " (verify: none read)")
        usage.installed usage.install_failures usage.from_image usage.partial usage.from_source usage.hits usage.misses
        usage.unusable usage.declined usage.accepted usage.refused usage.missing usage.writes usage.bytes_written
        usage.write_failures;
      List.iter (fun (reason, theories) ->
          Printf.eprintf "graded: theory images: %d theor%s not recorded whole: %s\n%!" theories
            (if theories = 1 then "y" else "ies") reason)
        (List.sort (fun (_, left) (_, right) -> compare right left) usage.fallbacks);
      List.iter (fun (theory, reason) -> Printf.eprintf "graded: theory images: refused %s: %s\n%!" theory reason)
        (List.rev (Graded.Theory_image.refusals images))) setup.theory_images

let reexported read names =
  let rec visit seen name =
    let key = Graded.Theory_name.to_string name in
    if List.mem key seen then seen else
    let seen = key :: seen in
    match Result.map (fun source -> Graded.Theory_syntax.parse source) (read name) with
    | Ok (Ok document) ->
        List.fold_left (fun seen (import : Graded.Theory_syntax.import) ->
            if import.public then visit seen import.path else seen) seen document.imports
    | Ok (Error _) | Error _ -> seen in
  List.rev (List.fold_left visit [] names)

let roots ?(wrap_single = false) read names = match names with
  | [name] when not wrap_single -> name, read
  | names ->
      let rec available index =
        let name = if index = 0 then "CommandLineRoots" else "CommandLineRoots" ^ string_of_int index in
        let theory = Graded.Theory_name.of_string name in
        if List.mem theory names || Result.is_ok (read theory) then available (index + 1)
        else name, theory in
      let name, root = available 0 in
      let source = Graded.Source.make ~uri:("memory:///" ^ name ^ ".grd") ~version:0
          ("theory " ^ name ^ " where\n"
           ^ String.concat "" (List.map (fun name -> "import " ^ Graded.Theory_name.to_string name ^ "\n") names)) in
      root, (fun theory -> if theory = root then Ok source else read theory)

(* An option giving a positive, finite number of seconds. *)
let seconds name value cell =
  if not (Float.is_finite value) || value <= 0. then raise (Usage (name ^ " must be positive and finite"));
  cell := Some value

let parse ?common ?(research = false) ?(extra = []) ?(argv = Sys.argv) ~usage () =
  let root = ref "." and arguments = ref [] in
  let sdk = ref (Filename.concat (Filename.dirname Sys.executable_name) "../src") in
  let compiler = ref None in
  let jobs = ref (Graded.Theory_scheduler.default_jobs ()) in
  let ml_timeout = ref None and research_grace = ref None in
  let artefacts = ref (if research then `Cache else `Off) and artefact_cache = ref None and cold = ref false in
  let given = ref [] in
  (* Every option records that it was given before it takes effect. *)
  let noting (key, spec, doc) =
    let note () = given := key :: !given in
    let spec = match spec with
      | Arg.Unit action -> Arg.Unit (fun () -> note (); action ())
      | Arg.Set cell -> Arg.Unit (fun () -> note (); cell := true)
      | Arg.String action -> Arg.String (fun value -> note (); action value)
      | Arg.Set_string cell -> Arg.String (fun value -> note (); cell := value)
      | Arg.Int action -> Arg.Int (fun value -> note (); action value)
      | Arg.Float action -> Arg.Float (fun value -> note (); action value)
      | spec -> spec in
    key, spec, doc in
  let specification = Arg.align (List.map noting ((List.filter (fun (key, _, _) ->
      Option.fold ~none:true ~some:(List.mem key) common) [
      "--memory-limit", Arg.Int (fun mebibytes -> Graded.Runtime_memory.configure ~mebibytes),
      "MIB Stop a check whose major heap reaches this budget (default GRADED_MEMORY_LIMIT_MB, otherwise none; 0 sets none)";
      "--jobs", Arg.Int (fun value -> if value < 1 then raise (Usage "--jobs must be positive"); jobs := value), "N Maximum concurrent theory checks, with half as many domains freezing html pages beside them, and definitions an export recovers at once";
      "--root", Arg.Set_string root, "DIRECTORY Source root (default: the current directory)";
      "--ml-sdk", Arg.Set_string sdk, "DIRECTORY Graded SDK in a Dune src build directory";
      "--ocamlc", Arg.String (fun program -> compiler := Some program),
      "PROGRAM OCaml compiler for embedded OCaml (default: the compiler that built the worker SDK, else ocamlc on PATH)";
      "--ml-timeout", Arg.Float (fun value -> seconds "--ml-timeout" value ml_timeout),
      "SECONDS Time limit for compiling embedded OCaml and for each call into it (default 30)";
      "--artefacts", Arg.String (function
        | "off" -> artefacts := `Off | "cache" -> artefacts := `Cache | "verify" -> artefacts := `Verify
        | _ -> raise (Usage "--artefacts takes off, cache or verify")),
      (if research then "MODE Theory images: cache (default) loads imported theories from trusted images and writes images of the rest; verify checks every proof from source and writes images; off neither reads nor writes them"
       else "MODE Theory images: off (default) neither reads nor writes them; cache loads imported theories from trusted images and writes images of the rest; verify checks every proof from source and writes images");
      "--artefact-cache", Arg.String (fun value -> artefact_cache := Some value),
      "DIRECTORY Private artefact store, with theory images in its images directory (default: _build/cache/graded/proofs in the dune project containing --root, else the user cache)";
    ] @ (if research then [
      "--research-grace", Arg.Float (fun value -> seconds "--research-grace" value research_grace),
      "SECONDS Time a research operation may take to stop after its limit or cancellation before it is abandoned (default 2)";
    ] else ["--cold", Arg.Set cold, " Read and write no theory images, nor html's cached pages, in this fresh command, regardless of option order"])) @ extra @ [
      "--version", Arg.Unit (fun () ->
          Printf.printf "%s, build %s\n" (Filename.remove_extension (Filename.basename argv.(0))) Graded_build.Build_identity.digest;
          exit 0), " Print the build of this executable and exit"])) in
  let usage = "usage: " ^ usage in
  (match Arg.parse_argv ~current:(ref 0) argv specification (fun argument -> arguments := argument :: !arguments) usage with
   | () -> ()
   | exception Arg.Help text -> print_string text; exit 0
   | exception Arg.Bad text ->
       (* [Arg] prefixes its first line with the program name and follows it
          with the option summary; the reason is what remains. *)
       let first = List.hd (String.split_on_char '\n' text) in
       let reason = match String.index_opt first ':' with
         | Some index -> String.trim (String.sub first (index + 1) (String.length first - index - 1))
         | None -> first in
       raise (Usage reason));
  let root = !root in
  let artefacts = if !cold then `Off else !artefacts in
  let artefact_cache = match !artefact_cache with
    | Some directory -> if Filename.is_relative directory then Filename.concat (Sys.getcwd ()) directory else directory
    | None -> Graded.Theory_image.default_cache root in
  let directory = if Filename.is_relative !sdk then Filename.concat (Sys.getcwd ()) !sdk else !sdk in
  {root; jobs = !jobs; sdk = directory; compiler = Graded_host.Ml_compile.development ?compiler:!compiler ~directory (); ml_timeout = !ml_timeout;
   research_grace = !research_grace; artefacts; artefact_cache;
   cold = !cold; given = List.sort_uniq String.compare !given},
  List.rev !arguments

(* Messages from the standard library and the tools' own layers arrive in
   either style; state each as a fragment. A capital followed by another
   capital, as in "OCaml", is part of a name and stays. *)
let fragment message =
  let message = String.trim message in
  let message = if String.ends_with ~suffix:"." message then String.sub message 0 (String.length message - 1) else message in
  if String.length message >= 2 && message.[1] >= 'a' && message.[1] <= 'z' then String.uncapitalize_ascii message
  else message

(* Checking allocates on every domain, and a minor collection stops them
   all, so with the runtime's default minor heap of 256k words the domains
   spend more time meeting at collections than checking: on four domains a
   check runs more slowly than on one. A minor heap of 8M words, 64 MiB,
   lets the main domain run between collections; the subset that took 88 s
   on four domains takes 37 s. A domain spawned later starts at the
   runtime's default, not at the main domain's, so the domains the process
   spawns are given a minor heap too, and since a server spawns many of
   them, the smallest that keeps its time: loading the 177 theories below
   the AArch64 immediate-arithmetic rules on four workers, under a load
   average of 6 to 45, took a median of 61 s at 256k words, 62 s at 1M, 41 s
   at 2M, 51 s at 4M and 43 s at 8M over six runs each, with 64k, 16k, 8k,
   4.4k and 2.5k minor collections and a peak of about 1.2 GB at 8M against
   0.95 GB at 2M; at 1M the time varied most with the load. 2M words is
   16 MiB a domain. An [s] in OCAMLRUNPARAM is the caller's own choice and
   stands, and reaches every domain itself. *)
let minor_heap_words = 8 * 1024 * 1024

let spawned_minor_heap_words = 2 * 1024 * 1024

(* A server keeps what it checks: about a megabyte and a half a theory, and
   a library has thousands. With the runtime's default space overhead of 120
   the major heap grows to over twice what is live. Loading the 127 theories
   below [Algebra.Group.PrimeTI.Hypothesis] on four domains, whose requested
   theory alone keeps its proof observations, left 101 MiB live and peaked at
   a heap of 307 MiB at the default, 252 MiB at an overhead of 80, 230 MiB at
   60 and 194 MiB at 40, in 31 s, 31 s, 30 s and 33 s: 60 gives up no time that
   a loaded machine does not hide. An [o] in OCAMLRUNPARAM is the caller's
   own choice and stands. *)
let space_overhead_percent = 60

(* The collector's settings as the runtime started, before any [Gc.set]:
   its defaults, or what OCAMLRUNPARAM gives. A generated solver runs on
   the main domain, and the SMT benchmarks run it at these. The checker's
   settings slow it down: [graded_cli smtlib] took
   4.55 s on the QF_LRA script TM-0226 and 0.30 s on the QF_ABV script 0273
   at them, against 3.38 s and 0.24 s at these, for the same work-hook
   ticks, with a peak resident set of 244 MB against 134 MB. In the
   benchmark on TM-0226, the 8M-word nursery alone took 34% more cycles
   though it ran 13% fewer instructions, and an overhead of 60 alone took
   15% more. *)
let started = Gc.get ()

type workload = Checking | Routing | Solving

let collect_for workload =
  let configured key = match Sys.getenv_opt "OCAMLRUNPARAM" with
    | Some parameters -> List.exists (fun part -> String.length part > 1 && part.[0] = key && part.[1] = '=')
                           (String.split_on_char ',' parameters)
    | None -> false in
  (* An MCP bridge is a separate process; its routing loop does not need
     the large main-domain nursery used by checking frontends. *)
  let overhead, main_heap, spawned_heap = match workload with
    | Checking -> space_overhead_percent, minor_heap_words, spawned_minor_heap_words
    | Routing -> space_overhead_percent, spawned_minor_heap_words, spawned_minor_heap_words
    | Solving -> started.space_overhead, started.minor_heap_size, started.minor_heap_size in
  if not (configured 'o') then Gc.set {(Gc.get ()) with space_overhead = overhead};
  if not (configured 's') then (
    Gc.set {(Gc.get ()) with minor_heap_size = main_heap};
    Graded.Domain_budget.set_minor_heap spawned_heap)

let tune_runtime ~workload () =
  (try Graded.Domain_budget.check_environment () with Graded.Refusal.Refused reason -> raise (Usage reason));
  Graded_host.Process_memory.install ();
  (match Sys.getenv_opt "GRADED_MEMORY_LIMIT_MB" with
   | None -> ()
   | Some value -> (match int_of_string_opt value with
       | Some mebibytes -> Graded.Runtime_memory.configure ~mebibytes
       | None -> Graded.Refusal.refuse "GRADED_MEMORY_LIMIT_MB must be a nonnegative integer"));
  collect_for workload

let main ~program ~workload ~usage run =
  let report message = prerr_endline (program ^ ": " ^ fragment message) in
  (* Ctrl-C raises [Sys.Break] where the program is, so that it unwinds to the
     exit below and the exit handlers run, such as the one that writes the
     theory images already queued. Without this the signal ends the process
     where it stands. *)
  Sys.catch_break true;
  match (tune_runtime ~workload (); run ()) with
  | code -> exit code
  | exception Usage reason -> report reason; prerr_endline ("usage: " ^ usage); exit 2
  | exception (Graded_presentation.Publication_error.Failed message | Graded.Refusal.Refused message | Sys_error message) ->
      report message; exit 1
  | exception Unix.Unix_error (error, operation, path) ->
      report ((if path = "" then operation else path) ^ ": " ^ fragment (Unix.error_message error)); exit 1
  | exception (Sys.Break | Graded.Control_exception.Cancelled) -> report "interrupted"; exit 130
  | exception exn ->
      match Graded.Control_exception.exhaustion exn with
      | Some exhausted -> report exhausted.message; exit 4
      | None ->
          (* Anything else is a defect of the program, not of its input. *)
          report ("internal error: " ^ Graded.Internal_error.describe exn); exit 3
