[@@@warning "+4"]

(** TikZ drawing; see the interface. *)

(* The diagram palette: each hue's name, its colour in a drawing, and the
   ordinary TikZ colour names that stand for it. *)
let hues = [
  "blue", (27, 85, 160), ["blue"; "cyan"];
  "red", (137, 56, 39), ["red"];
  "green", (11, 114, 102), ["green"; "teal"];
  "amber", (156, 99, 12), ["orange"];
  "violet", (132, 55, 143), ["purple"; "violet"];
]

let palette = List.map (fun (name, rgb, _) -> name, rgb) hues

let preamble = {|\documentclass[tikz,border=3pt]{standalone}
\usepackage{amsmath,amssymb}
\usepackage{tikz-cd}
\usetikzlibrary{angles,quotes,calc,intersections,arrows.meta,through}
|} ^ String.concat "" (List.map (fun (name, (r, g, b), aliases) ->
    Printf.sprintf "\\definecolor{graded%s}{RGB}{%d,%d,%d}\n" name r g b
    ^ String.concat "" (List.map (fun alias -> Printf.sprintf "\\colorlet{%s}{graded%s}\n" alias name) aliases)) hues)
^ {|\tikzset{
  every picture/.append style={line cap=round,line join=round,>={Stealth[length=2mm]}},
  every node/.append style={font=\small},
  graded box/.style={draw,rounded corners=2pt,align=center,inner sep=5pt},
  graded arrow/.style={-{Stealth[length=2mm]},thick},
  graded callout/.style={fill=white,rounded corners=1pt,inner sep=2pt,text=black},
  graded leader/.style={semithick}
}
\begin{document}
|}

(* The absolute path of [program] in the first directory of the [PATH] that
   holds it. *)
let find_on_path program =
  let path = Option.value ~default:"" (Sys.getenv_opt "PATH") in
  List.find_map (fun directory ->
      let candidate = Filename.concat directory program in
      if directory <> "" && not (Filename.is_relative directory) && Sys.file_exists candidate then Some candidate else None)
    (String.split_on_char ':' path)

let on_path program = Option.is_some (find_on_path program)

(* TeX reads any file its process may read: [\input] of an absolute path,
   or of one through [..], is not stopped by [-no-shell-escape] nor by
   kpathsea's [openin_any=p]. A drawing therefore runs pdflatex confined by
   the operating system to reading its own installation and the drawing's
   working directory, and to writing only there: macOS's Seatbelt through
   [sandbox-exec], or Bubblewrap on Linux. *)
type confinement =
  | Seatbelt of string  (** The [sandbox-exec] program. *)
  | Bubblewrap of string  (** The [bwrap] program. *)

let seatbelt = "/usr/bin/sandbox-exec"

let confinement () =
  if Sys.file_exists seatbelt then Some (Seatbelt seatbelt)
  else Option.map (fun program -> Bubblewrap program) (find_on_path "bwrap")

let unconfined = "neither sandbox-exec (macOS) nor bwrap (Bubblewrap, on Linux) is available to confine TeX's file reads"

let max_output = 131_072

let max_svg = 16 * 1024 * 1024

let read_bounded ~limit path =
  In_channel.with_open_bin path (fun channel ->
      let contents = Buffer.create 4096 and bytes = Bytes.create 8192 in
      let rec copy () =
        let count = input channel bytes 0 (Bytes.length bytes) in
        if count > limit - Buffer.length contents then Publication_error.fail "TikZ drawing exceeds its file size limit";
        if count > 0 then (Buffer.add_subbytes contents bytes 0 count; copy ()) in
      copy ();
      Buffer.contents contents)

let write path contents = Out_channel.with_open_bin path (fun channel -> output_string channel contents)

let default_cache () = User_cache.directory "tikz"

(* Drawings are inlined in pages as they stand, so whoever can write the
   cache can write the pages: a cache that is not private is a fault of the
   environment, reported as a drawing that could not be made. *)
let private_cache = User_cache.private_directory ~what:"the TikZ cache"

let ready () =
  match List.filter (fun program -> not (on_path program)) ["pdflatex"; "kpsewhich"; "pdftocairo"] with
  | [program] -> Error (program ^ " is not on the PATH")
  | [first; second] -> Error (first ^ " and " ^ second ^ " are not on the PATH")
  | _ :: _ -> Error "none of pdflatex, kpsewhich and pdftocairo is on the PATH"
  | [] when Option.is_none (confinement ()) -> Error unconfined
  | [] ->
      match default_cache () with
      | None -> Error "neither XDG_CACHE_HOME nor HOME names a cache directory for TikZ drawings"
      | Some cache ->
          match private_cache cache with
          | result -> Result.map (fun () -> cache) result
          | exception Unix.Unix_error (error, _, _) ->
              Error (Printf.sprintf "%s: the TikZ cache cannot be made: %s" cache (Unix.error_message error))

(* Most theories never spell the word, so a theory is lexed only when it
   does; contiguous documentation lines are one block, as a theory reads
   them. A theory that does not lex has no pictures here: checking reports
   it. *)
let pictured source =
  Option.is_some (Graded.Text.find (Graded.Source.text source) "tikz")
  && match Graded.Lexer.scan_theory (Graded.Source.whole source) with
  | exception Graded.Lexer.Error _ -> false
  | tokens ->
      let found = ref false and lines = ref [] in
      let close () =
        if !lines <> [] then begin
          if not !found && Graded.Documentation.tikz_pictures (Graded.Documentation.block (List.rev !lines)) <> []
          then found := true;
          lines := []
        end in
      Array.iter (fun (token : Graded.Lexer.token) ->
          if Graded.Lexer.is_documentation token.kind then lines := token :: !lines else close ()) tokens;
      close ();
      !found

type failure = { message : string; line : int option }

let failure message = {message; line = None}

(* The lines of the document before the picture's first. *)
let preamble_lines = List.length (String.split_on_char '\n' preamble) - 1

let tex_error log =
  let lines = String.split_on_char '\n' log in
  (* TeX names where it stopped as [l.N] and the text of line N up to there,
     N counting the whole document, preamble and all. *)
  let place error context =
    let context = String.trim context in
    let number, text = match String.index_opt context ' ' with
      | Some space -> String.sub context 2 (space - 2), String.trim (String.sub context space (String.length context - space))
      | None -> String.sub context 2 (String.length context - 2), "" in
    let message = if text = "" then error else error ^ " (" ^ text ^ ")" in
    match int_of_string_opt number with
    | Some line when line > preamble_lines -> {message; line = Some (line - preamble_lines)}
    | Some _ -> failure (error ^ " (in the preamble)")
    | None -> failure (error ^ " (" ^ context ^ ")") in
  let rec find = function
    | line :: rest when String.starts_with ~prefix:"!" line ->
        let error = String.trim line in
        (match List.find_opt (fun line -> String.starts_with ~prefix:"l." line) rest with
         | Some context -> place error context
         | None -> failure error)
    | _ :: rest -> find rest
    | [] -> failure "TeX failed without reporting an error" in
  find lines

(* The files of the packages the preamble loads that say which version of
   each TeX has: a package manager updates them without changing what
   pdflatex says of its own version. *)
let packages = ["pgf.revision.tex"; "tikz-cd.sty"; "amsmath.sty"; "amssymb.sty"; "standalone.cls"; "xcolor.sty"]

(* What a drawing needs of the TeX toolchain: [key], what the two programs
   say of their versions and the digests of the package files TeX finds, on
   which a drawing depends as much as on its document; and [installation],
   the existing directories of TeX's trees and configuration that kpathsea
   searches, which alone of the file system a confined TeX may read besides
   the system's own libraries and programs. *)
type toolchain = {key : string; installation : string list}

(* Asked once a process, when first needed, within a bound of their own, so
   that a drawing's time is its own. A toolchain that could not be asked is
   remembered as the reason it could not, so that each later drawing fails at
   once rather than asking again of a half-installed TeX. *)
let versions : (toolchain, string) result option Atomic.t = Atomic.make None

let version_timeout = 30.

(* Each existing absolute directory of a kpathsea path list, as given and as
   its real path: the sandbox sees a link's target. The root, which would
   open the whole file system, is never one. *)
let directories listing =
  List.concat_map (fun entry ->
      let entry = String.trim entry in
      if entry = "" || Filename.is_relative entry then []
      else match Unix.realpath entry with
        | real -> [entry; real]
        | exception Unix.Unix_error _ -> [])
    (String.split_on_char ':' listing)
  |> List.filter (fun directory -> directory <> "/")
  |> List.sort_uniq String.compare

let ask () =
  let limit = Graded_host.Process_run.elapsed (Deadline.after version_timeout) in
  let run program arguments = Graded_host.Process_run.run ~max_output ~limit
      ~description:program ~program ~arguments () in
  let version program argument =
    let (answer : Graded_host.Process_run.result) = run program [argument] in
    if answer.status <> Unix.WEXITED 0 then
      Publication_error.fail (Printf.sprintf "%s %s failed: %s" program argument (String.trim answer.output))
    else String.trim answer.output in
  let found = run "kpsewhich" packages in
  let files = List.filter (( <> ) "") (String.split_on_char '\n' found.output) in
  if found.status <> Unix.WEXITED 0 || List.length files <> List.length packages then
    Publication_error.fail ("kpsewhich could not find every package TikZ pictures use: " ^ String.concat ", " packages);
  let digests = List.map2 (fun name file ->
      name ^ " " ^ Digest.to_hex (Digest.string (read_bounded ~limit:max_svg (String.trim file)))) packages files in
  let key = String.concat "\n" (version "pdflatex" "--version" :: version "pdftocairo" "-v" :: digests) in
  (* Every tree TeX reads inputs, fonts and formats from, and the
     directories its configuration files may lie in. *)
  let trees = run "kpsewhich" ["-expand-path=$TEXMF:$TEXMFCNF"] in
  if trees.status <> Unix.WEXITED 0 then
    Publication_error.fail ("kpsewhich could not name TeX's trees: " ^ String.trim trees.output);
  {key; installation = directories trees.output}

let toolchain () =
  match Atomic.get versions with
  | Some (Ok answer) -> answer
  | Some (Error reason) -> Publication_error.fail reason
  | None ->
      let answer = match ask () with
        | answer -> Ok answer
        | exception (Publication_error.Failed reason | Graded_host.Process_run.Error reason) -> Error reason in
      Atomic.set versions (Some answer);
      match answer with Ok answer -> answer | Error reason -> Publication_error.fail reason

(* A Seatbelt string literal. *)
let quoted path =
  let buffer = Buffer.create (String.length path + 2) in
  Buffer.add_char buffer '"';
  String.iter (function
      | '"' | '\\' as character -> Buffer.add_char buffer '\\'; Buffer.add_char buffer character
      | character -> Buffer.add_char buffer character) path;
  Buffer.add_char buffer '"';
  Buffer.contents buffer

(* The program and arguments that run [engine] with [arguments] confined to
   reading the system's libraries and programs, the TeX [installation] and
   [readable], and to reading and writing [job]. Nothing else of the file
   system, the user's home directory above all, can be read; a file's
   metadata can be, so TeX may learn that a path exists but not what it
   holds. The network is closed. *)
let confined confinement ~installation ~readable ~job engine arguments =
  match confinement with
  | Seatbelt program ->
      let subpaths paths = String.concat " " (List.map (fun path -> "(subpath " ^ quoted path ^ ")") paths) in
      let profile = String.concat "\n" [
          "(version 1)";
          "(allow default)";
          "(deny network*)";
          "(deny file-read* file-write*)";
          "(allow file-read-metadata)";
          (* The dynamic loader reads the root, its shared cache, and the
             libraries a program links, wherever they are installed. *)
          "(allow file-read* (literal \"/\") " ^ subpaths ["/System"; "/usr/lib"; "/usr/bin"; "/usr/share"; "/bin";
                                                            "/private/var/db/dyld"; "/dev"]
          ^ " (regex #\"\\.dylib$\"))";
          "(allow file-read* " ^ subpaths (installation @ readable) ^ ")";
          "(allow file-read* file-write* " ^ subpaths [job] ^ ")";
          "(allow file-write* (literal \"/dev/null\"))"] in
      program, ["-p"; profile; engine] @ arguments
  | Bubblewrap program ->
      let bind option paths = List.concat_map (fun path -> [option; path; path]) paths in
      program,
      ["--unshare-all"; "--die-with-parent"; "--new-session"]
      @ bind "--ro-bind-try" ["/usr"; "/bin"; "/sbin"; "/lib"; "/lib32"; "/lib64"; "/etc/ld.so.cache"; "/etc/ld.so.conf";
                              "/etc/ld.so.conf.d"]
      @ ["--dev"; "/dev"; "--tmpfs"; "/tmp"]
      @ bind "--ro-bind-try" (installation @ readable)
      @ bind "--bind" [job]
      @ ["--chdir"; job; "--"; engine] @ arguments

let draw ?(timeout = 30.) ~cache picture =
  if not (Float.is_finite timeout) || timeout <= 0. then invalid_arg "TikZ timeout must be positive and finite";
  try
  let document = preamble ^ picture ^ "\n\\end{document}\n" in
  match private_cache cache with
  | Error reason -> Error (failure reason)
  | Ok () ->
  (* A new TeX or Poppler may draw the same document differently. *)
  let toolchain = toolchain () in
  let key = Digest.to_hex (Digest.string (toolchain.key ^ "\n" ^ document)) in
  let cached = Filename.concat cache (key ^ ".svg") in
  if Sys.file_exists cached then begin
    (* Zero times mean now: this drawing is in use, whatever its age. *)
    (try Unix.utimes cached 0. 0. with Unix.Unix_error _ -> ());
    Ok (read_bounded ~limit:max_svg cached)
  end
  else begin
    let directory = Filename.temp_dir ~temp_dir:cache "graded-tikz-" "" |> Unix.realpath in
    Fun.protect ~finally:(fun () -> Graded_host.File_tree.remove directory) (fun () ->
        write (Filename.concat directory "picture.tex") document;
        let limit = Graded_host.Process_run.elapsed (Deadline.after timeout) in
        let run ?(description = "") program arguments = Graded_host.Process_run.run ~max_output ~limit
            ~description:(if description = "" then program else description) ~program ~arguments () in
        let engine, confinement = match find_on_path "pdflatex", confinement () with
          | Some engine, Some confinement -> engine, confinement
          | None, _ -> Publication_error.fail "pdflatex is not on the PATH"
          | _, None -> Publication_error.fail unconfined in
        (* Its own directory too, where a TeX installation keeps the
           engine beside the programs it may call. *)
        let readable = List.sort_uniq String.compare
            [Filename.dirname engine; Filename.dirname (Unix.realpath engine)] in
        let program, arguments = confined confinement ~installation:toolchain.installation ~readable ~job:directory engine
            ["-interaction=nonstopmode"; "-halt-on-error"; "-no-shell-escape";
             "-output-directory"; directory; Filename.concat directory "picture.tex"] in
        let latex = run ~description:"pdflatex" program arguments in
        if latex.status <> Unix.WEXITED 0 then
          let log = Filename.concat directory "picture.log" in
          Error (tex_error (if Sys.file_exists log then read_bounded ~limit:max_output log else latex.output))
        else
          let converted = run "pdftocairo" ["-svg"; Filename.concat directory "picture.pdf"; Filename.concat directory "picture.svg"] in
          if converted.status <> Unix.WEXITED 0 then Error (failure ("pdftocairo failed: " ^ String.trim converted.output))
          else begin
          let svg = read_bounded ~limit:max_svg (Filename.concat directory "picture.svg") in
          (* Written beside the cache entry and renamed, so a reader never
             sees a partial drawing. *)
          let partial = Filename.concat directory "drawn.svg" in
          write partial svg;
          Sys.rename partial cached;
          Ok svg
        end)
  end
  with
  | Graded_host.Process_run.Error message | Publication_error.Failed message | Sys_error message -> Error (failure message)
  | Unix.Unix_error (error, operation, _) -> Error (failure (operation ^ ": " ^ Unix.error_message error))

let drawer ?jobs () =
  let bounded = match jobs with
    | None -> Fun.id
    | Some jobs when jobs < 1 -> invalid_arg "Tikz.drawer: jobs must be positive"
    | Some jobs ->
        let slots = Semaphore.Counting.make jobs in
        fun draw picture ->
          Semaphore.Counting.acquire slots;
          Fun.protect ~finally:(fun () -> Semaphore.Counting.release slots) (fun () -> draw picture) in
  match ready () with
  | Error reason -> fun _ -> Error (failure reason)
  | Ok cache -> bounded (fun picture -> draw ~cache picture)

(* The number before [pt] in [name="…pt"] on the root element. *)
let size svg =
  let header = match Graded.Text.find svg "<svg" with
    | Some start -> (match String.index_from_opt svg start '>' with
        | Some stop -> String.sub svg start (stop - start)
        | None -> "")
    | None -> "" in
  let dimension name =
    match Graded.Text.find header (" " ^ name ^ "=\"") with
    | None -> None
    | Some start ->
        let start = start + String.length name + 3 in
        Option.bind (String.index_from_opt header start '"') (fun stop ->
            let value = String.sub header start (stop - start) in
            let number = if String.ends_with ~suffix:"pt" value then String.sub value 0 (String.length value - 2) else value in
            Option.map (fun points -> points *. 4. /. 3.) (float_of_string_opt number)) in
  match dimension "width", dimension "height" with
  | Some width, Some height -> Some (width, height)
  | _ -> None

let retention_seconds = 30. *. 24. *. 60. *. 60.

let forget_unused ~cache =
  match private_cache cache with
  | Error _ -> ()
  | Ok () ->
      let oldest = Unix.gettimeofday () -. retention_seconds in
      Array.iter (fun name ->
          let entry = Filename.concat cache name in
          if Filename.check_suffix name ".svg" || String.starts_with ~prefix:"graded-tikz-" name then
            try if (Unix.lstat entry).st_mtime < oldest then Graded_host.File_tree.remove entry
            with Sys_error _ | Unix.Unix_error _ -> ()) (Sys.readdir cache)
