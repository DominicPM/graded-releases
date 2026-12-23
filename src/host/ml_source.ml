(** Source maps distinguish copied bytes from synthetic expansions. *)
open Graded

type segment = { first : int; last : int; origin : Source.range; exact : bool }

type builder = { buffer : Buffer.t; mutable segments : segment list }

type t = { source : Source.t; segments : segment list }

let create () = {buffer = Buffer.create 4096; segments = []}

(* The OCaml generated for one theory's embedded blocks, in bytes. *)
let max_generated_bytes = 16 * 1024 * 1024

let generated builder text =
  if Buffer.length builder.buffer > max_generated_bytes - String.length text then
    Refusal.refuse (Printf.sprintf "generated OCaml source exceeds %d MiB" (max_generated_bytes / 1024 / 1024));
  Buffer.add_string builder.buffer text

let append builder origin exact text =
  let first = Buffer.length builder.buffer in
  generated builder text;
  let last = Buffer.length builder.buffer in
  builder.segments <- {first; last; origin; exact} :: builder.segments

let fragment builder origin = append builder origin true (Source.slice origin)

let expansion builder ~origin text = append builder origin false text

let finish builder ~uri =
  {source = Source.make ~uri ~version:0 (Buffer.contents builder.buffer); segments = List.rev builder.segments}

let text map = Source.text map.source

(** Map a compiler interval, given as one-based lines and byte columns, to
    the construct containing its start, and whether the mapping is exact.
    Copied bytes map exactly when the whole interval lies in one fragment;
    otherwise to the construct as a whole. *)
let located map (line, first) (last_line, last) =
  try
    let at line column = Source.offset map.source {line = line - 1; character = 0} + column in
    let first = at line first and last = at last_line last in
    let segment = List.find_opt (fun segment -> segment.first <= first && first < segment.last) map.segments in
    Option.map (fun segment ->
        if segment.exact && first <= last && last <= segment.last then
          try Source.range segment.origin.source (segment.origin.start + first - segment.first)
                (segment.origin.start + last - segment.first), true
          with Invalid_argument _ -> segment.origin, false
        else segment.origin, false) segment
  with Invalid_argument _ -> None

let location map first last = Option.map fst (located map first last)

(** A compiler location header: its file, interval, and the text before and
    after it on the same line. *)
type header = { file : string; first : int * int; last : int * int; indentation : string; rest : string }

(** Recognise [File "x.ml", line 3, characters 6-21:] and the multi-line
    [File "x.ml", lines 3-4, characters 6-21:], possibly indented and followed
    by explanation text, as in signature mismatch footnotes. *)
let header line =
  let start = ref 0 in
  while !start < String.length line && (line.[!start] = ' ' || line.[!start] = '\t') do incr start done;
  let indentation = String.sub line 0 !start in
  let body = String.sub line !start (String.length line - !start) in
  let finish file first last consumed =
    Some {file; first; last; indentation; rest = String.sub body consumed (String.length body - consumed)} in
  let attempt format build = try Scanf.sscanf body format build
    with Scanf.Scan_failure _ | End_of_file | Failure _ | Invalid_argument _ -> None in
  match attempt "File %S, lines %d-%d, characters %d-%d:%n"
          (fun file line last_line first last consumed -> finish file (line, first) (last_line, last) consumed) with
  | Some _ as header -> header
  | None -> attempt "File %S, line %d, characters %d-%d:%n"
              (fun file line first last consumed -> finish file (line, first) (line, last) consumed)

let diagnostic map ~fallback output =
  let lines = String.split_on_char '\n' (String.trim output) in
  let own line = match header line with
    | Some header when header.file = Source.uri map.source -> Some header
    | Some _ | None -> None in
  let mapped header = location map header.first header.last in
  (* A footnote's explanation follows its header, or the next, deeper line. *)
  let explanation found following = match String.trim found.rest, following with
    | "", next :: _ when header next = None
                        && String.length next - String.length (String.trim next) > String.length found.indentation ->
        String.trim next
    | text, _ -> text in
  let rec locate = function
    | [] -> []
    | line :: following -> match own line with
      | Some header ->
          (match mapped header with
           | Some range -> (range, explanation header following) :: locate following
           | None -> locate following)
      | None -> locate following in
  let located = locate lines in
  let primary, related = match located with
    | (first, _) :: rest -> first, rest
    | [] -> fallback, [] in
  let rewrite line = match own line with
    | None -> line
    | Some header ->
        let range = Option.value ~default:fallback (mapped header) in
        let start = Source.position range.source range.start and stop = Source.position range.source range.stop in
        Printf.sprintf "%s%s:%d:%d-%d:%d:%s" header.indentation (Source.uri range.source)
          (start.line + 1) (start.character + 1) (stop.line + 1) (stop.character + 1) header.rest in
  (* The first header is the primary location itself; the rest stay in the text. *)
  let body = match lines with
    | first :: rest when own first <> None -> rest
    | lines -> lines in
  let related = List.map (fun (range, explanation) ->
      Diagnostic.{range; message = if explanation = "" then "related OCaml location" else explanation}) related in
  let message = String.concat "\n" (List.map rewrite body) |> String.trim in
  let diagnostic = Diagnostic.error ~code:Diagnostic.Extension_compile ~phase:Diagnostic.Extension primary message in
  {diagnostic with related}

(* A warning report is its location header, unindented, and the lines up to
   the next such header: [Warning N [name]: text], possibly continued. *)
let warnings map output =
  let reports = List.fold_left (fun reports line ->
      match header line, reports with
      | Some found, _ when found.indentation = "" && found.rest = "" -> (found, []) :: reports
      | _, (found, lines) :: rest -> (found, line :: lines) :: rest
      | _, [] -> reports) [] (String.split_on_char '\n' output) |> List.rev in
  List.filter_map (fun (found, lines) ->
      let text = String.trim (String.concat "\n" (List.rev lines)) in
      match Scanf.sscanf_opt text "Warning %d [%[^]]]: %n" (fun number name consumed -> number, name, consumed) with
      | Some (number, name, consumed) when found.file = Source.uri map.source ->
          (* Only the author's own text is reported: a warning about generated
             code is the driver's concern, not theirs. *)
          (match located map found.first found.last with
           | Some (range, true) ->
               let explanation = String.sub text consumed (String.length text - consumed) in
               let explanation = if String.ends_with ~suffix:"." explanation && not (String.contains explanation '\n')
                 then String.sub explanation 0 (String.length explanation - 1) else explanation in
               Some (Diagnostic.warning ~code:Diagnostic.Extension_warning ~phase:Diagnostic.Extension range
                       (Printf.sprintf "%s (OCaml warning %d, %s)" explanation number name))
           | Some (_, false) | None -> None)
      | _ -> None) reports
