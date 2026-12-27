[@@@warning "+4"]

type limits = { warn : float; strong : float; theory : float; many : int }

let default_limits = {warn = 5.; strong = 30.; theory = 60.; many = 5}

let limits_of ~lookup =
  let number name default = match Option.bind (lookup name) float_of_string_opt with
    | Some seconds when Float.is_finite seconds && seconds > 0. -> seconds
    | Some _ | None -> default in
  let count name default = match Option.bind (lookup name) int_of_string_opt with
    | Some count when count > 0 -> count
    | Some _ | None -> default in
  let warn = number "GRADED_SLOW_PROOF_WARN_SECONDS" default_limits.warn in
  {warn; strong = Float.max warn (number "GRADED_SLOW_PROOF_STRONG_SECONDS" default_limits.strong);
   theory = number "GRADED_SLOW_THEORY_SECONDS" default_limits.theory;
   many = count "GRADED_SLOW_THEORY_DECLARATIONS" default_limits.many}

let limits () = limits_of ~lookup:Sys.getenv_opt

type kind = Heading of Theory_syntax.section_level * string | Other

type command = { kind : kind; range : Source.range; seconds : float; calls : Proof_method.timed_calls; methods : string list }

let no_calls = {Proof_method.slowest = []; seconds = 0.; count = 0}

let commands (document : Theory_syntax.t) (results : Theory_document.result list) =
  (* Commands after the last result were not checked, and have none. *)
  let rec pair commands results = match commands, results with
    | (command : Theory_syntax.command) :: commands, (result : Theory_document.result) :: results ->
        let seconds, calls, methods = match result.timing with
          | Some {seconds; calls; methods} -> seconds, calls, methods
          | None -> 0., no_calls, [] in
        let kind = match command.node with
          | Heading (level, title) -> Heading (level, title)
          | Declaration _ | Scope _ | Import _ | Lemma _ | Notepad _ | Lemmas _ | Locale _ | Context _ | Bundle _
          | Interpretation _ | Specification _ | Instance _ | Quotient _ | Proved_deriving _ | Recursive_function _
          | Corecursive_function _ | ML _ | Method _ | Macro _ -> Other in
        {kind; range = command.range; seconds; calls; methods} :: pair commands results
    | [], _ | _, [] -> [] in
  pair document.commands results

type severity = Slow | Very_slow

type advice =
  | Closing_call of { call : Proof_method.timed_call; share : float }
  | Spread of { slowest : Proof_method.timed_call; share : float; calls : int }
  | Outside_methods of { methods : float }

let advice_code = function
  | Closing_call _ -> "closing_call"
  | Spread _ -> "spread"
  | Outside_methods _ -> "outside_methods"

type declaration = {
  range : Source.range; line : int; heading : string; seconds : float; share : float; severity : severity; advice : advice;
  methods : string list;
}

type section = { title : string; first_line : int; last_line : int; seconds : float }

type theory = { slow : int; sections : section list; headed : bool }

type report = { total : float; declarations : declaration list; theory : theory option }

(* One call at least this share of a declaration's time is its closing call;
   method calls under the second share leave most of the time elsewhere. *)
let dominant_share = 0.7
let method_share = 0.3

let first_line_of (range : Source.range) =
  let text = Source.text range.source in
  let stop = ref range.start in
  while !stop < range.stop && text.[!stop] <> '\n' && text.[!stop] <> '\r' do incr stop done;
  !stop

let line_number (source : Source.t) offset = (Source.position source offset).line + 1

let heading_of (range : Source.range) =
  Text.truncate ~bytes:100 (String.trim (String.sub (Source.text range.source) range.start (first_line_of range - range.start)))

let advise (command : command) =
  let calls = command.calls in
  let share seconds = if command.seconds > 0. then seconds /. command.seconds else 0. in
  match calls.slowest with
  | slowest :: _ when share slowest.seconds >= dominant_share ->
      Closing_call {call = slowest; share = share slowest.seconds}
  | slowest :: _ when share calls.seconds >= method_share ->
      Spread {slowest; share = share slowest.seconds; calls = calls.count}
  | [] | _ :: _ -> Outside_methods {methods = calls.seconds}

(* The headings at the coarsest level the theory uses are the boundaries of
   its sections. *)
let sections (commands : command list) =
  let level_rank = function
    | Theory_syntax.Section -> 0 | Subsection -> 1 | Subsubsection -> 2 in
  let headed = List.filter_map (fun (command : command) -> match command.kind with
      | Heading (level, _) -> Some (level_rank level)
      | Other -> None) commands in
  match headed with
  | [] -> false, []
  | ranks ->
      let coarsest = List.fold_left Int.min max_int ranks in
      let source = match commands with command :: _ -> command.range.source | [] -> invalid_arg "sections: no commands" in
      let last_line = line_number source (String.length (Source.text source)) in
      (* A theory's sections, each as its title, first line and seconds so far,
         newest first. *)
      let opened = List.fold_left (fun sections (command : command) ->
          match command.kind, sections with
          | Heading (level, title), _ when level_rank level = coarsest ->
              (title, line_number source command.range.start, ref command.seconds) :: sections
          | (Heading _ | Other), (_, _, seconds) :: _ -> seconds := !seconds +. command.seconds; sections
          | (Heading _ | Other), [] ->
              ["(before the first heading)", 1, ref command.seconds]) [] commands in
      let ordered = List.rev opened in
      let rec close = function
        | (title, first_line, seconds) :: ((_, next, _) :: _ as rest) ->
            {title; first_line; last_line = Int.max first_line (next - 1); seconds = !seconds} :: close rest
        | [title, first_line, seconds] -> [{title; first_line; last_line = Int.max first_line last_line; seconds = !seconds}]
        | [] -> [] in
      true, List.filter (fun section -> section.seconds > 0.) (close ordered)

let analyse (limits : limits) (commands : command list) =
  let total = List.fold_left (fun total (command : command) -> total +. command.seconds) 0. commands in
  let slow = List.filter (fun (command : command) -> command.kind = Other && command.seconds >= limits.warn) commands in
  let declarations = List.map (fun (command : command) ->
      {range = command.range; line = line_number command.range.source command.range.start;
       heading = heading_of command.range; seconds = command.seconds;
       share = (if total > 0. then command.seconds /. total else 0.);
       severity = (if command.seconds >= limits.strong then Very_slow else Slow);
       advice = advise command; methods = command.methods}) slow
    |> List.stable_sort (fun (first : declaration) second -> Float.compare second.seconds first.seconds) in
  let theory =
    if total >= limits.theory || List.length slow >= limits.many then (
      let headed, sections = sections commands in
      Some {slow = List.length slow; sections; headed})
    else None in
  {total; declarations; theory}

let of_checked ?(limits = limits ()) (checked : Theory_document.checked) =
  analyse limits (commands checked.document checked.results)

let of_prefix ?(limits = limits ()) (prefix : Theory_document.prefix) =
  analyse limits (commands prefix.document prefix.results)

let call_line (call : Proof_method.timed_call) = line_number call.range.source call.range.start

(* Seconds as a reader wants them: tenths below a minute, whole above. *)
let seconds_text seconds = if seconds < 100. then Printf.sprintf "%.1f s" seconds else Printf.sprintf "%.0f s" seconds

let percent share = Printf.sprintf "%.0f%%" (100. *. share)

let budget_note (call : Proof_method.timed_call) =
  if call.budget > 0 && 2 * call.steps >= call.budget then
    Printf.sprintf " It used %d of the %d search steps the theory is allowed (%s); a larger goal would exhaust them and fail \
                    with proof.resource, which raising the limit does not repair."
      call.steps call.budget (percent (float_of_int call.steps /. float_of_int call.budget))
  else ""

let trace_note = " To see where the search goes, repeat that step in graded_experiment with trace: true; docs/profiling.md \
                  explains the report."

(* What the declaration's proofs used, as a sentence: the methods called,
   then the engines entered. *)
let used_note names =
  let engines = List.map Mechanism_usage.engine_name Mechanism_usage.engines in
  let entered, called = List.partition (fun name -> List.mem name engines) names in
  let listed names = String.concat ", " (List.map (fun name -> "`" ^ name ^ "`") names) in
  match called, entered with
  | [], [] -> ""
  | called, [] -> Printf.sprintf " Its proofs called %s." (listed called)
  | [], entered -> Printf.sprintf " Its proofs entered the engines %s." (listed entered)
  | called, entered -> Printf.sprintf " Its proofs called %s, which entered the engines %s." (listed called) (listed entered)

let declaration_message (report : report) (declaration : declaration) =
  let head = Printf.sprintf "Checking this declaration took %s, %s of the theory's %s.%s"
      (seconds_text declaration.seconds) (percent declaration.share) (seconds_text report.total)
      (used_note declaration.methods) in
  match declaration.advice with
  | Closing_call {call; share} ->
      Printf.sprintf "%s %s of it (%s) was one `%s` at line %d.%s Split the goal around it with `consider`, `obtain` or \
                      `have`, so that each step searches a small space; cite only the facts a step needs instead of \
                      leaving the method to search; or prove helper lemmas and cite them.%s"
        head (seconds_text call.seconds) (percent share) call.name (call_line call) (budget_note call) trace_note
  | Spread {slowest; share; calls} ->
      Printf.sprintf "%s The time is spread over %d method calls; the slowest, `%s` at line %d, took %s (%s).%s \
                      Extract the slowest steps into helper lemmas, each checked on its own, and shorten the proof \
                      to the structure that remains.%s"
        head calls slowest.name (call_line slowest) (seconds_text slowest.seconds) (percent share) (budget_note slowest)
        trace_note
  | Outside_methods {methods} ->
      Printf.sprintf "%s Only %s of it ran in proof methods, so the rest went into reading the statement, a \
                      definition's package or reconstructing proofs. Look for a very large statement, many local \
                      facts, or a datatype, function or specification package, and split the declaration into smaller \
                      ones that each state less."
        head (seconds_text methods)

let section_text (section : section) =
  Printf.sprintf "%s (lines %d-%d, %s)" section.title section.first_line section.last_line (seconds_text section.seconds)

let listed_sections = 12

let theory_message (limits : limits) (report : report) (theory : theory) =
  let reason =
    if report.total >= limits.theory && theory.slow >= limits.many then
      Printf.sprintf "%s to check, %d declarations of them at least %s each" (seconds_text report.total) theory.slow
        (seconds_text limits.warn)
    else if report.total >= limits.theory then Printf.sprintf "%s to check" (seconds_text report.total)
    else Printf.sprintf "%s to check, with %d declarations of at least %s each" (seconds_text report.total) theory.slow
        (seconds_text limits.warn) in
  let split =
    if not theory.headed then
      "It has no section headings. Group its declarations by subject under `section` headings, then move each group \
       into its own theory in a subject directory with an umbrella theory, so that importers recheck only what they use."
    else
      let largest = List.filteri (fun index _ -> index < listed_sections)
          (List.stable_sort (fun (first : section) second -> Float.compare second.seconds first.seconds) theory.sections) in
      let in_order = List.stable_sort (fun (first : section) second -> Int.compare first.first_line second.first_line) largest in
      Printf.sprintf "Split it along its sections into theories of a subject directory with an umbrella theory, so that \
                      importers recheck only what they use. Sections by time: %s%s."
        (String.concat "; " (List.map section_text in_order))
        (if List.length theory.sections > listed_sections then "; others take less" else "") in
  Printf.sprintf "This theory takes %s. %s Repair the slowest declarations first; each carries its own hint." reason split

let first_line_range (source : Source.t) =
  let whole = Source.whole source in
  Source.range source 0 (first_line_of whole)

let diagnostics ?(limits = limits ()) (source : Source.t) (report : report) =
  let declarations = List.map (fun (declaration : declaration) ->
      let range = Source.range declaration.range.source declaration.range.start (first_line_of declaration.range) in
      let related = match declaration.advice with
        | Closing_call {call; _} -> [{Diagnostic.range = call.range; message = "the slowest method call"}]
        | Spread {slowest; _} -> [{Diagnostic.range = slowest.range; message = "the slowest method call"}]
        | Outside_methods _ -> [] in
      let severity = match declaration.severity with Slow -> Diagnostic.Information | Very_slow -> Diagnostic.Warning in
      declaration.range.start,
      {(Diagnostic.warning ~code:Diagnostic.Performance_slow_proof ~phase:Diagnostic.Declaration range
          (declaration_message report declaration)) with severity; related}) report.declarations in
  let theory = match report.theory with
    | None -> []
    | Some theory ->
        let severity = if report.total >= limits.theory then Diagnostic.Warning else Diagnostic.Information in
        [0, {(Diagnostic.warning ~code:Diagnostic.Performance_slow_theory ~phase:Diagnostic.Declaration
                (first_line_range source) (theory_message limits report theory)) with severity}] in
  List.map snd (List.stable_sort (fun (first, _) (second, _) -> Int.compare first second) (theory @ declarations))
