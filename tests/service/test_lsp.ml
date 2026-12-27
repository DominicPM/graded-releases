(** The editor protocol cannot publish stale or unproved results. *)
open Graded
open Graded_editor
open Graded_wire.Json
open Check

let encode json = Graded_wire.Json.encode json

(* The editor protocol's schema, which the extension's tests read too: the
   checking states and the shapes of the payloads beside the language server
   protocol's own. *)
let schema = parse (In_channel.with_open_bin "../editors/vscode/media/protocol.json" In_channel.input_all)

(* Why [value] does not have the shape [shape] gives, each problem naming
   where it was found; empty if it does. The schema uses type, enum,
   properties, required, additionalProperties, items, anyOf and $ref. *)
let rec problems shape value at =
  let here = if at = "" then "the payload" else at in
  match member_opt "$ref" shape, member_opt "anyOf" shape, member_opt "enum" shape with
  | Some (String reference), _, _ ->
      let prefix = "#/definitions/" in
      let name = String.sub reference (String.length prefix) (String.length reference - String.length prefix) in
      problems (member name (member "definitions" schema)) value at
  | _, Some (Array options), _ ->
      if List.exists (fun option -> problems option value at = []) options then []
      else [here ^ " has none of its permitted shapes"]
  | _, _, Some (Array values) when not (List.mem value values) ->
      [Printf.sprintf "%s is %s, not one of %s" here (encode value) (String.concat ", " (List.map encode values))]
  | _ ->
      let kind = match value with
        | Null -> "null" | Bool _ -> "boolean" | String _ -> "string" | Array _ -> "array" | Object _ -> "object"
        | Number digits -> if String.exists (fun c -> c = '.' || c = 'e' || c = 'E') digits then "number" else "integer" in
      match member_opt "type" shape, value with
      | Some (String expected), _ when expected <> kind -> [Printf.sprintf "%s is a %s, not a %s" here kind expected]
      | _, Array items ->
          (match member_opt "items" shape with
           | Some item -> List.concat (List.mapi (fun index value -> problems item value (Printf.sprintf "%s[%d]" at index)) items)
           | None -> [])
      | _, Object fields ->
          (match member_opt "properties" shape with
           | Some (Object properties) ->
               let required = Option.fold ~none:[] ~some:(elements as_string) (member_opt "required" shape) in
               let missing = List.filter_map (fun name ->
                   if List.mem_assoc name fields then None else Some (Printf.sprintf "%s.%s is missing" at name)) required in
               let open_ended = member_opt "additionalProperties" shape = Some (Bool true) in
               let checked = List.concat_map (fun (name, value) -> match List.assoc_opt name properties with
                   | Some property -> problems property value (at ^ "." ^ name)
                   | None when open_ended -> []
                   | None -> [Printf.sprintf "%s.%s is not in the protocol" at name]) fields in
               missing @ checked
           | _ -> [])
      | _ -> []

(* The notifications and results the schema describes that a session here
   has sent, every one of them checked against its shape. *)
let described = Hashtbl.create 8

let conform method_ payload =
  let shape = match member_opt method_ (member "notifications" schema) with
    | Some shape -> Some shape
    | None -> member_opt method_ (member "results" schema) in
  Option.iter (fun shape ->
      Hashtbl.replace described method_ ();
      match problems shape payload "" with
      | [] -> ()
      | found -> check (Printf.sprintf "a %s payload has the protocol's shape: %s" method_ (String.concat "; " found)) false) shape

(* [messages], each notification and the result answering [request] checked
   against the schema. *)
let conforming ?request messages =
  List.iter (function
      | Object fields ->
          (match List.assoc_opt "method" fields, List.assoc_opt "params" fields, List.assoc_opt "id" fields with
           | Some (String method_), Some params, None -> conform method_ params
           | _, _, id ->
               match request, List.assoc_opt "result" fields with
               | Some (asked, method_), Some result when id = Some asked -> conform method_ result
               | _ -> ())
      | _ -> ()) messages;
  messages

(* The session, every message it sends checked against the protocol's schema. *)
module Lsp_session = struct
  include Lsp_session

  (* A request's identifier and method; a test may send what is no request. *)
  let request_of = function
    | Object fields ->
        (match List.assoc_opt "id" fields, List.assoc_opt "method" fields with
         | Some id, Some (String method_) -> Some (id, method_)
         | _ -> None)
    | _ -> None

  let receive ?cancelled state message =
    let state, messages = receive ?cancelled state message in
    state, conforming ?request:(request_of message) messages

  let deferred state message =
    Option.map (fun (state, compute) ->
        state, fun ~cancelled -> conforming ?request:(request_of message) (compute ~cancelled)) (deferred state message)

  let dropped state uri = let state, messages = dropped state uri in state, conforming messages
  let next state = let state, job, messages = next state in state, job, conforming messages
  let progress state job reached = conforming (progress state job reached)
  let importing state job loading = let state, messages = importing state job loading in state, conforming messages
  let finish state outcome = let state, messages = finish state outcome in state, conforming messages
  let adopt state survey = let state, messages = adopt state survey in state, conforming messages
  let next_background state = let state, background, messages = next_background state in state, background, conforming messages
  let finish_background state outcome = let state, messages = finish_background state outcome in state, conforming messages
end

let bootstrap = Bootstrap.create ()

let base = Foundation.create bootstrap

let uri = "file:///theories/Example.grd"

(* The language server the build places beside the tests. *)
let lsp = built "../bin/graded_lsp.exe"

let name_of_uri uri = Theory_name.of_string (Filename.chop_extension (Filename.basename uri))

(* The documents here import no prelude, so a datatype standing for any
   type gives a constructor an argument: an enumeration numbers its
   constructors by the prelude's natural numerals. *)
let initial () = Lsp_session.create ~name_of_uri base

(* A session over the synthetic prelude, for documents declaring an
   enumeration. *)
let numbered () = Lsp_session.create ~name_of_uri (Numeral_prelude.over base)

let request id method_ params = Object ["jsonrpc", String "2.0"; "id", integer id; "method", String method_; "params", params]

let notification = Lsp_json.notification

let initialize state = Lsp_session.receive state (request 0 "initialize" (Object ["capabilities", Object []])) |> fst

let open_document state text = Lsp_session.receive state (notification "textDocument/didOpen" (Object [
    "textDocument", Object ["uri", String uri; "version", integer 1; "languageId", String "graded"; "text", String text]])) |> fst

let replace state version text = Lsp_session.receive state (notification "textDocument/didChange" (Object [
    "textDocument", Object ["uri", String uri; "version", integer version];
    "contentChanges", Array [Object ["text", String text]]])) |> fst

let start state = match Lsp_session.next state with
  | state, Some job, _ -> state, job
  | _ -> failwith "expected a pending check"

let read _ : (Source.t, string) result = Error "no disk source"

let good = "theory Example where\nlemma identity: shows p ⇒ p proof fix p assume h : p show p by exact h qed\n"

let position = Object ["textDocument", Object ["uri", String uri];
    "position", Object ["line", integer 1; "character", integer 42]]

(* The Graded source a hover shows in its fenced block, before any
   documentation. *)
let signature value =
  match String.split_on_char '\n' value with
  | fence :: rest when String.starts_with ~prefix:"```" fence ->
      let closing = String.make (String.length fence - String.length "graded") '`' in
      let rec take = function
        | line :: _ when line = closing -> []
        | line :: rest -> line :: take rest
        | [] -> [] in
      String.concat "\n" (take rest)
  | _ -> value

let response state method_ params =
  match snd (Lsp_session.receive state (request 42 method_ params)) with
  | [response] -> response
  | _ -> failwith "expected one response"

(* The command states each [graded/progress] notification reports, in order. *)
let progress_states messages = List.filter_map (fun message ->
    if member "method" message <> String "graded/progress" then None
    else Some (List.map (fun command -> as_string (member "state" command))
                 (as_array (member "commands" (member "params" message))))) messages

(* Run a check, collecting its progress as the transport would send it. *)
let check_with_progress state =
  let state, job = start state in
  let reports = ref [] in
  let outcome = Lsp_session.run ~on_progress:(fun report -> reports := report :: !reports) job ~read in
  let during = List.concat_map (Lsp_session.progress state job) (List.rev !reports) in
  let state, messages = Lsp_session.finish state outcome in
  state, progress_states during, progress_states messages

let () =
  private_sockets ();
  run "LSP diagnostic details are bounded without losing the actual failure" (fun () ->
      let source = Source.make ~uri ~version:1 "lemma broken: shows p by assumption" in
      let primary = Source.range source 0 5 in
      let diagnostic = Diagnostic.error ~code:Diagnostic.Proof_failed ~phase:Diagnostic.Proof primary
          "no assumption proves the goal" in
      let mathematical = String.concat " ∧ " (List.init 12000 (fun _ -> "p")) in
      let diagnostic = {diagnostic with
        details = [Diagnostic.Goals [mathematical]];
        related = [{range = primary; message = mathematical}]} in
      let json = Lsp_json.diagnostic ~related:true diagnostic in
      let message = as_string (member "message" json) in
      check "failure reason and mathematical prefix survive"
        (String.starts_with ~prefix:"No assumption proves the goal.\nRemaining goals:\np ∧ p" message);
      check "the complete protocol message is bounded" (String.length message <= 32 * 1024);
      check "truncation is explicit" (String.ends_with ~suffix:"[diagnostic details truncated]" message);
      check "Unicode is never split" (String.is_valid_utf_8 message);
      let related = List.hd (as_array (member "relatedInformation" json)) in
      check "related explanations are bounded too"
        (String.length (as_string (member "message" related)) <= 32 * 1024);
      check_eq "source locations remain honest" ~show:encode
        (Lsp_json.range primary) (member "range" json));
  run "a goals reply has the protocol's shape and explains only what it must" (fun () ->
      let source = Source.make ~uri ~version:4 "theory A where\nlemma broken: shows p by assumption\n" in
      let diagnostic = Diagnostic.error ~code:Diagnostic.Proof_failed ~phase:Diagnostic.Proof
          (Source.range source 15 21) "no assumption proves the goal" in
      let reply ?diagnostic ?message state proof =
        Goals_reply.encode {source; generation = 7; state; diagnostic; message; proof} in
      let shape = member "graded/goals" (member "results" schema) in
      let order = List.map fst (as_object (member "properties" shape)) in
      List.iter (fun (name, json, message) ->
          check_eq (name ^ ": shape") ~show:(String.concat "; ") [] (problems shape json "");
          let fields = List.map fst (as_object json) in
          check (name ^ ": fields in the schema's order")
            (List.filter (fun field -> List.mem field fields) order = fields);
          check_eq (name ^ ": message") ~show:(Option.fold ~none:"none" ~some:Fun.id) message
            (Option.map as_string (member_opt "message" json));
          check (name ^ ": the document and its generation")
            (member "uri" json = String uri && member "version" json = integer 4 && member "generation" json = integer 7))
        ["a pending document", reply `Pending Unavailable, None;
         "a position no proof covers", reply `Checked (Selected Unobserved), Some "No proof at this position.";
         "a failure with no checked prefix", reply ~diagnostic `Failed Unavailable, None;
         "a checked part before a failure", reply ~diagnostic ~message:"This part of the theory checked; a later command failed."
           `Failed (Selected Unobserved), Some "This part of the theory checked; a later command failed."]);
  run "editor-generated terms and types stay readable for awkward kernel names" (fun () ->
      let human label text =
        check label (not (List.exists (Text.contains text) ["@c("; "@v("; "@ty("; "@tv("; "@abs("])) in
      let variable = Kernel.make_variable ("two words", Kernel.make_type_variable "%private") in
      let abstraction = Kernel.make_abstraction (variable, variable) in
      List.iter (fun mode ->
          let json = Query_result.rendered_json (Queries.displayed_term mode base variable) in
          let text = match mode with Queries.Plain -> as_string json | Annotated -> as_string (member "text" json) in
          human "plain and highlighted observations never expose explicit term serialisation" text;
          human "abstractions never expose explicit binder serialisation"
            (encode (Query_result.rendered_json (Queries.displayed_term mode base abstraction)));
          check "the difficult variable retains an intelligible identity" (contains text "two words");
          (match mode with
           | Plain -> ()
           | Annotated -> check "unreadable previews invent no semantic links" (member "spans" json = Array []));
          let goals = Query_result.goals_json (Queries.rendered_goals mode base
              [Tactics.mk_goal ~bound:World.choice ~ctx:[variable] (Syntax.make_equation (variable, variable))]) in
          human "goal conclusions and variable types are human displays" (encode goals);
          check "the variable's type is retained" (contains (encode goals) "private"))
        [Queries.Plain; Queries.Annotated];
      let prop = Kernel.make_variable ("same", Kernel.prop_type) in
      let operation = Kernel.make_variable ("same", Syntax.make_function_type (Kernel.prop_type, Kernel.prop_type)) in
      let colliding = Kernel.make_application (operation, prop) in
      let text = Query_result.rendered_json (Queries.displayed_term Plain base colliding) |> as_string in
      human "same-name variables do not force explicit serialisation" text;
      check "their distinct types remain visible" (contains text "prop" && contains text "→"));

  run "LSP hover completion goals and mismatch diagnostics share human type display" (fun () ->
      let human label text =
        check label (not (List.exists (Text.contains text) ["@c("; "@v("; "@ty("; "@tv("; "@abs("])) in
      let theory, value = Theory.run base (fun environment ->
          Environment.declare environment (fun signature ->
              let p = Kernel.make_variable ("p", Kernel.prop_type) in
              let signature, _ = Kernel.new_basic_type_definition signature ~type_name:"type with spaces"
                  ~rep_name:"Generated.value" ~parameters:[] (Kernel.make_abstraction (p, Syntax.truth_term)) in
              let signature, _ = Kernel.new_basic_definition signature
                  (Syntax.make_equation (Kernel.make_variable ("Generated.accept", Syntax.make_function_type (Kernel.prop_type, Kernel.prop_type)),
                                         Kernel.make_abstraction (p, p))) in
              signature, Kernel.make_constant signature ("Generated.value", []))) in
      let variable = Kernel.make_variable ("item", Kernel.type_of value) in
      let observed = Query_result.goals_json (Queries.rendered_goals Annotated theory
          [Tactics.mk_goal ~bound:World.choice ~ctx:[variable] (Syntax.make_equation (variable, value))]) in
      human "highlighted type signatures contain no internal type serialisation" (encode observed);
      check "the generated type constructor is still identified" (contains (encode observed) "type with spaces");
      let signature = Entity_signature.constant theory "Generated.value" |> Option.get |> Entity_signature.text in
      human "entity signatures use human type display" signature;
      check "entity signatures retain the awkward type name" (contains signature "type with spaces");
      let text = "theory Example where\nlemma adopted: shows Generated.value = Generated.value by refl\n" in
      let state = initialize (Lsp_session.create ~name_of_uri theory) |> fun state -> open_document state text in
      let state, job = start state in
      let state, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      check "an awkward extension type remains usable in source" (List.exists (fun message ->
          member_opt "method" message = Some (String "graded/status")
          && member "state" (member "params" message) = String "checked") messages);
      let source = Source.make ~uri ~version:1 text in
      let at offset = Object ["textDocument", Object ["uri", String uri];
                              "position", Lsp_json.position (Source.position source offset)] in
      let value_offset = Option.get (Text.find text "shows Generated.value") + String.length "shows " in
      let hover = response state "textDocument/hover" (at (value_offset + 10)) |> member "result" |> member "contents" |> member "value" |> as_string in
      human "hover uses readable generated types" hover;
      check "hover preserves the mathematical type identity" (contains hover "type with spaces");
      let items = response state "textDocument/completion" (at (value_offset + 14)) |> member "result" |> member "items" |> as_array in
      let item = List.find (fun item -> member "detail" item = String "Generated.value") items in
      let resolved = response state "completionItem/resolve" item |> member "result" in
      human "completion labels and resolved items contain no generated serialisation" (encode resolved);
      check "completion preserves the actual declaration name"
        (member "detail" resolved = String "Generated.value");
      let mismatch = "theory Example where\nlemma wrong: shows Generated.accept Generated.value by assumption\n" in
      let failed = replace state 2 mismatch in
      let failed, job = start failed in
      let _, messages = Lsp_session.finish failed (Lsp_session.run job ~read) in
      let errors = List.concat_map (fun message ->
          if member_opt "method" message = Some (String "textDocument/publishDiagnostics")
          then as_array (member "diagnostics" (member "params" message)) else []) messages in
      let error = List.find (fun error -> member "code" error = String "elaboration.application") errors in
      let message = member "message" error |> as_string in
      human "expected and actual diagnostics never expose type serialisation" message;
      check "the mismatch still states both relevant types"
        (contains message "Expected: prop" && contains message "Actual: type with spaces"));

  run "authored explicit syntax stays honest while generated observations stay readable" (fun () ->
      let written = "@c(\"=\", prop → prop → prop) p p" in
      let text = "theory Example where\nlemma authored: shows " ^ written ^ " by (intro; refl)\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let source = Source.make ~uri ~version:1 text in
      let at offset = Object ["textDocument", Object ["uri", String uri];
                              "position", Lsp_json.position (Source.position source offset)] in
      let hover = response state "textDocument/hover" (at (Option.get (Text.find text "authored") + 2)) |> member "result" |> member "contents" |> member "value" |> as_string in
      check "a source quotation is not redacted or silently rewritten" (contains hover written);
      let report = response state "graded/goals" (at (Option.get (Text.find text "refl") + 1)) |> member "result" in
      check "the proof has an actual computed obligation" (as_array (member "goals" report) <> []);
      check "computed observations use mathematical equality rather than the source escape"
        (not (contains (encode report) "@c(")));

  run "a check out of view gives way to the document asked of in view" (fun () ->
      let theory name = "file:///" ^ name ^ ".grd" in
      let opened name text = notification "textDocument/didOpen" (Object [
          "textDocument", Object ["uri", String (theory name); "version", integer 1; "languageId", String "graded";
                                  "text", String text]]) in
      let state = initialize (Lsp_session.create ~read ~name_of_uri base) in
      let state = fst (Lsp_session.receive state (opened "Example" good)) in
      let state = fst (Lsp_session.receive state (opened "Other" "theory Other where\nlemma t: shows ⊤ by truth\n")) in
      (* The document a check starts on, as its status says. *)
      let checking state = match Lsp_session.next state with
        | state, Some job, messages ->
            let uri = List.find_map (fun message ->
                if member "method" message = String "graded/status" && member "state" (member "params" message) = String "checking"
                then Some (as_string (member "uri" (member "params" message))) else None) messages in
            state, job, Option.get uri
        | _ -> failwith "expected a pending check" in
      let state, job, first = checking state in
      let second = if first = theory "Example" then theory "Other" else theory "Example" in
      check "nothing in view pre-empts the check" (not (Lsp_session.preempted state job));
      let goals uri = Object ["textDocument", Object ["uri", String uri];
                              "position", Object ["line", integer 1; "character", integer 0]] in
      let viewed_own = fst (Lsp_session.receive state (request 1 "graded/goals" (goals first))) in
      check "its own document in view does not pre-empt it" (not (Lsp_session.preempted viewed_own job));
      let state = fst (Lsp_session.receive state (request 2 "graded/goals" (goals second))) in
      check "another document waiting in view pre-empts it" (Lsp_session.preempted state job);
      let stop = ref false in
      let cancelled = Search_control.start {Search_control.default with cancelled = (fun () -> !stop)} in
      stop := true;
      let state, _ = Lsp_session.finish state (Lsp_session.run ~control:cancelled job ~read) in
      let state, next, checked = checking state in
      check "the document in view is checked next" (checked = second);
      let state, _ = Lsp_session.finish state (Lsp_session.run next ~read) in
      let _, _, again = checking state in
      check "the pre-empted document is checked again after it" (again = first));

  run "progress reports each command as it is checked" (fun () ->
      let text = "theory Example where\nlemma one: shows ⊤ by truth\nlemma two: shows ⊤ by truth\nlemma three: shows ⊤ by truth\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, during, final = check_with_progress state in
      check_eq "a fresh check starts at its first command" ~show:(String.concat ",")
        ["checking"; "pending"; "pending"] (List.hd during);
      check_eq "reports advance one command at a time" ~show:string_of_int 4 (List.length during);
      check_eq "the finished document is checked throughout" ~show:(String.concat ",")
        ["checked"; "checked"; "checked"] (List.concat final);
      let state = replace state 2 "theory Example where\nlemma one: shows ⊤ by truth\nlemma two: shows ⊤ by truth\nlemma three: shows ⊥ by truth\n" in
      let _, during, final = check_with_progress state in
      check_eq "an unchanged prefix is reported checked at once" ~show:(String.concat ",")
        ["checked"; "checked"; "checking"] (List.hd during);
      check_eq "a failure marks its command and nothing after it" ~show:(String.concat ",")
        ["checked"; "checked"; "failed"] (List.concat final));
  run "a failed command leaves the commands after it pending" (fun () ->
      let text = "theory Example where\nlemma one: shows ⊥ by truth\nlemma two: shows ⊤ by truth\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let _, _, final = check_with_progress state in
      check_eq "failed, then pending" ~show:(String.concat ",") ["failed"; "pending"] (List.concat final));
  run "a lemma running ahead is reported as ahead, never as checked or failed" (fun () ->
      let text = "theory Example where\nlemma one: shows ⊤ by truth\nlemma two: shows ⊤ by truth\nlemma three: shows ⊤ by truth\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let document = success (parse_theory (Source.make ~uri ~version:1 text)) in
      let range index = (List.nth document.commands index).Theory_syntax.range in
      let reported = Lsp_session.progress state job
          {Theory_document.document; checked = 1; next = Some (range 1); ahead = [range 2]} in
      check_eq "checked, checking, then ahead" ~show:(String.concat ",") ["checked"; "checking"; "ahead"]
        (List.concat (progress_states reported));
      ignore (Lsp_session.finish state (Lsp_session.run job ~read)));
  run "a document checked with forked proofs has the diagnostics and final states of an ordered check" (fun () ->
      let lemmas = String.concat "" (List.init 12 (fun index ->
          Printf.sprintf "lemma fact%d: fixes p q : prop shows p ⇒ q ⇒ q ∧ p by iprover\n" index)) in
      let text = "theory Example where\n" ^ lemmas ^ "lemma unused: fixes p q : prop assumes extra: p shows q ⇒ q by iprover\n"
                 ^ "lemma claim: fixes p q : prop shows p ⇒ q by iprover\n" ^ lemmas in
      let checked jobs =
        let state = initialize (initial ()) |> fun state -> open_document state text in
        let state, job = start state in
        let reports = ref [] in
        let outcome = Lsp_session.run ~jobs ~on_progress:(fun report -> reports := report :: !reports) job ~read in
        let during = List.concat_map (Lsp_session.progress state job) (List.rev !reports) in
        let _, messages = Lsp_session.finish state outcome in
        let diagnostics = List.filter (fun message ->
            member_opt "method" message = Some (String "textDocument/publishDiagnostics")) messages in
        List.concat (progress_states during), progress_states messages, List.map encode diagnostics in
      let ordered_during, ordered_final, ordered_diagnostics = checked 1 in
      let forked_during, forked_final, forked_diagnostics = checked 4 in
      check "an ordered check reports nothing ahead" (not (List.mem "ahead" ordered_during));
      check "no command is failed before the ordered check decides it" (not (List.mem "failed" forked_during));
      check "the final command states are the ordered check's" (forked_final = ordered_final);
      check "the diagnostics are the ordered check's" (forked_diagnostics = ordered_diagnostics && forked_diagnostics <> []));
  run "progress for a superseded version is not sent" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, job = start state in
      let reports = ref [] in
      let outcome = Lsp_session.run ~on_progress:(fun report -> reports := report :: !reports) job ~read in
      let state = replace state 2 good in
      check "a report for the old version emits nothing"
        (List.for_all (fun report -> Lsp_session.progress state job report = []) !reports);
      ignore (Lsp_session.finish state outcome));
  run "a waiting document names the check it waits behind, and a check counts its imports as they load" (fun () ->
      let theory name = "file:///theories/" ^ name ^ ".grd" in
      let texts = ["Library", "theory Library where\nlemma l: shows ⊤ by truth\n";
                   "Middle", "theory Middle where import Library\nlemma m: shows ⊤ by truth\n"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) texts with
        | Some text -> Ok (Source.make ~uri:(theory (Theory_name.to_string name)) ~version:0 text)
        | None -> Error "missing" in
      let opened name text = notification "textDocument/didOpen" (Object [
          "textDocument", Object ["uri", String (theory name); "version", integer 1; "languageId", String "graded";
                                  "text", String text]]) in
      let state = initialize (Lsp_session.create ~read ~name_of_uri base) in
      let state = fst (Lsp_session.receive state (opened "Example" "theory Example where import Middle\nlemma t: shows ⊤ by truth\n")) in
      let state = fst (Lsp_session.receive state (opened "Other" good)) in
      let statuses messages = List.filter_map (fun message ->
          if member "method" message <> String "graded/status" then None
          else let params = member "params" message in
            Some (as_string (member "uri" params), as_string (member "state" params),
                  Option.map as_string (member_opt "queuedBehind" params))) messages in
      let state, job, messages = Lsp_session.next state in
      let job = Option.get job in
      check_eq "starting a check names it to the document left waiting" ~show:(fun statuses -> String.concat "; "
          (List.map (fun (uri, state, behind) -> uri ^ " " ^ state ^ Option.fold ~none:"" ~some:(( ^ ) " behind ") behind) statuses))
        [theory "Example", "checking", None; theory "Other", "pending", Some (theory "Example")] (statuses messages);
      let reports = ref [] in
      let outcome = Lsp_session.run ~jobs:2 ~on_imports:(fun tally -> reports := tally :: !reports) job ~read in
      let reports = List.rev !reports in
      let discoveries = List.filter_map (function Lsp_session.Discovering discovery -> Some discovery | Importing _ -> None) reports
      and tallies = List.filter_map (function Lsp_session.Importing imports -> Some imports | Discovering _ -> None) reports in
      let rec discovered_first = function
        | Lsp_session.Discovering _ :: rest -> discovered_first rest
        | rest -> List.for_all (function Lsp_session.Importing _ -> true | Discovering _ -> false) rest in
      check "discovery reports how far it has read before the imports are counted"
        (discoveries <> [] && discovered_first reports);
      check_eq "and it reads every theory it finds, the document's own among them" ~show:(fun (read, found) ->
          Printf.sprintf "%d of %d" read found)
        (3, 3) (let ({read; found; _} : Lsp_session.discovery) = List.nth discoveries (List.length discoveries - 1) in read, found);
      check "never reading more than it has found"
        (List.for_all (fun ({read; found; _} : Lsp_session.discovery) -> 0 < read && read <= found) discoveries);
      let counts = List.fold_left (fun counts ({checked; total; _} : Lsp_session.imports) -> match counts with
          | last :: _ when last = (checked, total) -> counts
          | _ -> (checked, total) :: counts) [] tallies in
      check_eq "the imports are counted as they check, the document itself aside" ~show:(fun tallies -> String.concat ", "
          (List.map (fun (checked, total) -> Printf.sprintf "%d of %d" checked total) tallies))
        [0, 2; 1, 2; 2, 2] (List.rev counts);
      let named = List.concat_map (fun ({current; _} : Lsp_session.imports) -> List.map Theory_name.to_string current) tallies in
      check_eq "each import is named while it is checked, and the document never is" ~show:(String.concat ", ")
        ["Library"; "Middle"] (List.sort_uniq String.compare named);
      check "an import is named only until it has checked"
        (List.for_all (fun ({checked; current; _} : Lsp_session.imports) ->
             not (List.exists (fun name -> Theory_name.to_string name = "Library") current) || checked = 0) tallies
         && (List.nth tallies (List.length tallies - 1)).current = []);
      (* The status is rendered from a tally given here: an import's
         publication, which counts it, may be reported after the check of a
         theory importing it has begun, so which tally of the run first names
         Middle is not fixed. *)
      let middle : Lsp_session.imports = {checked = 1; total = 2; current = [Theory_name.of_string "Middle"]} in
      (match Lsp_session.importing state job (Discovering {read = 1; found = 2; latest = Theory_name.of_string "Middle"}) with
       | _, [message] ->
           let params = member "params" message in
           check_eq "while discovering, the status says how far discovery has read" ~show:encode
             (Object ["read", integer 1; "found", integer 2; "latest", String "Middle"])
             (member "discovery" params);
           check "and gives no tally of imports yet" (member_opt "imports" params = None)
       | _ -> failwith "expected one status");
      let state, messages = Lsp_session.importing state job (Importing middle) in
      (match messages with
       | [message] ->
           let params = member "params" message in
           check_eq "a tally is the running document's checking status, naming the theory being checked" ~show:encode
             (Object ["checked", integer 1; "total", integer 2; "current", Array [String "Middle"]; "more", integer 0])
             (member "imports" params);
           check "of its own version" (member "uri" params = String (theory "Example") && member "state" params = String "checking")
       | _ -> failwith "expected one status");
      let many = List.map Theory_name.of_string ["A"; "B"; "C"; "D"; "E"] in
      (match Lsp_session.importing state job (Importing {checked = 0; total = 9; current = many}) with
       | _, [message] ->
           check_eq "a status names the first three theories being checked and counts the rest" ~show:encode
             (Object ["checked", integer 0; "total", integer 9; "current", Array [String "A"; String "B"; String "C"];
                      "more", integer 2])
             (member "imports" (member "params" message))
       | _ -> failwith "expected one status");
      let state, _ = Lsp_session.finish state outcome in
      check "a finished check sends no tally" (snd (Lsp_session.importing state job (Importing {checked = 2; total = 2; current = []})) = []);
      let _, job, messages = Lsp_session.next state in
      check "the last document waits behind nothing" (Option.is_some job
          && statuses messages = [theory "Other", "checking", None]));
  run "document outlines retain heading hierarchy and only checked commands" (fun () ->
      let text = {|theory Example where
section Values
subsection Laws
subsubsection Identities
lemma first: shows ⊤ by truth
subsection Other laws
lemma second: shows ⊤ by truth
section Failures
lemma broken: shows ⊥ by truth
section Unchecked
|} in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let symbols = response state "textDocument/documentSymbol" position |> member "result" |> as_array in
      check "source order, hierarchy resets and failed suffix exclusion"
        (List.map (fun symbol -> member "name" symbol, member_opt "containerName" symbol) symbols =
         [String "Values", None; String "Laws", Some (String "Values");
          String "Identities", Some (String "Laws"); String "Example.first", Some (String "Identities");
          String "Other laws", Some (String "Values"); String "Example.second", Some (String "Other laws");
          String "Failures", None]);
      let heading = List.hd symbols in
      check "heading locations identify the original command"
        (member "kind" heading = integer 3
         && member "uri" (member "location" heading) = String uri
         && member "start" (member "range" (member "location" heading)) = Lsp_json.position {line = 1; character = 0}));

  run "lifecycle errors and successful checked goal queries" (fun () ->
      let _, malformed = Lsp_session.receive (initial ()) (Array []) in
      check "invalid envelope gets a protocol error" (match malformed with
          | [reply] -> member "code" (member "error" reply) = integer (-32600) | _ -> false);
      let early = response (initial ()) "textDocument/hover" position in
      check "not initialised" (member "code" (member "error" early) = integer (-32002));
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, job = start state in
      let state, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      check "publishes checked status" (List.exists (fun message ->
          member "method" message = String "graded/status" && member "state" (member "params" message) = String "checked") messages);
      let result = response state "graded/goals" position |> member "result" in
      check "goals carry the checked source version" (member "version" result = integer 1);
      check "proof context available" (as_array (member "goals" result) <> []);
      let state, _ = Lsp_session.receive state (request 99 "shutdown" Null) in
      check "shutdown stops new checks" (Lsp_session.stopping state);
      let state, _ = Lsp_session.receive state (notification "exit" Null) in
      check "orderly exit" (Lsp_session.exit_code state = Some 0);
      let abrupt, _ = Lsp_session.receive (initialize (initial ())) (notification "exit" Null) in
      check_eq "an exit without shutdown reports failure" ~show:(Option.fold ~none:"none" ~some:string_of_int)
        (Some 1) (Lsp_session.exit_code abrupt));

  run "an edited version cannot receive an older theorem result" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, job = start state in
      let outcome = Lsp_session.run job ~read in
      let state = replace state 2 "theory Example where lemma false_fact: shows ⊥ by truth " in
      let state, messages = Lsp_session.finish state outcome in
      check "stale completion emits nothing" (messages = []);
      let state, job = start state in
      let state, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      check "false statement produces versioned diagnostics" (List.exists (fun message ->
          member "method" message = String "textDocument/publishDiagnostics"
          && member "version" (member "params" message) = integer 2
          && as_array (member "diagnostics" (member "params" message)) <> []) messages);
      let query = Object ["textDocument", Object ["uri", String uri]; "position", Lsp_json.position {line = 0; character = 30}] in
      let proof_query = Object ["textDocument", Object ["uri", String uri]; "position", Lsp_json.position {line = 0; character = 49}] in
      let report = response state "graded/goals" proof_query |> member "result" in
      check "unfinished obligation remains inspectable" (member "state" report = String "failed"
          && List.exists (fun goal -> member "text" (member "conclusion" goal) = String "⊥") (member "goals" report |> as_array));
      check "failed lemma has no published fact" (member "result" (response state "textDocument/hover" query) = Null));

  run "documentation gives its code spans as terms where they read as terms" (fun () ->
      let text = "theory Example where\n/// The identity: `identity x = x` for every `x`, though `identity (` is prose.\n\
                  def identity : α → α\nwhere identity x = x\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let reply = response state "graded/documentation" (Object [
          "textDocument", Object ["uri", String uri]; "kind", String "constant"; "name", String "Example.identity"]) |> member "result" in
      let span ?entity ?ty start stop token = Object (["start", integer start; "end", integer stop; "token", String token]
          @ Option.fold ~none:[] ~some:(fun name -> ["entity", Object ["kind", String "constant"; "name", String name]]) entity
          @ Option.fold ~none:[] ~some:(fun ty -> ["type", String ty]) ty) in
      check_eq "each span, in order, is a term as written or null" ~show:encode
        (Array [Object ["text", String "identity x = x"; "spans", Array [
                  span ~entity:"Example.identity" 0 8 "function"; span ~ty:"α" 9 10 "variable";
                  Object ["start", integer 11; "end", integer 12; "token", String "operator";
                          "entity", Object ["kind", String "notation"; "name", String "Foundation.equality"]];
                  span ~ty:"α" 13 14 "variable"]];
                Object ["text", String "x"; "spans", Array [span ~ty:"α" 0 1 "variable"]];
                Null])
        (member "codeSpans" reply));

  run "documentation code spans are bounded by their text, not by time" (fun () ->
      (* Eight spans of 497 bytes fit the 4096 bytes a reply parses; a ninth does not, nor a span of more than 512. *)
      let nested depth = String.concat "" (List.init depth (fun _ -> "identity (")) ^ "x" ^ String.make depth ')' in
      let spans = List.init 9 (fun _ -> "`" ^ nested 45 ^ "`") @ ["`" ^ nested 47 ^ "`"] in
      let text = "theory Example where\ndef identity : α → α\nwhere identity x = x\n/// " ^ String.concat " " spans
                 ^ "\nlemma probe: shows ⊤ by truth\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let reply = response state "graded/documentation" (Object [
          "textDocument", Object ["uri", String uri]; "kind", String "fact"; "name", String "Example.probe"]) |> member "result" in
      check_eq "the spans within the budget are terms and the rest are null" ~show:(String.concat " ")
        (List.init 8 (fun _ -> "term") @ ["null"; "null"])
        (List.map (function Null -> "null" | _ -> "term") (as_array (member "codeSpans" reply))));

  run "a cursor on a claim's statement shows the state the claim opens" (fun () ->
      let text = "theory Example where\nlemma l:\n  fixes p : prop\n  assumes h : ∃x : prop. x\n  shows p ⇒ p\nproof -\n\
                  \  have p if p\n    using that\n    by assumption\n  from h obtain x : prop where x\n    by auto\n\
                  \  consider (one) p ⇒ p\n    by auto\n  show p ⇒ p\n    by auto\nqed\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let goals ?observation line character = response state "graded/goals" (Object (
          ["textDocument", Object ["uri", String uri]; "position", Lsp_json.position {line; character}]
          @ Option.fold ~none:[] ~some:(fun index -> ["observation", integer index]) observation)) |> member "result" in
      let conclusion report = List.map (fun goal -> member "text" (member "conclusion" goal)) (as_array (member "goals" report)) in
      let premises report = List.concat_map (fun goal -> List.map (fun premise ->
          as_string (member "name" premise) ^ ": " ^ as_string (member "text" (member "proposition" premise)))
          (as_array (member "assumptions" goal))) (as_array (member "goals" report)) in
      (* Each claim's statement runs from its keyword to its proof on the next line. *)
      List.iter (fun (claim, line, start, opened) ->
          let report = goals line (start + 2) in
          check_eq (claim ^ " observes its input over its statement") ~show:encode
            (Object ["start", Lsp_json.position {line; character = start}; "end", Lsp_json.position {line = line + 1; character = 4}])
            (member "range" report);
          check_eq (claim ^ " shows the goal it opens") ~show:encode (Array [String opened]) (Array (conclusion report)))
        ["have", 6, 2, "p"; "obtain", 9, 9, "thesis"; "consider", 11, 2, "∀thesis. ((p ⇒ p) ⇒ thesis) ⇒ thesis"; "show", 13, 2, "p ⇒ p"];
      let claim = goals 6 4 in
      check "the claim's premise is the fact that" (List.mem "that: p" (premises claim));
      let observation = as_integer (member "observation" claim) in
      let before = goals ~observation:(observation - 1) 6 4 in
      check_eq "stepping back reaches the state before the claim" ~show:encode (Array [String "p ⇒ p"]) (Array (conclusion before));
      check "where its premise is not yet a fact" (not (List.exists (String.starts_with ~prefix:"that:") (premises before)));
      let inside = goals 8 6 in
      let observed = List.map (fun summary -> encode (Array [member "range" summary; member "phase" summary])) (as_array (member "observations" inside)) in
      check_eq "a proof after using and the claim it ends observe their final state once" ~show:(String.concat "; ")
        (List.sort_uniq compare observed) (List.sort compare observed));

  run "queries inspect checked commands before a failed lemma" (fun () ->
      let text = "theory Example where\nlemma earlier: shows ⊤ by truth\nlemma broken: shows ⊥ by exact earlier\nlemma unseen: shows ⊤ by truth\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let at line character = Object ["textDocument", Object ["uri", String uri];
          "position", Lsp_json.position {line; character}] in
      let reference = at 2 34 in
      let hover = response state "textDocument/hover" reference |> member "result" in
      check "hover resolves a prior checked theorem" (hover <> Null);
      let locations = response state "textDocument/definition" reference |> member "result" |> as_array in
      check "definition points to the current source" (match locations with
          | [location] -> member "line" (member "start" (member "range" location)) = integer 1
          | _ -> false);
      let symbols = response state "textDocument/documentSymbol" reference |> member "result" |> as_array in
      check "only checked declarations become symbols" (match symbols with
          | [symbol] -> member "name" symbol = String "Example.earlier" | _ -> false);
      let workspace = response state "workspace/symbol" (Object ["query", String ""]) |> member "result" |> as_array in
      check "workspace symbols retain the checked prefix and omit the failed suffix" (match workspace with
          | [symbol] -> member "name" symbol = String "Example.earlier" | _ -> false);
      let completion = response state "textDocument/completion" reference |> member "result" |> member "items" |> as_array in
      check "completion excludes the failed command and its suffix"
        (not (List.exists (fun item -> List.mem (member "detail" item) [String "Example.broken"; String "Example.unseen"]) completion));
      let report = response state "graded/goals" (at 1 24) |> member "result" in
      check "earlier proof queries retain failed document status"
        (member "state" report = String "failed" && member "message" report = String "This part of the theory checked; a later command failed.");
      let edited = replace state 2 "theory Example where lemma broken: shows ⊥ by truth " in
      check_eq "editing invalidates the prefix's proof state immediately" ~show:encode (String "pending")
        (response edited "graded/goals" (at 0 28) |> member "result" |> member "state");
      check_eq "and its outline loses the declaration the edit replaced" ~show:encode (Array [])
        (response edited "textDocument/documentSymbol" (at 0 28) |> member "result"));

  run "lookups while typing answer from the last checked snapshot" (fun () ->
      let text = "theory Example where\nlemma earlier: shows ⊤ by truth\nlemma later: shows ⊤ by exact earlier\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let at line character = Object ["textDocument", Object ["uri", String uri];
          "position", Lsp_json.position {line; character}] in
      (* Type a new proof line; the document is now unchecked. *)
      let typed = "theory Example where\nlemma earlier: shows ⊤ by truth\nlemma typing: shows ⊤ by exact ear\nlemma later: shows ⊤ by exact earlier\n" in
      let state = replace state 2 typed in
      let completion = response state "textDocument/completion" (at 2 34) |> member "result" in
      check "completion of the identifier being typed uses the checked facts"
        (List.exists (fun item -> member "detail" item = String "Example.earlier"
             && member "newText" (member "textEdit" item) = String "earlier"
             && member "character" (member "start" (member "range" (member "textEdit" item))) = integer 31)
           (member "items" completion |> as_array));
      let hover = response state "textDocument/hover" (at 3 32) |> member "result" in
      check "hover beyond the edit maps to the checked text" (hover <> Null);
      check_eq "and reports the range in the current text" ~show:encode (Lsp_json.position {line = 3; character = 30})
        (member "start" (member "range" hover));
      let definition = response state "textDocument/definition" (at 3 32) |> member "result" |> as_array in
      check "definition beyond the edit reaches the checked declaration" (match definition with
          | [location] -> member "line" (member "start" (member "range" location)) = integer 1 | _ -> false);
      check_eq "proof tools still require the current version" ~show:encode (integer (-32801))
        (response state "graded/search" (Object ["textDocument", Object ["uri", String uri; "version", integer 2];
            "position", Lsp_json.position {line = 2; character = 34}; "generation", integer 0; "query", String "earlier"])
         |> member "error" |> member "code"));

  run "stale pattern alias locations track the current document" (fun () ->
      let text = "theory Example where\ndata colour = Red | Blue nat\npattern Selected : colour = Red\nlemma marker: shows ⊤ by truth\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let syntax state line =
        let params = Object ["textDocument", Object ["uri", String uri];
                             "position", Lsp_json.position {line; character = 0}] in
        let items = response state "graded/syntax" params |> member "result" |> as_array in
        match List.find_opt (fun item -> member "kind" item = String "pattern alias"
                                        && member "name" item = String "Example.Selected") items with
        | Some item -> item
        | None -> failwith ("the checked pattern alias is missing: " ^ encode (Array items)) in
      let state = replace state 2
          "theory Example where\n(* inserted *)\ndata colour = Red | Blue nat\npattern Selected : colour = Red\nlemma marker: shows ⊤ by truth\n" in
      let alias = syntax state 4 in
      check_eq "the alias location moves with its unchanged text" ~show:encode (integer 3)
        (member "line" (member "start" (member "range" (member "location" alias))));
      let state = replace state 3
          "theory Example where\ndata colour = Red | Blue nat\npattern Selected : colour = Blue\nlemma marker: shows ⊤ by truth\n" in
      let alias = syntax state 3 in
      check "an alias overlapping changed text has no location" (member_opt "location" alias = None));

  run "only the logic's own notation is described as its syntax" (fun () ->
      let text = "theory Example where\ndata colour = Red | Blue nat\nlemma marker: shows ⊤ by truth\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let params = Object ["textDocument", Object ["uri", String uri]; "position", Lsp_json.position {line = 2; character = 0}] in
      let items = response state "graded/syntax" params |> member "result" |> as_array in
      let text_of predicate = match List.find_opt predicate items with
        | Some item -> member "text" item
        | None -> failwith ("an expected notation is missing: " ^ encode (Array items)) in
      check_eq "a connective is the logic's own" ~show:encode (String "part of the logic's own syntax")
        (text_of (fun item -> member "name" item = String "Foundation.conjunction"));
      check_eq "a datatype's generated case analysis is not" ~show:encode (String "notation Example.colour.case_analysis")
        (text_of (fun item -> member "kind" item = String "case analysis")));

  run "completion remains available while a new proof is being typed" (fun () ->
      let text = "theory Example where\nlemma earlier: shows ⊤ by truth\nlemma incomplete: shows ⊤ proof " in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let query = Object ["textDocument", Object ["uri", String uri];
          "position", Lsp_json.position {line = 2; character = 32}] in
      let items = response state "textDocument/completion" query |> member "result" |> member "items" |> as_array in
      check "completion includes the preceding proved lemma"
        (List.exists (fun item -> member "detail" item = String "Example.earlier") items);
      let symbols = response state "textDocument/documentSymbol" query |> member "result" |> as_array in
      check "the unfinished command is not a checked symbol" (List.length symbols = 1));

  run "completion filters before truncation and replaces qualified names" (fun () ->
      let many = List.fold_left (fun theory i ->
          Theory.publish theory (Ident.of_string (Printf.sprintf "Example.aaa%03d" i)) [Logic.truth]) base (List.init 510 Fun.id)
        |> fun theory -> Theory.publish theory (Ident.of_string "Example.zzz_target") [Logic.truth] in
      let text = "theory Example where\n\n(* Example.zzz_t *)" in
      let state = initialize (Lsp_session.create ~name_of_uri many) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let at character = Object ["textDocument", Object ["uri", String uri];
          "position", Lsp_json.position {line = 2; character}] in
      let result = response state "textDocument/completion" (at 16) |> member "result" in
      check "late candidate becomes available once its prefix is typed"
        (match member "items" result |> as_array with
         | [item] -> member "detail" item = String "Example.zzz_target"
             && member "newText" (member "textEdit" item) = String "Example.zzz_target"
             && member "character" (member "start" (member "range" (member "textEdit" item))) = integer 3
         | _ -> false);
      check "filtered result is complete" (member "isIncomplete" result = Bool false);
      let broad = response state "textDocument/completion" (at 3) |> member "result" in
      check "broad completion remains bounded and requests refinement"
        (List.length (as_array (member "items" broad)) = 500 && member "isIncomplete" broad = Bool true));

  run "documentation warnings are published beside a successful check" (fun () ->
      let state = initialize (initial ()) |> fun state ->
        open_document state "theory Example where\n/// See [`missing`].\nlemma identity: shows ⊤ by truth\n" in
      let state, job = start state in
      let _, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      let published = List.concat_map (fun message ->
          if member "method" message = String "textDocument/publishDiagnostics"
          then as_array (member "diagnostics" (member "params" message)) else []) messages in
      match published with
      | [diagnostic] ->
          check_eq "a warning" ~show:encode (integer 2) (member "severity" diagnostic);
          check_eq "its code" ~show:encode (String "documentation.link") (member "code" diagnostic);
          check_eq "at the label" ~show:encode
            (Object ["start", Lsp_json.position {line = 1; character = 9}; "end", Lsp_json.position {line = 1; character = 18}])
            (member "range" diagnostic)
      | _ -> check_eq "one diagnostic" ~show:string_of_int 1 (List.length published));

  run "hovers render documentation with references and mathematics" (fun () ->
      let text = {|/// Booleans, as [`flag`].
theory Example where
/// Two states, $\{0, 1\}$; see [`flip`] and `$x$`.
data flag = Off | On
/// Exchange them:
///
/// $$f(f(x)) = x$$
fun flip : flag → flag where
  flip Off = On |
  flip On = Off
theorem flipped: shows flip Off = On by (simp add: flip.simps)
|} in
      let state, replies = Lsp_session.receive (numbered ()) (request 0 "initialize" (Object ["capabilities", Object []])) in
      let state = open_document state text in
      let capabilities = member "capabilities" (member "result" (List.hd replies)) in
      check_eq "protocol" ~show:encode (Object ["gradedProofProtocol", integer 13]) (member "experimental" capabilities);
      check_eq "completion resolves" ~show:encode (Bool true) (member "resolveProvider" (member "completionProvider" capabilities));
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let at line character = Object ["textDocument", Object ["uri", String uri];
                                      "position", Lsp_json.position {line; character}] in
      let hover line character = response state "textDocument/hover" (at line character) |> member "result" in
      let value line character = let result = hover line character in
        try result |> member "contents" |> member "value" |> as_string
        with Graded_wire.Json.Schema _ -> failwith ("hover: " ^ encode result) in
      check_eq "Markdown" ~show:encode (String "markdown") (hover 10 24 |> member "contents" |> member "kind");
      let flip = value 10 24 in
      check_eq "the signature comes first" ~show:Fun.id "```graded\nExample.flip : flag → flag\n```"
        (String.sub flip 0 (min (String.length flip) (String.length "```graded\nExample.flip : flag → flag\n```")));
      check "display mathematics becomes a marker" (contains flip "](graded-math:display,f%28f%28x%29%29%20%3D%20x)");
      check_eq "a theorem's hover preserves its written statement" ~show:Fun.id
        "```graded\ntheorem flipped: shows flip Off = On\n```"
        (value 10 10);
      let flag = value 3 6 in
      check "a reference becomes a link" (contains flag "[`flip`](graded:constant/Example.flip)");
      check "inline mathematics becomes a marker" (contains flag "](graded-math:inline,%5C%7B0%2C%201%5C%7D)");
      check "code is left alone" (contains flag "`$x$`");
      let definition = response state "graded/definition"
          (Object ["textDocument", Object ["uri", String uri]; "position", Lsp_json.position {line = 3; character = 6};
                   "kind", String "constant"; "name", String "Example.flip"]) |> member "result" |> as_array in
      check_eq "a declaration by kind and canonical name" ~show:string_of_int 1 (List.length definition);
      let unkinded = response state "graded/definition"
          (Object ["textDocument", Object ["uri", String uri]; "position", Lsp_json.position {line = 3; character = 6};
                   "name", String "Example.flip"]) in
      check_eq "a name without its kind is refused" ~show:encode (integer (-32602)) (member "code" (member "error" unkinded));
      let completions = response state "textDocument/completion" (at 10 25) |> member "result" |> member "items" |> as_array in
      let item = List.find (fun item -> member "label" item = String "flip") completions in
      check "documentation waits for resolution" (member_opt "documentation" item = None);
      let resolved = response state "completionItem/resolve" item |> member "result" in
      check "resolution supplies Markdown" (contains (resolved |> member "documentation" |> member "value" |> as_string) "Exchange them"));

  run "fact hovers preserve source syntax and local facts never expose kernel syntax" (fun () ->
      let text = {|theory Example where
class combined_op α where combine : α → α → α
/// The operation respects the chosen result.
///
/// The equation $a k + a l = a (k + l)$ illustrates the same pattern.
lemma combined:
    fixes α : {combined_op}
      and a b c : α
  assumes combine a a = a
      and combine b b = b
      and combine a b = c
    shows combine a b = c
proof
  from assms(3) show ?thesis
    by assumption
qed
|} in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let at line character = Object ["textDocument", Object ["uri", String uri];
                                      "position", Lsp_json.position {line; character}] in
      let value line character = response state "textDocument/hover" (at line character)
        |> member "result" |> member "contents" |> member "value" |> as_string in
      let declaration = value 5 8 in
      check "a declaration hover shows the familiar written statement"
        (contains declaration "fixes α : {combined_op}" && contains declaration "assumes combine a a = a");
      check "a declaration hover does not expose elaborated dictionaries"
        (not (contains declaration "∀(combined_op_a") && not (contains declaration "@c("));
      check "documentation mathematics remains an image marker"
        (contains declaration "](graded-math:inline,a%20k%20%2B%20a%20l%20%3D%20a%20%28k%20%2B%20l%29)");
      let local = value 13 10 in
      check "a local assumption is printed in source notation" (contains local "combine a b = c");
      check "a local assumption never exposes annotated kernel syntax"
        (not (contains local "@c(") && not (contains local "@ty(")));

  run "tags are hover lines, not text, and workspace symbols select by tag prefix" (fun () ->
      let text = "theory Example where\n/// The identity.\n///\n/// #1000theorems:Q1 #100theorems:25\nlemma identity: shows ⊤ by truth\n/// Another.\n///\n/// #1000theorems:Q2\nlemma other: shows ⊤ by truth\n/// Plain.\nlemma plain: shows ⊤ by truth\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let hover = response state "textDocument/hover" (Object ["textDocument", Object ["uri", String uri];
          "position", Lsp_json.position {line = 4; character = 8}]) |> member "result" |> member "contents" |> member "value" |> as_string in
      check "the hover names the tags after the text"
        (contains hover "The identity.\n\n*Tagged* `#1000theorems:Q1`, `#100theorems:25`" && not (contains hover "\n\n#1000"));
      let names query = response state "workspace/symbol" (Object ["query", String query]) |> member "result" |> as_array
                        |> List.map (fun symbol -> as_string (member "name" symbol)) in
      check_eq "a set" ~show:(String.concat ",") ["Example.identity"; "Example.other"] (names "#1000theorems");
      check_eq "a key" ~show:(String.concat ",") ["Example.other"] (names "#1000theorems:Q2");
      check_eq "a name and a tag" ~show:(String.concat ",") ["Example.identity"] (names "ident #100");
      check_eq "no such tag" ~show:(String.concat ",") [] (names "#other");
      check_eq "plain words list every declaration that matches" ~show:(String.concat ",") ["Example.plain"] (names "plain"));

  run "an imported theory's name hovers with its documentation" (fun () ->
      let library = Source.make ~uri:"file:///theories/Library.grd" ~version:1
          "/// Shared material, with $\\top$.\ntheory Library where\n" in
      let read name = if Theory_name.to_string name = "Library" then Ok library else Error "missing" in
      let state = initialize (initial ()) |> fun state ->
        open_document state "theory Example where import Library \nlemma t: shows ⊤ by truth\n" in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let value = response state "textDocument/hover" (Object ["textDocument", Object ["uri", String uri];
          "position", Lsp_json.position {line = 0; character = 31}]) |> member "result" |> member "contents" |> member "value" |> as_string in
      check_eq "the theory and its documentation" ~show:Fun.id
        "```graded\ntheory Library\n```\n\n---\n\nShared material, with ![\\\\top](graded-math:inline,%5Ctop)." value);

  run "hover, completion and definitions follow public re-exports" (fun () ->
      let theories = [
        "Ops.List", "theory Ops.List where\ndef list_only : prop → prop where list_only p = p\n";
        "Ops", "theory Ops where import Ops.List public\n"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) theories with
        | Some text -> Ok (Source.make ~uri:("file:///theories/" ^ Theory_name.to_string name ^ ".grd") ~version:1 text)
        | None -> Error "missing" in
      let state = initialize (initial ()) |> fun state ->
        open_document state "theory Example where open import Ops\ndef use : prop → prop where use p = list_only p\n" in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let at line character = Object ["textDocument", Object ["uri", String uri];
          "position", Lsp_json.position {line; character}] in
      let hover line character = response state "textDocument/hover" (at line character)
        |> member "result" |> member "contents" |> member "value" |> as_string |> signature in
      check_eq "a re-exported name hovers with its canonical name" ~show:Fun.id
        "Ops.List.list_only : prop → prop" (hover 1 40);
      check_eq "a directory theory's import hovers with what it re-exports" ~show:Fun.id
        "theory Ops\n// Re-exports Ops.List" (hover 0 35);
      let items = response state "textDocument/completion" (at 1 41) |> member "result" |> member "items" |> as_array in
      check "a re-exported name completes unqualified"
        (List.exists (fun item -> member "detail" item = String "Ops.List.list_only" && member "label" item = String "list_only") items);
      let definition = response state "textDocument/definition" (at 1 40) |> member "result" |> as_array in
      check "a re-exported name's definition is in its own theory"
        (List.exists (fun location -> member "uri" location = String "file:///theories/Ops.List.grd") definition));

  run "hover shows the complete grade" (fun () ->
      let theory = Theory.publish base (Ident.of_string "Hover.classical_fact") [Schemas.lem_ax]
        |> fun theory -> Theory.publish theory (Ident.of_string "Hover.choice_fact")
             [Kernel.lift (World.choice) Logic.truth]
        |> fun theory -> Theory.publish theory (Ident.of_string "Hover.pure_fact") [Logic.truth] in
      let text = "theory Example where\n\n(* Hover.classical_fact\nHover.choice_fact\nHover.pure_fact *)" in
      let state = initialize (Lsp_session.create ~name_of_uri theory) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      List.iter (fun (line, character, grade) ->
          let query = Object ["textDocument", Object ["uri", String uri];
              "position", Lsp_json.position {line; character}] in
          let value = response state "textDocument/hover" query |> member "result" |> member "contents" |> member "value" |> as_string in
          check (Printf.sprintf "hover at %d:%d retains its declared grade" line character) (String.ends_with ~suffix:("[" ^ grade ^ "]") (signature value)))
        [2, 10, "C";
         3, 10, "Ch";
         4, 10, "I"]);

  run "definitions while typing are located in the current text" (fun () ->
      let text = "theory Example where\nlemma earlier: shows ⊤ by truth\nlemma later: shows ⊤ by exact earlier\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let at line character = Object ["textDocument", Object ["uri", String uri];
          "position", Lsp_json.position {line; character}] in
      (* Two lines are typed above the declaration; nothing is checked yet. *)
      let state = replace state 2 "theory Example where\n\n\nlemma earlier: shows ⊤ by truth\nlemma later: shows ⊤ by exact earlier\n" in
      let definition = response state "textDocument/definition" (at 4 32) |> member "result" |> as_array in
      check_eq "the declaration is found where it now is" ~show:encode (Array [integer 3])
        (Array (List.map (fun location -> member "line" (member "start" (member "range" location))) definition));
      (* A location with an end inside the edited text no longer exists. *)
      let state = replace state 3 "theory Example where\nlemma earlier: shows ⊤ by truXX\nYYmma later: shows ⊤ by exact earlier\n" in
      check_eq "a declaration whose end was edited is not offered" ~show:encode (Array [])
        (response state "textDocument/definition" (at 2 32) |> member "result"));

  let change_messages state version changes =
    Lsp_session.receive state (notification "textDocument/didChange" (Object [
        "textDocument", Object ["uri", String uri; "version", integer version];
        "contentChanges", Array changes])) in
  let published messages = List.concat_map (fun message ->
      if member_opt "method" message = Some (String "textDocument/publishDiagnostics") then as_array (member "diagnostics" (member "params" message))
      else []) messages in
  let states messages = List.filter_map (fun message ->
      if member_opt "method" message = Some (String "graded/status") then Some (member "state" (member "params" message)) else None) messages in
  let insert line character text = Object ["range", Object ["start", Lsp_json.position {line; character};
      "end", Lsp_json.position {line; character}]; "text", String text] in

  run "an edit that cannot be applied is explained, and a full text resumes checking" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, messages = change_messages state 2 [insert 100 0 "x"] in
      check_eq "the document says why it is not checked" ~show:encode (Array [String "document.sync"])
        (Array (List.map (member "code") (published messages)));
      check_eq "and its status is failed" ~show:encode (Array [String "failed"]) (Array (states messages));
      check "no log is written for the edit" (not (List.exists (fun message ->
          member "method" message = String "window/logMessage") messages));
      check "no job for out-of-sync source" (match Lsp_session.next state with _, None, _ -> true | _ -> false);
      let state, messages = change_messages state 3 [insert 0 0 "y"] in
      check "later incremental edits are ignored without complaint" (messages = []);
      check_eq "proof queries report the explanation" ~show:encode (String "failed")
        (response state "graded/goals" position |> member "result" |> member "state");
      let state = replace state 4 good in
      check "full replacement resumes checking" (match Lsp_session.next state with _, Some _, _ -> true | _ -> false);
      let state, messages = change_messages state 5 [insert 0 0 "(* note *) "] in
      check "a well-formed incremental edit is applied" (published messages = [] && messages <> []);
      check "bad parameter kinds produce protocol errors" (member_opt "error"
          (response state "textDocument/hover" (Object ["textDocument", Number "5"])) <> None));

  run "a malformed edit leaves the document out of sync until a full text" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, messages = change_messages state 2 [Object ["range", String "everywhere"; "text", String "x"]] in
      check_eq "the document says why it is not checked" ~show:encode (Array [String "document.sync"])
        (Array (List.map (member "code") (published messages)));
      check "no job for out-of-sync source" (match Lsp_session.next state with _, None, _ -> true | _ -> false);
      let state = replace state 3 good in
      check "full replacement resumes checking" (match Lsp_session.next state with _, Some _, _ -> true | _ -> false));

  run "a message that could not be read leaves every open document out of sync" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, messages = Lsp_session.dropped state "it was not valid JSON" in
      check_eq "the open document says why it is not checked" ~show:encode (Array [String "document.sync"])
        (Array (List.map (member "code") (published messages)));
      check "it is not checked against text the server may lack"
        (match Lsp_session.next state with _, None, _ -> true | _ -> false);
      let state, messages = change_messages state 2 [insert 0 0 "y"] in
      check "a later incremental edit is not applied" (messages = []
                                                       && (match Lsp_session.next state with _, None, _ -> true | _ -> false));
      let state = replace state 3 good in
      check "a full text resumes checking" (match Lsp_session.next state with _, Some _, _ -> true | _ -> false));

  run "an unknown request is answered as not found" (fun () ->
      let state = initialize (initial ()) in
      let _, replies = Lsp_session.receive state (request 9 "textDocument/frobnicate" (Object [])) in
      check_eq "the reply is -32601, naming the method" ~show:encode
        (Array [Lsp_json.error (integer 9) Lsp_json.Method_not_found "The server does not support textDocument/frobnicate."])
        (Array replies));

  run "a ping is answered by the protocol loop itself, with no work asked of a checked view" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let ping = request 3 "graded/ping" (Object []) in
      check "a ping is never deferred to the replaying domain" (Option.is_none (Lsp_session.deferred state ping));
      check_eq "the reply is null, though the open document has not been checked" ~show:encode
        (Array [Lsp_json.response (integer 3) Null]) (Array (snd (Lsp_session.receive state ping))));

  run "an oversized document is explained and checked again once it shrinks" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let padding = String.make (Document_engine.default_limits.max_document_bytes) ' ' in
      let state, messages = change_messages state 2 [insert 2 0 padding] in
      check_eq "the size is explained on the document" ~show:encode (Array [String "document.size"])
        (Array (List.map (member "code") (published messages)));
      check "it is not checked" (match Lsp_session.next state with _, None, _ -> true | _ -> false);
      let removal = Object ["range", Object ["start", Lsp_json.position {line = 2; character = 0};
          "end", Lsp_json.position {line = 2; character = String.length padding}]; "text", String ""] in
      let state, messages = change_messages state 3 [removal] in
      check_eq "shrinking it clears the explanation and makes it pending" ~show:encode (Array [String "pending"])
        (Array (states messages));
      check "it is checked again" (match Lsp_session.next state with _, Some _, _ -> true | _ -> false));

  run "pausing a running check publishes a paused status" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, job = start state in
      let state, messages = Lsp_session.receive state (request 7 "graded/checking" (Object [
          "textDocument", Object ["uri", String uri]; "action", String "pause"])) in
      check_eq "the paused status is published" ~show:encode (Array [String "paused"]) (Array (states messages));
      check "the running check is no longer current, so the transport cancels it" (not (Lsp_session.current state job)));

  run "resuming schedules a paused document and rechecking checks a checked one again" (fun () ->
      let checking state action = Lsp_session.receive state (request 8 "graded/checking" (Object [
          "textDocument", Object ["uri", String uri]; "action", String action])) in
      let scheduled state = match Lsp_session.next state with _, Some _, _ -> true | _ -> false in
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, _ = checking state "pause" in
      check "a paused document is not scheduled" (not (scheduled state));
      let state, messages = checking state "resume" in
      check_eq "resuming answers null" ~show:encode Null (member "result" (List.hd messages));
      check_eq "and publishes the document as pending" ~show:encode (Array [String "pending"]) (Array (states messages));
      check "resuming schedules the document again" (scheduled state);
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      check "a checked document is not scheduled" (not (scheduled state));
      let state, messages = checking state "recheck" in
      check_eq "rechecking makes it pending" ~show:encode (Array [String "pending"]) (Array (states messages));
      check "rechecking schedules it" (scheduled state);
      let state, job = start state in
      let _, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      check_eq "and it is checked again" ~show:encode (Array [String "checked"]) (Array (states messages));
      let refused = response state "graded/checking" (Object [
          "textDocument", Object ["uri", String uri]; "action", String "restart"]) in
      check_eq "an unknown action is refused" ~show:encode (integer (-32602))
        (refused |> member "error" |> member "code"));

  run "closing a named document clears it and stops checking it" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state
          "theory Example where\nlemma broken: shows ⊥ by truth\n" in
      let state, job = start state in
      let state, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      check "the failed lemma is published" (published messages <> []);
      let state, messages = Lsp_session.receive state (notification "textDocument/didClose" (Object [
          "textDocument", Object ["uri", String uri]])) in
      check "closing clears its diagnostics" (List.exists (fun message ->
          member "method" message = String "textDocument/publishDiagnostics"
          && member "uri" (member "params" message) = String uri
          && member "diagnostics" (member "params" message) = Array []) messages);
      check "a closed document is not scheduled" (match Lsp_session.next state with _, None, _ -> true | _ -> false);
      check "and is no longer known to queries"
        (member_opt "error" (response state "graded/goals" position) <> None));

  run "graded/theories reports every theory's state, and only when it changes" (fun () ->
      (* Each report, merged in order: the state of every theory by URI. *)
      let reported messages = List.concat_map (fun message ->
          if member_opt "method" message <> Some (String "graded/theories") then []
          else List.map (fun theory -> as_string (member "uri" theory), as_string (member "state" theory))
              (as_array (member "theories" (member "params" message)))) messages in
      let states = ref [] in
      let seen messages = List.iter (fun (uri, state) -> states := (uri, state) :: List.remove_assoc uri !states) (reported messages) in
      let state_of uri = List.assoc_opt uri !states in
      let library = "file:///theories/Library.grd" and broken = "file:///theories/Broken.grd" in
      let texts = ref ["Library", "theory Library where\nlemma l: shows ⊤ by truth\n";
                       "Broken", "theory Broken where\nlemma b: shows ⊥ by truth\n"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) !texts with
        | Some text -> Ok (Source.make ~uri:("file:///theories/" ^ Theory_name.to_string name ^ ".grd") ~version:1 text)
        | None -> Error "missing" in
      let receive state message = let state, messages = Lsp_session.receive state message in seen messages; state in
      let check_once state =
        let state, job, messages = Lsp_session.next state in seen messages;
        let state, messages = Lsp_session.finish state (Lsp_session.run (Option.get job) ~read) in seen messages; state in
      let text = "theory Example where import Library\nlemma t: shows ⊤ by truth\n" in
      let state = initialize (Lsp_session.create ~authority:(Theory_loader.authority base) ~read ~name_of_uri base) in
      let state = receive state (notification "textDocument/didOpen" (Object [
          "textDocument", Object ["uri", String uri; "version", integer 1; "languageId", String "graded"; "text", String text]])) in
      check "an opened document is queued" (state_of uri = Some "pending");
      check "an unread theory is unknown" (state_of library = None);
      let state = check_once state in
      check "the document and its import are checked" (state_of uri = Some "checked" && state_of library = Some "checked");
      check "a request that changes nothing reports nothing"
        (reported (snd (Lsp_session.receive state (request 7 "graded/goals" position))) = []);
      (* The import changes on disk: its outcome no longer describes it. *)
      texts := ("Library", "theory Library where\nlemma l: shows ⊤ by truth\nlemma m: shows ⊤ by truth\n") :: !texts;
      let state = receive state (notification "workspace/didChangeWatchedFiles"
          (Object ["changes", Array [Object ["uri", String library; "type", integer 2]]])) in
      check "a changed import is outdated and its importer queued" (state_of library = Some "outdated" && state_of uri = Some "pending");
      let state = check_once state in
      check "until the importer checks it again" (state_of library = Some "checked" && state_of uri = Some "checked");
      let state = receive state (notification "textDocument/didChange" (Object [
          "textDocument", Object ["uri", String uri; "version", integer 2];
          "contentChanges", Array [Object ["text", String "theory Example where import Broken\n"]]])) in
      let state = check_once state in
      check "a failing import fails, as does its importer" (state_of broken = Some "failed" && state_of uri = Some "failed");
      check "a theory no longer imported keeps its outcome" (state_of library = Some "checked");
      let state = receive state (notification "textDocument/didClose" (Object ["textDocument", Object ["uri", String uri]])) in
      check "a closed document whose file differs is outdated" (state_of uri = Some "outdated");
      ignore state);

  run "graded/theories follows the shared cache and the open documents, and an unchanged cache is not revisited" (fun () ->
      let reported messages = List.concat_map (fun message ->
          if member_opt "method" message <> Some (String "graded/theories") then []
          else List.map (fun theory -> as_string (member "uri" theory), as_string (member "state" theory))
              (as_array (member "theories" (member "params" message)))) messages in
      let theory name = "file:///theories/" ^ name ^ ".grd" in
      let texts = ["Library", "theory Library where\nlemma l: shows ⊤ by truth\n";
                   "Other", "theory Other where\nlemma o: shows ⊤ by truth\n";
                   "Third", "theory Third where\nlemma t: shows ⊤ by truth\n"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) texts with
        | Some text -> Ok (Source.make ~uri:(theory (Theory_name.to_string name)) ~version:0 text)
        | None -> Error "missing" in
      let name_of_uri uri = if Filename.check_suffix uri ".grd" then name_of_uri uri else invalid_arg "This file has no theory name." in
      let authority = Theory_loader.authority base in
      let load name = ignore (Theory_loader.shared_load authority ~read (Theory_name.of_string name)) in
      let unopened = initialize (Lsp_session.create ~authority ~read ~name_of_uri base) in
      let state, _ = Lsp_session.receive unopened (notification "textDocument/didOpen" (Object [
          "textDocument", Object ["uri", String uri; "version", integer 1; "languageId", String "graded";
                                  "text", String "theory Example where import Library\nlemma t: shows ⊤ by truth\n"]])) in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      (* The document's check kept its import only for importers, so a load
         of the import itself checks it again for its commands' results,
         under the identity importers hold but as a new theory. *)
      let revision = Theory_loader.revision authority in
      load "Library";
      check "a load asking for an import's results checks it again" (Theory_loader.revision authority > revision);
      check "which changes no state reported"
        (reported (snd (Lsp_session.adopt state (Lsp_session.survey state))) = []);
      let revision = Theory_loader.revision authority in
      load "Library";
      check "a theory a load takes unchanged from the cache changes nothing" (Theory_loader.revision authority = revision);
      check "and so is not reported" (reported (snd (Lsp_session.adopt state (Lsp_session.survey state))) = []);
      load "Other";
      let early = Lsp_session.survey state in
      let state, messages = Lsp_session.adopt state (Lsp_session.survey state) in
      check "an outcome another load publishes is reported" (reported messages = [theory "Other", "checked"]);
      check "a survey no newer than the report changes nothing" (reported (snd (Lsp_session.adopt state early)) = []);
      let notes = "file:///theories/notes.txt" in
      let state, messages = Lsp_session.receive state (notification "textDocument/didOpen" (Object [
          "textDocument", Object ["uri", String notes; "version", integer 1; "languageId", String "graded"; "text", String "notes"]])) in
      check "a document held unchecked is failed" (reported messages = [notes, "failed"]);
      load "Third";
      check "a survey of the session before a document opened changes nothing"
        (reported (snd (Lsp_session.adopt state (Lsp_session.survey unopened))) = []);
      let state, messages = Lsp_session.adopt state (Lsp_session.survey state) in
      check "unlike one of the session now" (reported messages = [theory "Third", "checked"]);
      let state, messages = Lsp_session.receive state (notification "textDocument/didClose" (Object [
          "textDocument", Object ["uri", String notes]])) in
      check "and unknown once closed" (reported messages = [notes, "unchecked"]);
      let _, messages = Lsp_session.receive state (notification "textDocument/didChange" (Object [
          "textDocument", Object ["uri", String uri; "version", integer 2];
          "contentChanges", Array [Object ["text", String "theory Example where\n"]]])) in
      check "an edited document is reported, and nothing else" (reported messages = [uri, "pending"]));

  run "an edit that keeps a document's imports lets its superseded check finish loading them" (fun () ->
      let library = "theory Library where\nlemma l: shows ⊤ by truth\n" in
      let read name = if Theory_name.to_string name = "Library" then Ok (Source.make ~uri:"file:///theories/Library.grd" ~version:0 library)
        else Error "missing" in
      let authority = Theory_loader.authority base in
      let state = initialize (Lsp_session.create ~authority ~read ~name_of_uri base) in
      let state = open_document state "theory Example where import Library\nlemma t: shows ⊤ by truth\n" in
      let state, job = start state in
      let edited = replace state 2 "theory Example where import Library\nlemma t: shows ⊤ ⇒ ⊤ proof assume h : ⊤ show ⊤ by exact h qed\n" in
      check "the edited document's check is no longer current" (not (Lsp_session.current edited job));
      check "but what it imports is still wanted" (Lsp_session.relevance edited job = Lsp_session.Imports_relevant);
      check "unlike once an import is dropped"
        (Lsp_session.relevance (replace state 2 "theory Example where\nlemma t: shows ⊤ by truth\n") job = Lsp_session.Irrelevant);
      check "or the document is paused"
        (Lsp_session.relevance (fst (Lsp_session.receive edited (request 3 "graded/checking" (Object [
             "textDocument", Object ["uri", String uri]; "action", String "pause"])))) job = Lsp_session.Irrelevant);
      check "or a file it may read changes"
        (Lsp_session.relevance (fst (Lsp_session.receive edited (notification "workspace/didChangeWatchedFiles"
             (Object ["changes", Array [Object ["uri", String "file:///theories/Library.grd"; "type", integer 2]]])))) job
         = Lsp_session.Irrelevant);
      let imports (messages : Graded_wire.Json.t list) = List.filter_map (fun message ->
          if member "method" message <> String "graded/status" then None
          else let params = member "params" message in
            Some (as_string (member "state" params), Option.map encode (member_opt "imports" params))) messages in
      let tally : Lsp_session.imports = {checked = 0; total = 1; current = [Theory_name.of_string "Library"]} in
      let loading = Some (encode (Object ["checked", integer 0; "total", integer 1; "current", Array [String "Library"];
                                          "more", integer 0])) in
      let edited, messages = Lsp_session.importing edited job (Importing tally) in
      check "while the edited document waits, the superseded check's tally names what it is still loading"
        (imports messages = ["pending", loading]);
      check "and the document's status repeats it on a further edit"
        (imports (snd (Lsp_session.receive edited (notification "textDocument/didChange" (Object [
             "textDocument", Object ["uri", String uri; "version", integer 3];
             "contentChanges", Array [Object ["text", String "theory Example where import Library\nlemma u: shows ⊤ by truth\n"]]]))))
         = ["pending", loading]);
      check "but not once a file the check reads has changed"
        (snd (Lsp_session.importing (fst (Lsp_session.receive edited (notification "workspace/didChangeWatchedFiles"
             (Object ["changes", Array [Object ["uri", String "file:///theories/Library.grd"; "type", integer 2]]])))) job (Importing tally))
         = []);
      (* As the transport does, the superseded check stops once its imports
         have loaded, before its document's own commands. *)
      let imported = Atomic.make false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> Atomic.get imported)} in
      let outcome = Lsp_session.run ~control ~on_imported:(fun () -> Atomic.set imported true) job ~read in
      check "its imports loaded and were published before it stopped"
        (Atomic.get imported && List.exists (fun (observed : Theory_loader.observation) ->
             Theory_name.to_string observed.name = "Library" && Option.is_some observed.outcome) (Theory_loader.observations authority));
      let edited, messages = Lsp_session.finish edited outcome in
      check "the superseded check publishes nothing" (not (List.exists (fun message ->
          member_opt "method" message = Some (String "textDocument/publishDiagnostics")) messages));
      let edited, job, messages = match Lsp_session.next edited with
        | state, Some job, messages -> state, job, messages
        | _ -> failwith "expected a pending check" in
      check "and once it has finished, the next check starts with no tally of its own yet"
        (imports messages = ["checking", None]);
      let state, _ = Lsp_session.finish edited (Lsp_session.run job ~read) in
      check "and the next check takes its imports from the cache and checks the new text"
        (match Lsp_session.documents state with
         | [{status = Checked {held = Whole checked | Without_results checked; _}; _}] -> Source.version checked.document.source = 2
         | _ -> false));

  run "a buffer with its file's text checks the file's own source, and is still answered at its own version" (fun () ->
      let disk = ref (Source.make ~uri ~version:0 good) in
      let read name = if Theory_name.to_string name = "Example" then Ok !disk else Error "missing" in
      let state = initialize (Lsp_session.create ~authority:(Theory_loader.authority base) ~read ~name_of_uri base) in
      let state = open_document state good in
      let document () = List.hd (Lsp_session.documents state) in
      check "the document checks the file's source" ((document ()).source == !disk && Source.version (document ()).buffer = 1);
      let state, job = start state in
      let state, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      let versions name = List.filter_map (fun message ->
          if member_opt "method" message = Some (String name) then Some (as_integer (member "version" (member "params" message)))
          else None) messages in
      check "its diagnostics, status and progress name the buffer's version"
        (versions "textDocument/publishDiagnostics" = [1] && versions "graded/status" = [1] && versions "graded/progress" = [1]);
      check "its checked entry is the file's"
        (match (List.hd (Lsp_session.documents state)).status with
         | Checked {held = Whole checked | Without_results checked; _} -> checked.document.source == !disk
         | _ -> false);
      check_eq "and its proof state is the buffer's" ~show:encode (Object ["version", integer 1; "state", String "checked"])
        (let result = member "result" (response state "graded/goals" position) in
         Object ["version", member "version" result; "state", member "state" result]);
      let failing = "theory Example where\nlemma wrong: shows p by truth\n" in
      let state = replace state 2 failing in
      check "an edited buffer checks its own text" ((List.hd (Lsp_session.documents state)).source == (List.hd (Lsp_session.documents state)).buffer);
      disk := Source.make ~uri ~version:0 failing;
      let state, _ = Lsp_session.receive state (notification "workspace/didChangeWatchedFiles"
          (Object ["changes", Array [Object ["uri", String uri; "type", integer 2]]])) in
      check "and the file's source again once saved" ((List.hd (Lsp_session.documents state)).source == !disk);
      let state, job = start state in
      let state, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      let published = List.find (fun message -> member_opt "method" message = Some (String "textDocument/publishDiagnostics")) messages in
      check "its own failure is published on the buffer, at its version, as its own"
        (as_integer (member "version" (member "params" published)) = 2
         && (match as_array (member "diagnostics" (member "params" published)) with
             | [diagnostic] -> not (contains (as_string (member "message" diagnostic)) "imported theory")
                               && as_integer (member "line" (member "start" (member "range" diagnostic))) = 1
             | _ -> false));
      let on_lemma = Object ["textDocument", Object ["uri", String uri]; "position", Object ["line", integer 1; "character", integer 6]] in
      check "and its goals report it" (as_string (member "state" (member "result" (response state "graded/goals" on_lemma))) = "failed"));

  run "a file touched without a change of text leaves its retained outcome current" (fun () ->
      let reported messages = List.concat_map (fun message ->
          if member_opt "method" message <> Some (String "graded/theories") then []
          else List.map (fun theory -> as_string (member "uri" theory), as_string (member "state" theory))
              (as_array (member "theories" (member "params" message)))) messages in
      let library = "file:///theories/Library.grd" in
      let text = ref "theory Library where\nlemma l: shows ⊤ by truth\n" in
      let read name = if Theory_name.to_string name = "Library" then Ok (Source.make ~uri:library ~version:0 !text) else Error "missing" in
      let authority = Theory_loader.authority base in
      ignore (Theory_loader.shared_load authority ~read (Theory_name.of_string "Library"));
      let state, messages = Lsp_session.receive (Lsp_session.create ~authority ~read ~name_of_uri base)
          (request 0 "initialize" (Object ["capabilities", Object []])) in
      check "the retained outcome is reported" (reported messages = [library, "checked"]);
      let touched state = Lsp_session.receive state (notification "workspace/didChangeWatchedFiles"
          (Object ["changes", Array [Object ["uri", String library; "type", integer 2]]])) in
      let state, messages = touched state in
      check "a touch changes nothing" (reported messages = []);
      text := !text ^ "lemma m: shows ⊤ by truth\n";
      let state, messages = touched state in
      check "a changed text outdates it" (reported messages = [library, "outdated"]);
      text := "theory Library where\nlemma l: shows ⊤ by truth\n";
      let _, messages = touched state in
      check "and the text restored makes it current again" (reported messages = [library, "checked"]));

  run "graded/check checks a closed theory once no open document waits, and goes on beside an edited one" (fun () ->
      let states = ref [] and asked = ref 0 in
      let seen messages = List.iter (fun message ->
          let params () = member "params" message in
          match member_opt "method" message with
          | Some (String "graded/theories") ->
              List.iter (fun theory -> let uri = as_string (member "uri" theory) in
                          states := (uri, as_string (member "state" theory)) :: List.remove_assoc uri !states)
                (as_array (member "theories" (params ())))
          | Some (String "graded/checks") -> asked := as_integer (member "total" (params ()))
          | _ -> ()) messages in
      let state_of name = List.assoc_opt ("file:///theories/" ^ name ^ ".grd") !states in
      let texts = ["Library", "theory Library where\nlemma l: shows ⊤ by truth\n";
                   "Top", "theory Top where import Library\nlemma t: shows ⊤ by truth\n";
                   "Orphan", "theory Orphan where import Missing\n"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) texts with
        | Some text -> Ok (Source.make ~uri:("file:///theories/" ^ Theory_name.to_string name ^ ".grd") ~version:0 text)
        | None -> Error "missing" in
      let receive state message = let state, messages = Lsp_session.receive state message in seen messages; state, messages in
      let ask state id name = let state, messages = receive state (request id "graded/check" (Object ["names", Array [String name]])) in
        state, List.find (fun message -> member_opt "id" message = Some (integer id)) messages in
      let next state = let state, check, messages = Lsp_session.next_background state in seen messages; state, check in
      let finish state outcome = let state, messages = Lsp_session.finish_background state outcome in seen messages; state, messages in
      let state = initialize (Lsp_session.create ~authority:(Theory_loader.authority base) ~read ~name_of_uri base) in
      let state = open_document state good in
      let state, reply = ask state 1 "Top" in
      check_eq "a closed theory is not refused" ~show:encode (Object ["refused", Array []]) (member "result" reply);
      check "but reported waiting, and counted" (state_of "Top" = Some "pending" && !asked = 1);
      let _, reply = ask state 2 "Example" in
      check "an open one is checked as its document instead, uncounted"
        (member "result" reply = Object ["refused", Array []] && !asked = 1);
      let _, reply = ask state 3 "Absent" in
      check_eq "a theory that cannot be read is refused by name, with why, and not counted" ~show:encode
        (Array [Object ["name", String "Absent"; "message", String "The theory Absent cannot be read: Missing."]])
        (member "refused" (member "result" reply));
      check "and not counted" (!asked = 1);
      check "nothing is checked while an open document waits" (Option.is_none (snd (next state)));
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let state, captured = next state in
      check "then the closed theory is checked" (Option.is_some captured && state_of "Top" = Some "checking");
      check "and may go on while no open document waits" (Lsp_session.background_current state);
      let edited = replace state 2 "theory Example where\n" in
      check "and while an edited one waits, which is checked beside it, sharing what both load"
        (Lsp_session.background_current edited && (match Lsp_session.next edited with _, Some _, _ -> true | _ -> false));
      let state, _ = finish state (Lsp_session.run_background (Option.get captured) ~read) in
      check "a checked theory and its imports are reported" (state_of "Top" = Some "checked" && state_of "Library" = Some "checked");
      let state, _ = ask state 4 "Orphan" in
      let state, orphan = next state in
      let _, messages = finish state (Lsp_session.run_background (Option.get orphan) ~read) in
      check "a theory whose import is missing is unknown, and the reason logged"
        (state_of "Orphan" = Some "unchecked" && List.exists (fun message ->
             member_opt "method" message = Some (String "window/logMessage")
             && contains (as_string (member "message" (member "params" message))) "Orphan could not be checked") messages));

  run "graded/checkCancel withdraws the closed theories asked for, which return to their earlier states" (fun () ->
      let states = ref [] and counts = ref [] in
      let seen messages = List.iter (fun message ->
          let params () = member "params" message in
          match member_opt "method" message with
          | Some (String "graded/theories") ->
              List.iter (fun theory -> let uri = as_string (member "uri" theory) in
                          states := (uri, as_string (member "state" theory)) :: List.remove_assoc uri !states)
                (as_array (member "theories" (params ())))
          | Some (String "graded/checks") ->
              counts := (as_integer (member "done" (params ())), as_integer (member "total" (params ()))) :: !counts
          | _ -> ()) messages in
      let state_of name = List.assoc_opt ("file:///theories/" ^ name ^ ".grd") !states in
      let texts = ["Library", "theory Library where\nlemma l: shows ⊤ by truth\n";
                   "Top", "theory Top where import Library\nlemma t: shows ⊤ by truth\n";
                   "Other", "theory Other where\nlemma o: shows ⊤ by truth\n"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) texts with
        | Some text -> Ok (Source.make ~uri:("file:///theories/" ^ Theory_name.to_string name ^ ".grd") ~version:0 text)
        | None -> Error "missing" in
      let receive state message = let state, messages = Lsp_session.receive state message in seen messages; state, messages in
      let ask state name = fst (receive state (request 1 "graded/check" (Object ["names", Array [String name]]))) in
      let next state = let state, check, messages = Lsp_session.next_background state in seen messages; state, check in
      let finish state outcome = let state, messages = Lsp_session.finish_background state outcome in seen messages; state in
      let state = initialize (Lsp_session.create ~authority:(Theory_loader.authority base) ~read ~name_of_uri base) in
      let state = ask state "Library" in
      let state, captured = next state in
      let state = finish state (Lsp_session.run_background (Option.get captured) ~read) in
      check "a checked theory is reported" (state_of "Library" = Some "checked");
      check_eq "and a finished batch counted whole" ~show:(fun (d, t) -> Printf.sprintf "%d of %d" d t) (1, 1) (List.hd !counts);
      let state = ask (ask (ask state "Top") "Other") "Library" in
      check_eq "each theory asked for is counted" ~show:(fun (d, t) -> Printf.sprintf "%d of %d" d t) (0, 3) (List.hd !counts);
      let state, captured = next state in
      check "the theories asked for are checked together"
        (state_of "Top" = Some "checking" && state_of "Other" = Some "checking" && state_of "Library" = Some "checking");
      let state, messages = receive state (request 2 "graded/checkCancel" (Object [])) in
      check_eq "cancelling answers null" ~show:encode Null
        (member "result" (List.find (fun message -> member_opt "id" message = Some (integer 2)) messages));
      check "the withdrawn theories return to their earlier states"
        (state_of "Top" = Some "unchecked" && state_of "Other" = Some "unchecked" && state_of "Library" = Some "checked");
      check_eq "and the count is cleared" ~show:(fun (d, t) -> Printf.sprintf "%d of %d" d t) (0, 0) (List.hd !counts);
      check "the running check is to stop" (not (Lsp_session.background_current state));
      let stop = ref false in
      let stopped = Search_control.start {Search_control.default with cancelled = (fun () -> !stop)} in
      stop := true;
      let state = finish state (Lsp_session.run_background ~control:stopped (Option.get captured) ~read) in
      check "and is not asked for again" (Option.is_none (snd (next state)) && state_of "Top" = Some "unchecked"));

  run "a closed importer stays current while its import's checked content is unchanged, and is outdated after" (fun () ->
      let reports = ref [] in
      let seen messages = List.iter (fun message ->
          if member_opt "method" message = Some (String "graded/theories") then
            List.iter (fun theory -> reports := (as_string (member "uri" theory), theory) :: List.remove_assoc (as_string (member "uri" theory)) !reports)
              (as_array (member "theories" (member "params" message)))) messages in
      let field name uri = Option.bind (List.assoc_opt uri !reports) (fun theory ->
          Option.map as_string (member_opt name theory)) in
      let theory name = "file:///theories/" ^ name ^ ".grd" in
      let library_text = "theory Library where\nlemma l: shows ⊤ by truth\n" in
      let texts = ["Library", library_text; "Middle", "theory Middle where import Library\nlemma m: shows ⊤ by truth\n";
                   "Top", "theory Top where import Middle\nlemma t: shows ⊤ by truth\n"] in
      let read name = match List.assoc_opt (Theory_name.to_string name) texts with
        | Some text -> Ok (Source.make ~uri:(theory (Theory_name.to_string name)) ~version:0 text)
        | None -> Error "missing" in
      let receive state message = let state, messages = Lsp_session.receive state message in seen messages; state in
      let rec check_all state = match Lsp_session.next state with
        | state, None, messages -> seen messages; state
        | state, Some job, messages ->
            seen messages;
            let state, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
            seen messages; check_all state in
      let opened name version text = notification "textDocument/didOpen" (Object [
          "textDocument", Object ["uri", String (theory name); "version", integer version; "languageId", String "graded";
                                  "text", String text]]) in
      let state = initialize (Lsp_session.create ~authority:(Theory_loader.authority base) ~read ~name_of_uri base) in
      let state = check_all (receive state (opened "Top" 1 (List.assoc "Top" texts))) in
      check "the closed theories are checked" (field "state" (theory "Middle") = Some "checked"
                                               && field "state" (theory "Library") = Some "checked");
      let state = receive state (notification "textDocument/didClose" (Object ["textDocument", Object ["uri", String (theory "Top")]])) in
      (* Library is opened and checked again with the text Middle was checked against. *)
      let state = check_all (receive state (opened "Library" 3 library_text)) in
      check "an import checked again with the same content leaves its importer current"
        (field "state" (theory "Middle") = Some "checked");
      let state = check_all (receive state (notification "textDocument/didChange" (Object [
          "textDocument", Object ["uri", String (theory "Library"); "version", integer 4];
          "contentChanges", Array [Object ["text", String (library_text ^ "/// A comment.\nlemma k: shows ⊤ by truth\n")]]]))) in
      check_eq "a changed import outdates its importer" ~show:(Option.value ~default:"none") (Some "outdated") (field "state" (theory "Middle"));
      check "which keeps its verdict and names the import" (field "verdict" (theory "Middle") = Some "checked"
                                                         && field "changed" (theory "Middle") = Some (theory "Library"));
      check "and so does its own importer, outdated through it"
        (field "state" (theory "Top") = Some "outdated" && field "changed" (theory "Top") = Some (theory "Middle"));
      ignore state);

  run "saving an open document does not check it again" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let state, messages = Lsp_session.receive state (notification "workspace/didChangeWatchedFiles"
          (Object ["changes", Array [Object ["uri", String uri; "type", integer 2]]])) in
      check "nothing is invalidated" (messages = []);
      check "and nothing is scheduled" (match Lsp_session.next state with _, None, _ -> true | _ -> false));

  run "workspace URIs encode paths and reject traversal" (fun () ->
      let workspace = Workspace.create (Sys.getcwd ()) in
      let path = Filename.concat (Sys.getcwd ()) "Example.grd" in
      check "URI maps to theory name" (Theory_name.to_string (Workspace.name_of_uri workspace (Workspace.uri_of_path path)) = "Example");
      check "reserved bytes encoded" (Workspace.uri_of_path "/a b/#x" = "file:///a%20b/%23x");
      let rule = "A theory's name is its path beneath the theory root " ^ Unix.realpath (Sys.getcwd ())
                 ^ ": Demo/Example.grd is the theory Demo.Example." in
      invalid_with "outside root rejected" ("This file is outside the theory root, so it has no theory name. " ^ rule)
        (fun () -> Workspace.name_of_uri workspace "file:///Elsewhere.grd");
      invalid_with "traversal rejected"
        ("This document cannot be checked because its path contains \".\" or \"..\" components. " ^ rule)
        (fun () -> Workspace.name_of_uri workspace (Workspace.uri_of_path (Filename.concat (Sys.getcwd ()) "../Example.grd")));
      let refusal path = try ignore (Workspace.name_of_uri workspace (Workspace.uri_of_path path)); "accepted"
        with Invalid_argument message -> message in
      check_eq "a lowercase component is explained with the naming rule" ~show:Fun.id
        ("\"mylist\" cannot be part of a theory name: each directory and file name must start with an uppercase \
          letter and contain only letters, digits, _ and '. " ^ rule)
        (refusal (Filename.concat (Sys.getcwd ()) "mylist.grd"));
      check_eq "a file outside the root is explained with the root" ~show:Fun.id
        ("This file is outside the theory root, so it has no theory name. " ^ rule) (refusal "/Elsewhere.grd");
      check_eq "another extension is explained" ~show:Fun.id
        ("Theory files use the .grd extension. " ^ rule) (refusal (Filename.concat (Sys.getcwd ()) "Example.txt")));

  run "a root reached through a symbolic link names its theories by that link" (fun () ->
      let directory = Unix.realpath (temporary_directory "graded-linked-root-") in
      let physical = Filename.concat directory "Physical" and linked = Filename.concat directory "Linked" in
      Unix.mkdir physical 0o755;
      Out_channel.with_open_bin (Filename.concat physical "Library.grd") (fun channel ->
          output_string channel "theory Library where\nlemma l: shows ⊤ by truth\n");
      Unix.symlink physical linked;
      let workspace = Workspace.create (linked ^ "/./Deeper/..") in
      let uri = Workspace.uri_of_path (Filename.concat linked "Library.grd") in
      check_eq "the root keeps the path it was given, made absolute" ~show:Fun.id linked (Workspace.root workspace);
      check_eq "a closed theory is read under the URI the editor uses" ~show:Fun.id uri
        (match Workspace.read workspace (Theory_name.of_string "Library") with
         | Ok source -> Source.uri source | Error message -> message);
      check "which names the theory" (Theory_name.to_string (Workspace.name_of_uri workspace uri) = "Library");
      check "as does its physical path" (Theory_name.to_string (Workspace.name_of_uri workspace
          (Workspace.uri_of_path (Filename.concat physical "Library.grd"))) = "Library");
      check "the naming rule names the root as configured" (try ignore (Workspace.name_of_uri workspace "file:///Elsewhere.grd"); false
        with Invalid_argument message -> contains message ("theory root " ^ linked ^ ":"));
      check_eq "a destination through the link is beneath the root" ~show:(String.concat ", ")
        [Filename.concat physical "New"] (Workspace.create_parents workspace (Filename.concat linked "New/Theory.grd"));
      check_eq "state is kept beneath the physical root" ~show:Fun.id (Filename.concat physical ".graded/commits")
        (Workspace.state_directory workspace "commits"));

  run "commit destinations stay beneath the root" (fun () ->
      let directory = temporary_directory "graded-destination-" in
      let outside = temporary_directory "graded-destination-outside-" in
      let link = Filename.concat directory "Link" in
      let workspace = Workspace.create directory in
      let root = Unix.realpath directory in
      let refusal path = try ignore (Workspace.create_parents workspace path); "created" with Refusal.Refused {reason = message; _} -> message in
      let escape = root ^ "/New/../../Escape/X.grd" in
      check_eq "a .. component is outside the root" ~show:Fun.id
        (escape ^ ": the destination is outside the theory root") (refusal escape);
      Unix.symlink outside link;
      let linked = root ^ "/Link/Deep/X.grd" in
      check_eq "a symlinked ancestor outside the root is outside it" ~show:Fun.id
        (linked ^ ": the destination is outside the theory root") (refusal linked);
      check "nothing is created outside the root" (Sys.readdir outside = [||] && not (Sys.file_exists (root ^ "/New")));
      check_eq "missing directories beneath the root are created" ~show:(String.concat ", ")
        [root ^ "/Inside"; root ^ "/Inside/Deeper"] (Workspace.create_parents workspace (root ^ "/Inside/Deeper/X.grd")));

  run "a document without a theory name is explained on the document" (fun () ->
      let explanation = "This file is outside the theory root, so it has no theory name." in
      let name_of_uri uri = if uri = "file:///elsewhere/notes.grd" then invalid_arg explanation else name_of_uri uri in
      let state = initialize (Lsp_session.create ~name_of_uri base) in
      let unnamed = "file:///elsewhere/notes.grd" in
      let text = "theory Notes where\nlemma a:\n  shows ⊤\n  by truth\n" in
      let state, messages = Lsp_session.receive state (notification "textDocument/didOpen" (Object [
          "textDocument", Object ["uri", String unnamed; "version", integer 1; "languageId", String "graded"; "text", String text]])) in
      let published = List.find_map (fun message ->
          if member "method" message = String "textDocument/publishDiagnostics" then Some (member "params" message) else None) messages in
      check_eq "the explanation is published on the document" ~show:encode
        (Array [Object ["range", Object ["start", Lsp_json.position {line = 0; character = 0};
                                         "end", Lsp_json.position {line = 0; character = 18}];
                        "severity", integer 1; "source", String "graded"; "code", String "workspace.name";
                        "message", String explanation]])
        (match published with Some params -> member "diagnostics" params | None -> Null);
      check "its status is failed, held with the explanation" (List.exists (fun message -> member "method" message = String "graded/status"
          && member "state" (member "params" message) = String "failed" && member "uri" (member "params" message) = String unnamed
          && member "reason" (member "params" message) = Object ["kind", String "held"; "message", String explanation]) messages);
      check "it is never scheduled" (match Lsp_session.next state with _, None, _ -> true | _ -> false);
      let at = Object ["textDocument", Object ["uri", String unnamed]; "position", Lsp_json.position {line = 1; character = 0}] in
      let goals = response state "graded/goals" at |> member "result" in
      check_eq "proof queries report the failure and its explanation" ~show:encode
        (Array [String "failed"; String explanation]) (Array [member "state" goals; member "message" goals]);
      check "syntax-only folding still works" (as_array (response state "textDocument/foldingRange" at |> member "result") <> []);
      check_eq "hover is empty rather than an error" ~show:encode Null (response state "textDocument/hover" at |> member "result");
      let state, messages = Lsp_session.receive state (notification "textDocument/didChange" (Object [
          "textDocument", Object ["uri", String unnamed; "version", integer 2];
          "contentChanges", Array [Object ["text", String "theory Notes where "]]])) in
      check "an edit republishes the explanation at the new version" (List.exists (fun message ->
          member "method" message = String "textDocument/publishDiagnostics" && member "version" (member "params" message) = integer 2
          && as_array (member "diagnostics" (member "params" message)) <> []) messages);
      let _, messages = Lsp_session.receive state (notification "textDocument/didClose" (Object [
          "textDocument", Object ["uri", String unnamed]])) in
      check "closing clears the explanation" (List.exists (fun message ->
          member "method" message = String "textDocument/publishDiagnostics"
          && member "diagnostics" (member "params" message) = Array []) messages));

  run "workspace aliases resolve even for unsaved nested theories" (fun () ->
      let alias = Filename.concat (temporary_directory "graded-workspace-alias-") "alias" in
      Unix.symlink (Sys.getcwd ()) alias;
      let workspace = Workspace.create alias in
      let path = Filename.concat alias "NewDirectory/Unsaved.grd" in
      check "alias preserves logical theory identity"
        (Theory_name.to_string (Workspace.name_of_uri workspace (Workspace.uri_of_path path)) = "NewDirectory.Unsaved"));

  run "semantic tokens refresh after checking and accept the client reply" (fun () ->
      let capabilities = Object ["capabilities", Object ["workspace", Object [
          "semanticTokens", Object ["refreshSupport", Bool true]]]] in
      let state = fst (Lsp_session.receive (initial ()) (request 0 "initialize" capabilities)) in
      let state, job = start (open_document state good) in
      let state, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      let refresh = List.find (fun message -> member_opt "method" message = Some (String "workspace/semanticTokens/refresh")) messages in
      let state, replies = Lsp_session.receive state (Object ["jsonrpc", String "2.0"; "id", member "id" refresh; "result", Null]) in
      check "client reply is accepted silently" (replies = []);
      let state, job = start (replace state 2 good) in
      let _, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      check "subsequent checks refresh again" (List.exists (fun message -> member_opt "method" message = Some (String "workspace/semanticTokens/refresh")) messages));

  run "unexpected request exceptions become internal errors without ending the session" (fun () ->
      let name_of_uri uri = if uri = "file:///theories/Broken.grd" then raise Not_found else name_of_uri uri in
      let state = initialize (Lsp_session.create ~name_of_uri base) |> fun state -> open_document state good in
      let broken = Object ["textDocument", Object ["uri", String "file:///theories/Broken.grd"];
          "position", Lsp_json.position {line = 0; character = 0}] in
      let state, replies = Lsp_session.receive state (request 7 "textDocument/hover" broken) in
      check_eq "the request is answered with InternalError and the exception text" ~show:encode
        (Object ["code", integer (-32603); "message", String "Internal error while handling textDocument/hover: Not_found."])
        (match replies with [reply] -> member "error" reply | _ -> Null);
      let _, replies = Lsp_session.receive state (notification "textDocument/didOpen" (Object [
          "textDocument", Object ["uri", String "file:///theories/Broken.grd"; "version", integer 1; "text", String good]])) in
      check_eq "a notification logs the internal error" ~show:encode
        (String "Internal error while handling textDocument/didOpen: Not_found.")
        (match replies with [log] -> member "message" (member "params" log) | _ -> Null);
      check "other documents keep being served" (match Lsp_session.next state with _, Some _, _ -> true | _ -> false));

  run "a broken invariant or an exhausted stack answers only its request, and cancellation propagates" (fun () ->
      let failing raise_ = Lsp_session.create ~name_of_uri:(fun uri ->
          if uri = "file:///theories/Broken.grd" then raise_ () else name_of_uri uri) base |> initialize in
      let broken = Object ["textDocument", Object ["uri", String "file:///theories/Broken.grd"];
          "position", Lsp_json.position {line = 0; character = 0}] in
      let _, replies = Lsp_session.receive (failing (fun () -> Internal_error.violated "an injected fault"))
          (request 7 "textDocument/hover" broken) in
      check_eq "the request is answered with InternalError, not as invalid parameters" ~show:encode
        (Object ["code", integer (-32603);
                 "message", String "Internal error while handling textDocument/hover: internal invariant violated: an injected fault."])
        (match replies with [reply] -> member "error" reply | _ -> Null);
      let session = failing (fun () -> raise Stack_overflow) in
      let session, replies = Lsp_session.receive session (request 8 "textDocument/hover" broken) in
      check_eq "an exhausted stack is answered as a failed request saying so" ~show:encode
        (Object ["code", integer (-32803);
                 "message", String "Handling textDocument/hover stopped: the stack was exhausted: the input is nested too deeply."])
        (match replies with [reply] -> member "error" reply | _ -> Null);
      check "the session answers the next request"
        (match Lsp_session.receive session (request 9 "shutdown" Null) with
         | _, [reply] -> member_opt "error" reply = None | _ -> false);
      check "cancellation is not answered as an internal error"
        (match Lsp_session.receive (failing (fun () -> raise Control_exception.Cancelled)) (request 10 "textDocument/hover" broken) with
         | _ -> false | exception Control_exception.Cancelled -> true));

  run "a broken invariant in a check is that document's internal diagnostic" (fun () ->
      let state = initialize (initial ()) |> fun state ->
        open_document state "theory Example where import Other \n" in
      let state, job = start state in
      let _, messages = Lsp_session.finish state
          (Lsp_session.run job ~read:(fun _ -> Internal_error.violated "an injected fault")) in
      let published = List.find (fun message ->
          member "method" message = String "textDocument/publishDiagnostics") messages |> member "params" in
      check "the diagnostic is internal and describes the broken invariant"
        (match as_array (member "diagnostics" published) with
         | [item] -> member "code" item = String "internal.exception"
                     && contains (as_string (member "message" item)) "internal invariant violated: an injected fault"
         | _ -> false));

  run "an exhausted stack or memory in a check is that document's resource diagnostic, and the session continues" (fun () ->
      let state = initialize (initial ()) |> fun state ->
        open_document state "theory Example where import Other \n" in
      let state, job = start state in
      let state, messages = Lsp_session.finish state (Lsp_session.run job ~read:(fun _ -> raise Stack_overflow)) in
      let published = List.find (fun message ->
          member "method" message = String "textDocument/publishDiagnostics") messages |> member "params" in
      check_eq "the diagnostic names the stack's limit" ~show:encode
        (Object ["code", String "resource.stack_exhausted";
                 "message", String "Checking stopped because the stack was exhausted: the input is nested too deeply. \
                                    Other documents are unaffected; edit or recheck this document to try again."])
        (match as_array (member "diagnostics" published) with
         | [item] -> Object ["code", member "code" item; "message", member "message" item]
         | _ -> Null);
      check_eq "the status becomes failed, saying that checking crashed and why" ~show:encode
        (Object ["kind", String "crashed"; "message", String "Checking stopped because the stack was exhausted: the input is nested too deeply. \
                                                              Other documents are unaffected; edit or recheck this document to try again."])
        (List.find (fun message -> member "method" message = String "graded/status"
                                   && member "state" (member "params" message) = String "failed") messages |> member "params" |> member "reason");
      let state, _ = Lsp_session.receive state (notification "textDocument/didOpen" (Object [
          "textDocument", Object ["uri", String "file:///theories/Second.grd"; "version", integer 1;
                                  "languageId", String "graded";
                                  "text", String "theory Second where\nlemma truth: shows ⊤ by truth\n"]])) in
      let state, job = start state in
      let _, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      check "the session checks another document" (List.exists (fun message ->
          member "method" message = String "graded/status"
          && member "uri" (member "params" message) = String "file:///theories/Second.grd"
          && member "state" (member "params" message) = String "checked") messages);
      let _, messages = Lsp_session.finish state (Lsp_session.run job ~read:(fun _ -> raise Out_of_memory)) in
      check "running out of memory is that document's resource diagnostic, not the server's end"
        (List.exists (fun message ->
             member "method" message = String "textDocument/publishDiagnostics"
             && (match as_array (member "diagnostics" (member "params" message)) with
                 | [item] -> member "code" item = String "resource.memory_exhausted"
                 | _ -> false)) messages));

  run "the outline and highlighting of a checked document follow an edit before it is checked again" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, _, _ = check_with_progress state in
      let document = Object ["textDocument", Object ["uri", String uri]] in
      let outline state = member "result" (response state "textDocument/documentSymbol" document) in
      let tokens state = as_array (member "data" (member "result" (response state "textDocument/semanticTokens/full" document))) in
      let lines state = List.map (fun symbol -> member "line" (member "start" (member "range" (member "location" symbol))))
          (as_array (outline state)) in
      let checked_lines = lines state and checked_tokens = tokens state in
      (* A blank line typed above the lemma moves it down by one line. *)
      let state = replace state 2 ("theory Example where\n\n" ^ String.sub good 21 (String.length good - 21)) in
      check "the edited document is not yet checked" (match Lsp_session.next state with _, Some _, _ -> true | _ -> false);
      check_eq "the outline is the checked one, located in the edited text" ~show:encode
        (Array (List.map (fun line -> integer (as_integer line + 1)) checked_lines)) (Array (lines state));
      (* Semantic tokens are relative: decode each to its absolute line. *)
      let absolute tokens =
        let rec decode line = function
          | delta :: column :: length :: kind :: modifiers :: rest ->
              let line = line + as_integer delta in
              (line, as_integer column, as_integer length, as_integer kind, as_integer modifiers) :: decode line rest
          | _ -> [] in
        decode 0 tokens in
      let below_header (line, column, length, kind, modifiers) =
        ((if line > 0 then line + 1 else line), column, length, kind, modifiers) in
      check "the highlighting keeps every token's classification, those below the blank line a line further down"
        (List.map below_header (absolute checked_tokens) = absolute (tokens state)));

  run "a check whose domain cannot start fails its document, and an edit checks it again" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, job = start state in
      let state, messages = Lsp_session.finish state (Lsp_session.failed_check job (Failure "no domain")) in
      check "the status becomes failed" (List.exists (fun message ->
          member "method" message = String "graded/status" && member "state" (member "params" message) = String "failed") messages);
      let state = replace state 2 good in
      check "an edit checks the document again" (match Lsp_session.next state with _, Some _, _ -> true | _ -> false));

  run "an unexpected checking exception fails only its own document" (fun () ->
      let state = initialize (initial ()) |> fun state ->
        open_document state "theory Example where import Other \n" in
      let state, job = start state in
      let state, messages = Lsp_session.finish state (Lsp_session.run job ~read:(fun _ -> raise Exit)) in
      let published = List.find (fun message ->
          member "method" message = String "textDocument/publishDiagnostics") messages |> member "params" in
      check_eq "the crash is reported as an internal diagnostic" ~show:encode (String "internal.exception")
        (match as_array (member "diagnostics" published) with [item] -> member "code" item | _ -> Null);
      check "the status becomes failed" (List.exists (fun message ->
          member "method" message = String "graded/status" && member "state" (member "params" message) = String "failed") messages);
      check_eq "proof queries report the failure" ~show:encode (String "failed")
        (response state "graded/goals" (Object ["textDocument", Object ["uri", String uri];
             "position", Lsp_json.position {line = 0; character = 0}]) |> member "result" |> member "state");
      let state = replace state 2 good in
      let state, job = start state in
      let _, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
      check "an edit checks the document again" (List.exists (fun message ->
          member "method" message = String "graded/status" && member "state" (member "params" message) = String "checked") messages));

  run "a malformed frame is explained before the server exits" (fun () ->
      let stdout, stdin, stderr = Unix.open_process_args_full lsp
          [|lsp; "--root"; Sys.getcwd ()|] (Unix.environment ()) in
      output_string stdin "Content-Length: many\r\n\r\n{}";
      close_out stdin;
      let log = In_channel.input_all stderr in
      ignore (In_channel.input_all stdout);
      let status = Unix.close_process_full (stdout, stdin, stderr) in
      check_eq "the server exits with status 1" ~show:(function Unix.WEXITED n -> string_of_int n | _ -> "signal")
        (Unix.WEXITED 1) status;
      check ("the diagnostic stream explains the exit: " ^ log)
        (contains log "graded_lsp: a malformed message frame was received"));

  run "an oversized frame is skipped and the connection continues" (fun () ->
      let stdout, stdin, stderr = Unix.open_process_args_full lsp
          [|lsp; "--root"; Sys.getcwd ()|] (Unix.environment ()) in
      let frame json = Graded_wire.Framing.encode (encode json) in
      output_string stdin ("Content-Length: " ^ string_of_int (16 * 1024 * 1024 + 1) ^ "\r\n\r\n");
      output_string stdin (String.make (16 * 1024 * 1024 + 1) 'x');
      output_string stdin (frame (request 1 "initialize" (Object ["capabilities", Object []])));
      output_string stdin (frame (request 2 "shutdown" Null));
      output_string stdin (frame (notification "exit" Null));
      close_out stdin;
      let replies = Graded_wire.Framing.feed (Graded_wire.Framing.create ~max_body:(16 * 1024 * 1024) ())
          (In_channel.input_all stdout) |> List.map (fun body -> Graded_wire.Json.parse body) in
      ignore (In_channel.input_all stderr);
      let status = Unix.close_process_full (stdout, stdin, stderr) in
      check_eq "the server exits normally" ~show:(function Unix.WEXITED n -> string_of_int n | _ -> "signal")
        (Unix.WEXITED 0) status;
      check "the oversized message is refused as an invalid request" (List.exists (fun reply ->
          member_opt "error" reply <> None && member "id" reply = Null
          && member "code" (member "error" reply) = integer (-32600)) replies);
      check "the next message is still answered" (List.exists (fun reply ->
          member_opt "id" reply = Some (integer 1) && member_opt "result" reply <> None) replies));

  run "a failure in an imported theory is anchored at the import clause that brings it in" (fun () ->
      let disk name = match Theory_name.to_string name with
        | "Middle" -> Ok (Source.make ~uri:"file:///theories/Middle.grd" ~version:0 "theory Middle where import Bottom \n")
        | "Bottom" -> Ok (Source.make ~uri:"file:///theories/Bottom.grd" ~version:0
                            "theory Bottom where\nlemma broken: shows ⊥ by truth\n")
        | _ -> Error "no such theory" in
      let diagnostic ~related text =
        let capabilities = if related then Object ["textDocument", Object ["publishDiagnostics", Object ["relatedInformation", Bool true]]]
          else Object [] in
        let state = fst (Lsp_session.receive (initial ()) (request 0 "initialize" (Object ["capabilities", capabilities]))) in
        let state, job = start (open_document state text) in
        let state, messages = Lsp_session.finish state (Lsp_session.run job ~read:disk) in
        let published = List.find (fun message -> member "method" message = String "textDocument/publishDiagnostics") messages in
        state, (match member "diagnostics" (member "params" published) |> as_array with [item] -> item | _ -> failwith "expected one diagnostic") in
      let clause line first last = Object ["start", Lsp_json.position {line; character = first};
                                            "end", Lsp_json.position {line; character = last}] in
      let state, direct = diagnostic ~related:false "theory Example where import Bottom \n" in
      check_eq "a direct import is the anchor" ~show:encode (clause 0 28 34) (member "range" direct);
      let message = member "message" direct |> as_string in
      let prefix = "Imported theory Bottom does not check (Bottom.grd:2:" in
      check ("the message names the theory and its location: " ^ message) (String.starts_with ~prefix message);
      check "without the capability no related information is sent" (member_opt "relatedInformation" direct = None);
      check_eq "proof queries report the anchored failure" ~show:encode (String message)
        (response state "graded/goals" (Object ["textDocument", Object ["uri", String uri];
             "position", Lsp_json.position {line = 0; character = 0}]) |> member "result" |> member "diagnostic" |> member "message");
      let _, transitive = diagnostic ~related:true "theory Example where import Middle \n" in
      check_eq "an indirect import anchors at the clause that brings it in" ~show:encode (clause 0 28 34) (member "range" transitive);
      let message = member "message" transitive |> as_string in
      check ("the message names both theories: " ^ message)
        (String.starts_with ~prefix:"Imported theory Middle depends on Bottom, which does not check (Bottom.grd:2:" message);
      check_eq "related information keeps the original location" ~show:encode (String "file:///theories/Bottom.grd")
        (match as_array (member "relatedInformation" transitive) with
         | first :: _ -> member "uri" (member "location" first) | [] -> Null));

  run "code actions offer precise quick fixes for the diagnostics in the requested range" (fun () ->
      let checked text =
        let state = initialize (initial ()) |> fun state -> open_document state text in
        let state, job = start state in
        let state, messages = Lsp_session.finish state (Lsp_session.run job ~read) in
        let diagnostics = List.concat_map (fun message ->
            if member "method" message = String "textDocument/publishDiagnostics" then as_array (member "diagnostics" (member "params" message))
            else []) messages in
        state, diagnostics in
      let actions state (first_line, first) (last_line, last) =
        response state "textDocument/codeAction" (Object ["textDocument", Object ["uri", String uri];
            "range", Object ["start", Lsp_json.position {line = first_line; character = first};
                             "end", Lsp_json.position {line = last_line; character = last}];
            "context", Object ["diagnostics", Array []; "only", Array [String "quickfix"]]]) |> member "result" |> as_array in
      let summary action =
        let change = List.hd (as_array (member "documentChanges" (member "edit" action))) in
        let edit = List.hd (as_array (member "edits" change)) in
        Printf.sprintf "%s @ %s %s -> %S" (as_string (member "title" action)) (as_string (member "uri" (member "textDocument" change)))
          (encode (member "range" edit)) (as_string (member "newText" edit)) in
      let show = String.concat "; " in
      let expect name text ~at expected =
        let state, diagnostics = checked text in
        let found = actions state at at in
        check_eq name ~show expected (List.map summary found);
        List.iter (fun action -> check_eq (name ^ ": the action names its diagnostic") ~show:encode
            (Array diagnostics) (member "diagnostics" action)) found;
        state in
      let range line first last = encode (Object ["start", Lsp_json.position {line; character = first};
                                                  "end", Lsp_json.position {line; character = last}]) in
      let fact = expect "an unknown fact offers the nearest fact"
          "theory Example where\nlemma reflexive: shows ⊤ by truth\nlemma use: shows ⊤ by exact reflexiv\n" ~at:(2, 30)
          ["Replace reflexiv with reflexive @ " ^ uri ^ " " ^ range 2 28 36 ^ " -> \"reflexive\""] in
      check_eq "actions outside the requested range are omitted" ~show:encode (Array []) (Array (actions fact (0, 0) (0, 5)));
      ignore (expect "an unknown method offers the nearest method"
          "theory Example where\nlemma use: shows ⊤ by truht\n" ~at:(1, 22)
          ["Replace truht with truth @ " ^ uri ^ " " ^ range 1 22 27 ^ " -> \"truth\""]);
      ignore (expect "an unknown locale offers the nearest locale"
          "theory Example where\nlocale Origin = fixes n : nat assumes zero: n = Zero where\nend\ncontext Origni where\nend\n" ~at:(3, 3)
          ["Replace Origni with Origin @ " ^ uri ^ " " ^ range 3 8 14 ^ " -> \"Origin\""]);
      ignore (expect "a misspelt constant in a failed command offers the constant"
          "theory Example where\ndef f : nat where f = Zeroo\n" ~at:(1, 5)
          ["Replace Zeroo with Zero @ " ^ uri ^ " " ^ range 1 22 27 ^ " -> \"Zero\""]);
      ignore (expect "an unknown fact transformation is not an unknown fact"
          "theory Example where\nlemma reflexive: shows ⊤ by truth\nlemma use: shows ⊤ by exact reflexive[symetric]\n" ~at:(2, 38) []);
      ignore (expect "a missing qed is inserted where the parser expected it"
          "theory Example where\nlemma a: shows ⊤\nproof\n  show ⊤ by truth\nlemma b: shows ⊤ by truth\n\n" ~at:(3, 17)
          ["Insert qed @ " ^ uri ^ " " ^ range 3 17 17 ^ " -> \"\\nqed\""]);
      ignore (expect "a hint of a checked document offers its fix"
          "theory Example where\ndef plus : prop → prop → prop where plus p q = (p ∨ q)\n" ~at:(1, 50)
          ["Remove the parentheses @ " ^ uri ^ " " ^ range 1 47 48 ^ " -> \"\""]);
      (* 𝜎 and 𝐶 are one character but two UTF-16 code units each, so a column after them is two more than its character index. *)
      let astral = "theory Example where\ndef plus : prop → prop → prop where /* 𝜎 𝐶 */ plus p q = (p ∨ q)\n" in
      let state, hints = checked astral in
      check_eq "a diagnostic after astral characters is placed in UTF-16 code units" ~show:string_of_int 59
        (match hints with
         | hint :: _ -> as_integer (member "character" (member "start" (member "range" hint)))
         | [] -> -1);
      check_eq "a quick fix after astral characters edits the same UTF-16 range" ~show:show
        ["Remove the parentheses @ " ^ uri ^ " " ^ range 1 59 60 ^ " -> \"\""]
        (List.map summary (actions state (1, 61) (1, 61))));

  run "the fix-all source action applies every fix of the file's hints in one edit" (fun () ->
      let text = "theory Example where\ndef plus : prop → prop → prop where plus p q = (p ∨ q)\ndef times : prop → prop → prop where times p q = (p ∧ q)\n" in
      let state = initialize (initial ()) |> fun state -> open_document state text in
      let state, job = start state in
      let state, _ = Lsp_session.finish state (Lsp_session.run job ~read) in
      let actions only = response state "textDocument/codeAction" (Object ["textDocument", Object ["uri", String uri];
          "range", Object ["start", Lsp_json.position {line = 1; character = 47}; "end", Lsp_json.position {line = 1; character = 47}];
          "context", Object (["diagnostics", Array []] @ (match only with None -> [] | Some kinds -> ["only", Array (List.map (fun kind -> String kind) kinds)]))])
                          |> member "result" |> as_array in
      let kinds found = List.map (fun action -> as_string (member "kind" action)) found in
      check_eq "only the requested kinds are offered" ~show:(String.concat ",") ["source.fixAll"] (kinds (actions (Some ["source"])));
      check_eq "a quick-fix request leaves out source actions" ~show:(String.concat ",") ["quickfix"] (kinds (actions (Some ["quickfix"])));
      let found = actions (Some ["source.fixAll"]) in
      check_eq "one action is offered" ~show:(String.concat ",") ["source.fixAll"] (kinds found);
      let edits = List.concat_map (fun action -> List.concat_map (fun change -> as_array (member "edits" change))
                                      (as_array (member "documentChanges" (member "edit" action)))) found in
      check_eq "it removes the opening and closing parenthesis of both definitions" ~show:string_of_int 4 (List.length edits);
      check "the unfiltered request offers it beside the quick fixes" (List.mem "source.fixAll" (kinds (actions None))
                                                                      && List.mem "quickfix" (kinds (actions None))));

  run "a quick fix for an import failure edits the imported theory" (fun () ->
      let bottom_uri = "file:///theories/Bottom.grd" in
      let state = initialize (initial ()) in
      let state = open_document state "theory Example where import Bottom \n" in
      let state = fst (Lsp_session.receive state (notification "textDocument/didOpen" (Object [
          "textDocument", Object ["uri", String bottom_uri; "version", integer 7; "languageId", String "graded";
                                  "text", String "theory Bottom where\nlemma reflexive: shows ⊤ by truth\nlemma use: shows ⊤ by exact reflexiv\n"]]))) in
      let rec settle state = match Lsp_session.next state with
        | state, Some job, _ -> settle (fst (Lsp_session.finish state (Lsp_session.run job ~read)))
        | state, None, _ -> state in
      let state = settle state in
      let found = response state "textDocument/codeAction" (Object ["textDocument", Object ["uri", String uri];
          "range", Object ["start", Lsp_json.position {line = 0; character = 28}; "end", Lsp_json.position {line = 0; character = 28}];
          "context", Object ["diagnostics", Array []]]) |> member "result" |> as_array in
      check_eq "the edit targets the imported source and its open version" ~show:encode
        (Array [Object ["uri", String bottom_uri; "version", integer 7]])
        (Array (List.map (fun action -> member "textDocument" (List.hd (as_array (member "documentChanges" (member "edit" action))))) found)));

  run "a proof query answers over the session as it arrived, edits after it notwithstanding" (fun () ->
      let state = initialize (initial ()) |> fun state -> open_document state good in
      let state, job = start state in
      let state = fst (Lsp_session.finish state (Lsp_session.run job ~read)) in
      let hover = request 9 "textDocument/hover" position in
      let expected = snd (Lsp_session.receive state hover) in
      match Lsp_session.deferred state hover with
      | None -> failwith "a hover is not deferred"
      | Some (state, answer) ->
          let edited = replace state 2 "theory Example where\n" in
          check_eq "the deferred answer is the one the session gave when it arrived" ~show:(fun messages -> encode (Array messages))
            expected (answer ~cancelled:(fun () -> false));
          check "an edit, and a request that replays no proof, are not deferred"
            (Option.is_none (Lsp_session.deferred state (notification "textDocument/didChange" (Object [])))
             && Option.is_none (Lsp_session.deferred edited (request 10 "textDocument/documentSymbol"
                                                               (Object ["textDocument", Object ["uri", String uri]])))));

  (* A library of a declaring theory and its importer, each open and
     checked. Positions are found by the text of their line. *)
  let library_uri = "file:///theories/Library.grd" and user_uri = "file:///theories/User.grd" in
  let library ~label = "/// About [`keep`].\ntheory Library where\n\n\
      /// A copy; see [`keep.def`]. We keep it.\ndef keep : prop → prop where\n  keep p = p\n\n\
      notation kept : prefix \"◇\" at 999 = keep\n\n\
      class keeper α where\n  kept_value : α\n\n\
      lemma other: shows q ⇒ q proof fix q assume " ^ label ^ " : q show q by exact " ^ label ^ " qed\n" in
  let library_text = library ~label:"held" and user_text = "theory User where open import Library\n\n\
      lemma plain: shows keep p = p by (rule keep.def)\n\n\
      /// Uses [`Library.keep`].\nlemma both: shows ◇ p = Library.keep p by iprover\n" in
  let opened state (uri, version, text) = fst (Lsp_session.receive state (notification "textDocument/didOpen" (Object [
      "textDocument", Object ["uri", String uri; "version", integer version; "languageId", String "graded"; "text", String text]]))) in
  let settled ?dependants ?(read = read) documents =
    let state = List.fold_left opened (initialize (Lsp_session.create ?dependants ~read ~name_of_uri base)) documents in
    let rec settle state = match Lsp_session.next state with
      | state, Some job, _ -> settle (fst (Lsp_session.finish state (Lsp_session.run job ~read)))
      | state, None, _ -> state in
    settle state in
  let position_of text line needle =
    let content = List.nth (String.split_on_char '\n' text) line in
    let rec find index = if String.sub content index (String.length needle) = needle then index else find (index + 1) in
    let source = Source.make ~uri ~version:1 content in
    Lsp_json.position {(Source.position source (find 0)) with line} in
  let asked uri text line needle = ["textDocument", Object ["uri", String uri]; "position", position_of text line needle] in
  (* Each range as its file, one-based line and text. *)
  let shown texts location =
    let uri = as_string (member "uri" location) in
    let source = Source.make ~uri ~version:1 (List.assoc uri texts) in
    let at field = Source.offset source (Lsp_json.read_position (member field (member "range" location))) in
    Printf.sprintf "%s:%d %s" (Filename.remove_extension (Filename.basename uri))
      ((Source.position source (at "start")).line + 1) (Source.slice (Source.range source (at "start") (at "end"))) in
  let texts = [library_uri, library_text; user_uri, user_text] in
  let both = [library_uri, 1, library_text; user_uri, 4, user_text] in
  let importers ~poll:_ name = if Theory_name.to_string name = "Library" then [Theory_name.of_string "User"] else [] in
  let strings = String.concat " | " in

  run "references come from resolved occurrences and documentation links in every open theory" (fun () ->
      let state = settled [library_uri, 1, library ~label:"keep"; user_uri, 4, user_text] in
      let references ?(declaration = true) uri text line needle =
        response state "textDocument/references"
          (Object (("context", Object ["includeDeclaration", Bool declaration]) :: asked uri text line needle))
        |> member "result" |> as_array |> List.map (shown texts) in
      let expected = ["Library:1 keep"; "Library:5 keep"; "Library:6 keep"; "Library:8 keep"; "User:3 keep"; "User:5 Library.keep"; "User:6 Library.keep"] in
      check_eq "from a use, not the local fact or prose of its name" ~show:strings expected (references user_uri user_text 2 "keep p");
      check_eq "from the declaration's own name" ~show:strings expected (references library_uri library_text 4 "keep");
      check_eq "without the declaration" ~show:strings (List.filter (( <> ) "Library:5 keep") expected)
        (references ~declaration:false user_uri user_text 2 "keep p");
      check_eq "a derived fact is a declaration of its own" ~show:strings ["Library:5 keep"; "Library:4 keep.def"; "User:3 keep.def"]
        (references user_uri user_text 2 "keep.def");
      check_eq "a notation's literal" ~show:strings ["Library:8 kept"; "User:6 ◇"] (references user_uri user_text 5 "◇");
      check_eq "a variable names no declaration" ~show:strings [] (references user_uri user_text 2 "p =");
      let reply = Lsp_session.receive ~cancelled:(fun _ -> true) state (request 42 "textDocument/references"
          (Object (("context", Object ["includeDeclaration", Bool true]) :: asked user_uri user_text 2 "keep p"))) |> snd in
      check_eq "a cancelled request reading every open theory is answered as cancelled" ~show:encode
        (Array [Lsp_json.error (integer 42) Lsp_json.Request_cancelled "The request was cancelled."]) (Array reply));

  run "a document's highlights tell the declaration from its uses" (fun () ->
      let highlights = response (settled both) "textDocument/documentHighlight" (Object (asked library_uri library_text 5 "keep"))
        |> member "result" |> as_array
        |> List.map (fun highlight -> member "line" (member "start" (member "range" highlight)), member "kind" highlight) in
      check_eq "lines and kinds" ~show:(fun found -> encode (Array (List.map (fun (line, kind) -> Array [line; kind]) found)))
        [integer 0, integer 2; integer 4, integer 3; integer 5, integer 2; integer 7, integer 2] highlights);

  let renamed state uri text line needle name =
    response state "textDocument/rename" (Object (("newName", String name) :: asked uri text line needle)) in
  let refusal reply = match member_opt "error" reply with
    | Some error -> check_eq "the code of a failed request" ~show:encode (integer (-32803)) (member "code" error); as_string (member "message" error)
    | None -> "renamed" in
  (* The texts once a workspace edit is applied, and the versions it names. *)
  let applied reply = List.map (fun change ->
      let uri = as_string (member "uri" (member "textDocument" change)) in
      let edits = as_array (member "edits" change) |> List.map (fun edit ->
          Source.Replace {start = Lsp_json.read_position (member "start" (member "range" edit));
                          stop = Lsp_json.read_position (member "end" (member "range" edit)); text = as_string (member "newText" edit)}) in
      let source = Source.make ~uri ~version:1 (List.assoc uri texts) in
      uri, member "version" (member "textDocument" change), Source.text (Source.change source ~version:2 (List.rev edits)))
      (as_array (member "documentChanges" (member "result" reply))) in

  run "a rename rewrites every resolved name and link, and the result checks" (fun () ->
      let state = settled ~dependants:importers both in
      let prepared = response state "textDocument/prepareRename" (Object (asked user_uri user_text 5 "keep p")) |> member "result" in
      check_eq "the last component is what a new name replaces" ~show:encode (String "keep") (member "placeholder" prepared);
      let results = applied (renamed state user_uri user_text 5 "keep p" "hold") in
      check_eq "each open version" ~show:encode (Array [integer 1; integer 4]) (Array (List.map (fun (_, version, _) -> version) results));
      let text uri = List.find_map (fun (found, _, text) -> if found = uri then Some text else None) results |> Option.get in
      check_eq "the importer" ~show:Fun.id
        "theory User where open import Library\n\nlemma plain: shows hold p = p by (rule hold.def)\n\n\
         /// Uses [`Library.hold`].\nlemma both: shows ◇ p = Library.hold p by iprover\n" (text user_uri);
      check "prose keeps its words" (String.starts_with ~prefix:"/// About [`hold`].\ntheory Library where\n\n/// A copy; see [`hold.def`]. We keep it.\ndef hold :" (text library_uri));
      let after = settled ~dependants:importers [library_uri, 1, text library_uri; user_uri, 1, text user_uri] in
      let outline = response after "textDocument/documentSymbol" (Object ["textDocument", Object ["uri", String user_uri]]) in
      check_eq "both theories check" ~show:string_of_int 2 (List.length (as_array (member "result" outline))));

  run "a rename that could change a meaning is refused with its reason" (fun () ->
      let refused ?dependants ?read ?(documents = both) name fragment =
        let state = settled ?dependants ?read documents in
        let message = refusal (renamed state library_uri library_text 4 "keep" name) in
        check (Printf.sprintf "%s: %s" name message) (contains message fragment) in
      refused "two words" "not a name";
      refused "lemma" "reserved word";
      refused "Hold" "begin with a capital";
      refused "kept" "is written here";
      refused ~documents:[library_uri, 1, library ~label:"keep"] "hold" "Library.grd:13:45: “keep” is written where checking records no occurrence";
      let read_with text name = match Theory_name.to_string name with
        | "Library" -> Ok (Source.make ~uri:library_uri ~version:0 library_text)
        | "User" -> Ok (Source.make ~uri:user_uri ~version:0 text)
        | _ -> Error "missing" in
      let alone = [library_uri, 1, library_text] in
      refused ~dependants:importers ~read:(read_with user_text) ~documents:alone "hold" "User may name";
      check "a closed importer that writes neither name does not stand in the way"
        (Option.is_some (member_opt "result" (renamed
          (settled ~dependants:importers ~read:(read_with "theory User where import Library\n") alone) library_uri library_text 4 "keep" "hold")));
      let state = settled both in
      check "a derived fact is not renamed"
        (contains (refusal (renamed state user_uri user_text 2 "def" "law")) "Library.keep.def is derived from");
      check "a notation is not renamed"
        (contains (refusal (renamed state user_uri user_text 5 "◇" "held")) "Only constants, types and facts");
      let located = "theory Library where\n\nlocale Held =\n    fixes q : prop\n  assumes held: q\nwhere\n  \
                     lemma again: shows q using held by assumption\nend\n\n\
                     interpretation Truth: Held (⊤) by truth\n\nlemma final: shows ⊤ by (rule Truth.again)\n" in
      let message = refusal (renamed (settled [library_uri, 1, located]) library_uri located 6 "again" "once") in
      check ("a fact an interpretation copied is not renamed under its copy: " ^ message)
        (contains message "Library.Truth.again may come from");
      check "a class whose generated names are unused is renamed"
        (Option.is_some (member_opt "result" (renamed state library_uri library_text 9 "keeper" "holder"))));

  (* A server on raw pipes, so that a test decides exactly which bytes
     arrive together. *)
  let with_raw_server action =
    let stdout, stdin, stderr = Unix.open_process_args_full lsp
        [|lsp; "--root"; Sys.getcwd ()|] (Unix.environment ()) in
    let decoder = Graded_wire.Framing.create ~max_body:(16 * 1024 * 1024) () in
    let pending = Queue.create () and buffer = Bytes.create 65536 in
    let rec receive () =
      if not (Queue.is_empty pending) then Queue.pop pending
      else
        match Unix.select [Unix.descr_of_in_channel stdout] [] [] patience with
        | [], _, _ -> failwith (Printf.sprintf "the server sent nothing for %g s" patience)
        | _ ->
            let count = input stdout buffer 0 (Bytes.length buffer) in
            if count = 0 then failwith "the server closed its output";
            List.iter (fun body -> Queue.push (Graded_wire.Json.parse body) pending)
              (Graded_wire.Framing.feed decoder (Bytes.sub_string buffer 0 count));
            receive () in
    (* Every frame is written at once, so the server reads them together. *)
    let send messages =
      output_string stdin (String.concat "" (List.map (fun json ->
          Graded_wire.Framing.encode (Graded_wire.Json.encode ~max_bytes:(16 * 1024 * 1024) json)) messages));
      flush stdin in
    let rec reply id = let message = receive () in
      if member_opt "id" message = Some id && member_opt "method" message = None then message else reply id in
    Fun.protect ~finally:(fun () -> close_out_noerr stdin; ignore (Unix.close_process_full (stdout, stdin, stderr)))
      (fun () -> action ~send ~receive ~reply) in

  run "an unencodable reply fails only its own request" (fun () ->
      with_raw_server (fun ~send ~receive:_ ~reply ->
          send [request 1 "initialize" (Object ["capabilities", Object []])];
          ignore (reply (integer 1));
          (* The reply to an unknown method repeats its name, so a name that
             just fits in a request makes a reply over the size limit. *)
          let limit = 16 * 1024 * 1024 in
          let overhead = String.length (encode (request 7 "" (Object []))) in
          let name = String.make (limit - overhead) 'm' in
          send [request 7 name (Object []); request 8 "shutdown" Null];
          let refused = reply (integer 7) in
          check_eq "the request is answered with an internal error" ~show:encode (integer (-32603))
            (refused |> member "error" |> member "code");
          check ("the error says the reply could not be encoded: " ^ (refused |> member "error" |> member "message" |> as_string))
            (String.starts_with ~prefix:"The reply could not be encoded"
               (refused |> member "error" |> member "message" |> as_string));
          check_eq "the next request is still answered" ~show:encode Null (reply (integer 8) |> member "result");
          send [notification "exit" Null]));

  run "a cancellation read with its request cancels it" (fun () ->
      with_raw_server (fun ~send ~receive ~reply ->
          send [request 1 "initialize" (Object ["capabilities", Object []])];
          ignore (reply (integer 1));
          let uri = Workspace.uri_of_path (Filename.concat (Sys.getcwd ()) "Example.grd") in
          send [notification "textDocument/didOpen" (Object ["textDocument", Object [
              "uri", String uri; "version", integer 1; "languageId", String "graded"; "text", String good]])];
          let rec checked () =
            let message = receive () in
            if member "method" message = String "graded/status" && member "state" (member "params" message) = String "checked" then
              member "generation" (member "params" message)
            else checked () in
          let generation = checked () in
          (* The search and its cancellation arrive in one write, so the
             transport has read the cancellation before the search polls. *)
          send [request 5 "graded/search" (Object ["textDocument", Object ["uri", String uri; "version", integer 1];
                    "position", Lsp_json.position {line = 1; character = 42}; "generation", generation;
                    "query", String "zzzz_nothing"]);
                notification "$/cancelRequest" (Object ["id", integer 5])];
          check_eq "a cancelled search is answered with RequestCancelled" ~show:encode (integer (-32800))
            (reply (integer 5) |> member "error" |> member "code");
          (* A request cancelled while it waits for the replaying domain is
             answered so, though nothing it would run polls. *)
          send [request 6 "textDocument/documentHighlight" (Object ["textDocument", Object ["uri", String uri];
                    "position", Lsp_json.position {line = 1; character = 42}]);
                notification "$/cancelRequest" (Object ["id", integer 6])];
          check_eq "a cancelled highlight is answered with RequestCancelled" ~show:encode (integer (-32800))
            (reply (integer 6) |> member "error" |> member "code");
          send [request 2 "shutdown" Null; notification "exit" Null];
          ignore (reply (integer 2))));

  run "live framed stdio server" (fun () ->
      let module Process = Graded_host.Worker_process in
      let proof_cache = temporary_directory "graded-lsp-proof-cache-" in
      let process = Process.start ~program:lsp
          ~arguments:["--root"; Sys.getcwd (); "--ml-timeout"; string_of_float patience;
                      "--artefacts"; "cache"; "--artefact-cache"; proof_cache] in
      Fun.protect ~finally:(fun () -> Process.close process) (fun () ->
          let deadline = patient_deadline () in
          let send = Process.send ~deadline process and receive () = Process.receive ~deadline process in
          (* A checked document's final graded/progress follows its status,
             so a response is found by its id among the notifications. *)
          let rec reply id = let message = receive () in
            if member_opt "id" message = Some id && member_opt "method" message = None then message else reply id in
          send (request 1 "initialize" (Object ["capabilities", Object []]));
          let capabilities = reply (integer 1) |> member "result" |> member "capabilities" in
          check "server advertises UTF-16" (member "positionEncoding" capabilities = String "utf-16");
          let metadata = capabilities |> member "experimental" |> member "gradedRuntime" in
          check_eq "the server advertises its running frontend" ~show:encode
            (String Frontend_identity.digest) (member "frontendIdentity" metadata);
          check_eq "the server advertises the opened proof cache root" ~show:encode
            (String proof_cache) (member "proofCache" metadata);
          let uri = Workspace.uri_of_path (Filename.concat (Sys.getcwd ()) "Example.grd") in
          send (notification "textDocument/didOpen" (Object ["textDocument", Object [
              "uri", String uri; "version", integer 1; "languageId", String "graded"; "text", String good]]));
          let rec checked remaining =
            if remaining = 0 then failwith "server did not finish checking";
            let message = receive () in
            if member "method" message = String "graded/status" && member "state" (member "params" message) = String "checked" then
              member "generation" (member "params" message)
            else checked (remaining - 1) in
          ignore (checked 20);
          let embedded = {|theory Example where

lemma premise: shows ⊤ by truth

ML Quoted : { val prove : Extension.method_ } = {
  let theorem = @{thm premise}

  let prove _connection _goal = theorem
}

method quoted = Quoted.prove

lemma (at grade I) conclusion: shows ⊤ by quoted


|} in
          send (notification "textDocument/didChange" (Object [
              "textDocument", Object ["uri", String uri; "version", integer 2];
              "contentChanges", Array [Object ["text", String embedded]]]));
          ignore (checked 20);
          let malformed = {|theory Example where
ML Broken : { val prove : Extension.method_ } = {
  let prove connection goal =
    Connection.send connection (Graded_wire.Json.Bool true);
    Kernel.reflexivity connection goal.Extension.context goal.conclusion
}
method broken = Broken.prove
lemma result: shows ⊤ by broken
|} in
          let change version text = send (notification "textDocument/didChange" (Object [
              "textDocument", Object ["uri", String uri; "version", integer version];
              "contentChanges", Array [Object ["text", String text]]])) in
          change 3 malformed;
          let rec failed remaining diagnostic =
            if remaining = 0 then failwith "server did not report the malformed worker";
            let message = receive () in
            let method_ = member "method" message and params = member "params" message in
            let diagnostic = diagnostic || (method_ = String "textDocument/publishDiagnostics"
                && List.exists (fun item -> member "code" item = String "extension.execution")
                     (member "diagnostics" params |> as_array)) in
            if method_ = String "graded/status" && member "state" params = String "failed" then
              check "malformed worker reported at the extension boundary" diagnostic
            else failed (remaining - 1) diagnostic in
          failed 40 false;
          change 4 good;
          ignore (checked 20);
          send (request 2 "shutdown" Null);
          check "shutdown response" (member "result" (reply (integer 2)) = Null);
          send (notification "exit" Null)));

  run "a live server checks a closed theory it is asked to, and reports it" (fun () ->
      let module Process = Graded_host.Worker_process in
      let root = temporary_directory "graded-live-check-" in
      let write name text = Out_channel.with_open_bin (Filename.concat root (name ^ ".grd")) (fun channel -> output_string channel text) in
      write "Library" "theory Library where\nlemma l: shows ⊤ by truth\n";
      write "Top" "theory Top where import Library\nlemma t: shows ⊤ by truth\n";
      let process = Process.start ~program:lsp ~arguments:["--root"; root; "--ml-timeout"; string_of_float patience] in
      Fun.protect ~finally:(fun () -> Process.close process) (fun () ->
          let deadline = patient_deadline () in
          let send = Process.send ~deadline process and receive () = Process.receive ~deadline process in
          let rec reply id = let message = receive () in
            if member_opt "id" message = Some id && member_opt "method" message = None then message else reply id in
          send (request 1 "initialize" (Object ["capabilities", Object []]));
          ignore (reply (integer 1));
          send (request 2 "graded/check" (Object ["names", Array [String "Top"]]));
          check_eq "the theory is not refused" ~show:encode (Object ["refused", Array []]) (member "result" (reply (integer 2)));
          let top = Workspace.uri_of_path (Filename.concat root "Top.grd") in
          let rec reported remaining =
            if remaining = 0 then failwith "the server did not report the theory checked";
            let message = receive () in
            if member_opt "method" message = Some (String "graded/theories")
               && List.exists (fun theory -> member "uri" theory = String top && member "state" theory = String "checked")
                    (as_array (member "theories" (member "params" message))) then ()
            else reported (remaining - 1) in
          reported 20;
          send (request 3 "shutdown" Null);
          ignore (reply (integer 3));
          send (notification "exit" Null)));
  run "a live server finds on disk the closed theories a rename could reach" (fun () ->
      let module Process = Graded_host.Worker_process in
      let root = temporary_directory "graded-live-rename-" in
      let write name text = Out_channel.with_open_bin (Filename.concat root (name ^ ".grd")) (fun channel -> output_string channel text) in
      write "Library" library_text;
      write "Middle" "theory Middle where import Library public\n";
      write "User" "theory User where open import Middle\nlemma plain: shows keep p = p by (rule keep.def)\n";
      write "Apart" "theory Apart where\ndef keep : prop → prop where keep p = p\n";
      let process = Process.start ~program:lsp ~arguments:["--root"; root] in
      Fun.protect ~finally:(fun () -> Process.close process) (fun () ->
          let deadline = patient_deadline () in
          let send = Process.send ~deadline process and receive () = Process.receive ~deadline process in
          let rec until accepts = let message = receive () in if accepts message then message else until accepts in
          let reply id = until (fun message -> member_opt "id" message = Some id && member_opt "method" message = None) in
          send (request 1 "initialize" (Object ["capabilities", Object []]));
          ignore (reply (integer 1));
          let library = Workspace.uri_of_path (Filename.concat root "Library.grd") in
          send (notification "textDocument/didOpen" (Object ["textDocument", Object [
              "uri", String library; "version", integer 1; "languageId", String "graded"; "text", String library_text]]));
          ignore (until (fun message -> member_opt "method" message = Some (String "graded/status")
                                        && member "state" (member "params" message) = String "checked"));
          send (request 2 "textDocument/rename" (Object (("newName", String "hold") :: asked library library_text 4 "keep")));
          let message = refusal (reply (integer 2)) in
          check ("the importer through a re-export, and not the theory apart: " ^ message)
            (String.starts_with ~prefix:"User may name “keep” or “hold” and is not open" message);
          send (request 3 "shutdown" Null);
          ignore (reply (integer 3));
          send (notification "exit" Null)));

  run "protocol theory summaries do not pin evicted proof graphs" (fun () ->
      let authority = Theory_loader.authority ~retention:64 base in
      let read name =
        let name = Theory_name.to_string name in
        if String.starts_with ~prefix:"Summary" name then
          Ok (Source.make ~uri:("file:///" ^ name ^ ".grd") ~version:0
            ("theory " ^ name ^ " where def value : prop where value = ⊤"))
        else Error "missing" in
      let weak = Weak.create 1 in
      let load name = snd (Theory_loader.shared_load ~jobs:1 authority ~read (Theory_name.of_string name) |> success) in
      let summary () =
        let entry = load "Summary0" in
        Weak.set weak 0 (Some entry.theory);
        let state = initialize (Lsp_session.create ~authority ~read ~name_of_uri base) in
        fst (Lsp_session.adopt state (Lsp_session.survey state)) in
      let state = summary () in
      for index = 1 to 100 do ignore (load ("Summary" ^ string_of_int index)) done;
      Domain_cache.clear ();
      Gc.full_major ();
      check "retained UI summaries contain no logical graph ownership" (not (Weak.check weak 0));
      ignore (Sys.opaque_identity state));

  run "every payload the schema describes was sent here, and had its shape" (fun () ->
      List.iter (fun section ->
          List.iter (fun (method_, _) -> check (method_ ^ " was sent and checked") (Hashtbl.mem described method_))
            (as_object (member section schema))) ["notifications"; "results"]);

  run "the request loop's watch reports a turn that kept input waiting, naming what held it" (fun () ->
      (* A clock and a stopped-world total the test advances itself. *)
      let clock = ref 100. and stopped = ref 0. and reports = ref [] in
      let watch = Loop_watch.create ~now:(fun () -> !clock) ~stopped:(fun () -> !stopped) ~threshold:5.
          ~report:(fun text -> reports := text :: !reports) () in
      let pass seconds () = clock := !clock +. seconds in
      (* A long turn that served no input holds no request up. *)
      Loop_watch.stage watch "looking after memory" (pass 9.);
      Loop_watch.wait watch (fun () -> pass 30. (); false);
      check "a long turn without input is not reported" (Loop_watch.reported watch = 0 && Loop_watch.longest watch = 0.);
      (* Input that arrives during a long turn waits for all of it. *)
      Loop_watch.stage watch "following the shared cache" (pass 0.5);
      Loop_watch.stage watch "looking after memory" (fun () -> pass 6. (); stopped := !stopped +. 5.5);
      Loop_watch.wait watch (fun () -> true);
      check "a long turn that input found waiting is reported once" (Loop_watch.reported watch = 1);
      check "the report names the longest stage first and the time the world was stopped"
        (match !reports with
         | [text] ->
             let contains part = let n = String.length part and m = String.length text in
               let rec at i = i + n <= m && (String.sub text i n = part || at (i + 1)) in at 0 in
             contains "6.5 s" && contains "looking after memory 6.0 s, following the shared cache 0.5 s"
             && contains "stopped every domain for 5.5 s"
         | _ -> false);
      (* A message answered in a short turn, after a wait that found input
         only later, holds nothing up. *)
      Loop_watch.wait watch (fun () -> pass 2. (); false);
      Loop_watch.stage watch ~input:true "answering graded/ping" (pass 0.1);
      Loop_watch.wait watch (fun () -> pass 1. (); false);
      check "a short turn is measured and not reported" (Loop_watch.reported watch = 1 && Loop_watch.longest watch = 6.5);
      (* A message read at the start of a turn waits for the stages before it. *)
      Loop_watch.stage watch "looking after memory" (pass 7.);
      Loop_watch.stage watch ~input:true "answering graded/ping" (pass 0.1);
      Loop_watch.wait watch (fun () -> pass 1. (); false);
      check "a turn that answered a message after a long stage is reported" (Loop_watch.reported watch = 2));

  finish ()
