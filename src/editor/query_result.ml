[@@@warning "+4"]

open Graded
open Graded_wire.Json

type span = {
  start : int;
  stop : int;
  token : string;
  entity : (string * string) option;
  expansion : string option;
  variable_type : string option;
}

type rendered =
  | Plain_text of string
  | Spanned of { text : string; spans : span list }

type variable = { name : string; ty : rendered }
type theorem = { proposition : rendered; grade : World.t; hypotheses : rendered list }
type assumption = { name : string; proposition : rendered; grade : World.t }

type goal = {
  variables : variable list;
  assumptions : assumption list;
  locale_facts : int;
  conclusion : rendered;
  bound : World.t;
}

type context = {
  goal_free : bool;
  variables : variable list;
  local_parameters : variable list;
  facts : (string * theorem list) list;
  locale_facts : int;
  current : theorem list;
  chained : theorem list;
  calculation_kind : string;
  calculation : theorem list;
  cases : string option list;
  deferred_goals : int list;
  abbreviations : (string * rendered) list;
  enclosing_claim : rendered option;
}

type observation = { id : int; range : Source.range; phase : string; focused : bool; goal_count : int }

type proof_state =
  | Unobserved
  | Observed of {
      range : Source.range;
      proof_range : Source.range;
      index : int;
      phase : string;
      focused : bool;
      observations : observation list;
      trace_truncated : bool;
      goals : goal list;
      context : context option;
      theorem_grade : World.t option;
    }

type hover = { value : string; range : Source.range }
type completion_data = { uri : string; kind : string; name : string }

type completion_item = {
  label : string;
  kind : int;
  detail : string;
  documentation : string option;
  data : completion_data option;
  range : Source.range;
}

type completion = { incomplete : bool; items : completion_item list }
type symbol = { name : string; kind : int; location : Source.range; container : string option }
type site = { range : Source.range; introduces : bool }

type notation = { name : string; kind : string; text : string; location : Source.range option }
type entity_markdown = { value : string; code_spans : rendered option list }

let optional name encode value = Option.fold ~none:[] ~some:(fun value -> [name, encode value]) value
let or_null encode = Option.fold ~none:Null ~some:encode
let markdown value = Object ["kind", String "markdown"; "value", String value]

let span_json (span : span) =
  Object (["start", integer span.start; "end", integer span.stop; "token", String span.token]
          @ optional "entity" (fun (kind, name) -> Object ["kind", String kind; "name", String name]) span.entity
          @ optional "expansion" (fun text -> String text) span.expansion
          @ optional "type" (fun ty -> String ty) span.variable_type)

let rendered_json = function
  | Plain_text text -> String text
  | Spanned {text; spans} -> Object ["text", String text; "spans", Array (List.map span_json spans)]

let grade_json grade =
  let name = World_name.name grade in
  Object ["label", String name; "world", String name]

let variables_json variables = Array (List.map (fun (variable : variable) ->
    Object ["name", String variable.name; "type", rendered_json variable.ty]) variables)

let goal_json (goal : goal) =
  Object ["variables", variables_json goal.variables;
          "assumptions", Array (List.map (fun (assumption : assumption) -> Object [
              "name", String assumption.name; "proposition", rendered_json assumption.proposition;
              "grade", grade_json assumption.grade]) goal.assumptions);
          "localeFacts", integer goal.locale_facts;
          "conclusion", rendered_json goal.conclusion;
          "grade", String (World_name.name goal.bound)]

let goals_json goals = Array (List.map goal_json goals)

let theorems_json theorems = Array (List.map (fun (theorem : theorem) ->
    Object ["proposition", rendered_json theorem.proposition; "grade", grade_json theorem.grade;
            "hypotheses", Array (List.map rendered_json theorem.hypotheses)]) theorems)

let context_json (context : context) =
  Object ["goalFree", Bool context.goal_free; "variables", variables_json context.variables;
    "localParameters", variables_json context.local_parameters;
    "facts", Array (List.map (fun (name, theorems) -> Object ["name", String name; "theorems", theorems_json theorems])
                         context.facts);
    "localeFacts", integer context.locale_facts;
    "current", theorems_json context.current; "chained", theorems_json context.chained;
    "calculation", Object ["kind", String context.calculation_kind; "theorems", theorems_json context.calculation];
    "cases", Array (List.map (or_null (fun name -> String name)) context.cases);
    "deferredGoals", Array (List.map (fun index -> integer (index + 1)) context.deferred_goals);
    "abbreviations", Array (List.map (fun (name, value) -> Object [
        "name", String ("?" ^ name); "term", rendered_json value]) context.abbreviations);
    "enclosingClaim", or_null rendered_json context.enclosing_claim]

let observation_json (observation : observation) = Object [
    "id", integer observation.id; "range", Lsp_json.range observation.range; "phase", String observation.phase;
    "focused", Bool observation.focused; "goalCount", integer observation.goal_count]

let proof_state_json = function
  | Unobserved -> Object ["goals", Array []; "observations", Array []; "message", String "No proof at this position."]
  | Observed {range; proof_range; index; phase; focused; observations; trace_truncated; goals; context; theorem_grade} ->
      Object (optional "theoremGrade" grade_json theorem_grade
              @ optional "context" context_json context
              @ ["range", Lsp_json.range range; "proofRange", Lsp_json.range proof_range;
                 "observation", integer index; "phase", String phase; "focused", Bool focused;
                 "observations", Array (List.map observation_json observations);
                 "traceTruncated", Bool trace_truncated;
                 "goals", goals_json goals])

let locations_json ranges = Array (List.map Lsp_json.location ranges)

let highlights_json sites = Array (List.map (fun ({range; introduces} : site) ->
    Object ["range", Lsp_json.range range; "kind", integer (if introduces then 3 else 2)]) sites)

let renamed_range_json (range, placeholder) = Object ["range", Lsp_json.range range; "placeholder", String placeholder]

let hover_json = or_null (fun ({value; range} : hover) ->
    Object ["contents", markdown value; "range", Lsp_json.range range])

let completion_data_json (data : completion_data) =
  Object ["uri", String data.uri; "kind", String data.kind; "name", String data.name]

let completion_item_json (item : completion_item) =
  Object (["label", String item.label; "kind", integer item.kind; "detail", String item.detail]
          @ optional "documentation" markdown item.documentation
          @ optional "data" completion_data_json item.data
          @ ["insertText", String item.label;
             "textEdit", Object ["range", Lsp_json.range item.range; "newText", String item.label]])

let completion_json (completion : completion) =
  Object ["isIncomplete", Bool completion.incomplete; "items", Array (List.map completion_item_json completion.items)]

let symbols_json symbols = Array (List.map (fun (symbol : symbol) ->
    Object (["name", String symbol.name; "kind", integer symbol.kind; "location", Lsp_json.location symbol.location]
            @ optional "containerName" (fun container -> String container) symbol.container)) symbols)

let notations_json notations = Array (List.map (fun (notation : notation) ->
    Object (["name", String notation.name; "kind", String notation.kind; "text", String notation.text]
            @ optional "location" Lsp_json.location notation.location)) notations)

let entity_markdown_json = or_null (fun ({value; code_spans} : entity_markdown) ->
    Object ["kind", String "markdown"; "value", String value;
            "codeSpans", Array (List.map (or_null rendered_json) code_spans)])

let documentation_json = or_null markdown
