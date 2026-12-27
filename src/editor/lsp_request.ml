[@@@warning "+4"]

open Graded
open Graded_wire

type position = { uri : string; position : Source.position }
type entity = { uri : string; kind : string; name : string }
type search = { location : position; generation : int; version : int; arguments : Json.t }
type checking_action = Pause | Resume | Recheck
type checking = { uri : string; action : checking_action }
type goals = { location : position; observation : int option; expected_generation : int option; background : bool }

type references = { location : position; include_declaration : bool }
type rename = { location : position; new_name : string }

type (_, _) t =
  | Hover : (position, Query_result.hover option) t
  | Definition : (position, Source.range list) t
  | References : (references, Source.range list) t
  | DocumentHighlight : (position, References.site list) t
  | PrepareRename : (position, Source.range * string) t
  | Rename : (rename, Json.t) t
  | Completion : (position, Query_result.completion) t
  | ResolveCompletion : (Json.t, Json.t) t
  | DocumentSymbols : (string, Query_result.symbol list) t
  | WorkspaceSymbols : (string, Query_result.symbol list) t
  | FoldingRange : (string, Json.t) t
  | SemanticTokens : (string, Json.t) t
  | CodeAction : (Json.t, Json.t) t
  | Syntax : (position, Query_result.notation list) t
  | EntityDefinition : (entity, Source.range list) t
  | EntityDocumentation : (entity, Query_result.entity_markdown option) t
  | Search : (search, Json.t) t
  | Checking : (checking, unit) t
  | Check : (string list, (string * string) list) t
  | CheckCancel : (unit, unit) t
  | Ping : (unit, unit) t
  | Goals : (goals, Goals_reply.t) t

type request = Request : ('parameters, 'reply) t -> request

let of_method = function
  | "textDocument/hover" -> Some (Request Hover)
  | "textDocument/definition" -> Some (Request Definition)
  | "textDocument/references" -> Some (Request References)
  | "textDocument/documentHighlight" -> Some (Request DocumentHighlight)
  | "textDocument/prepareRename" -> Some (Request PrepareRename)
  | "textDocument/rename" -> Some (Request Rename)
  | "textDocument/completion" -> Some (Request Completion)
  | "completionItem/resolve" -> Some (Request ResolveCompletion)
  | "textDocument/documentSymbol" -> Some (Request DocumentSymbols)
  | "workspace/symbol" -> Some (Request WorkspaceSymbols)
  | "textDocument/foldingRange" -> Some (Request FoldingRange)
  | "textDocument/semanticTokens/full" -> Some (Request SemanticTokens)
  | "textDocument/codeAction" -> Some (Request CodeAction)
  | "graded/syntax" -> Some (Request Syntax)
  | "graded/definition" -> Some (Request EntityDefinition)
  | "graded/documentation" -> Some (Request EntityDocumentation)
  | "graded/search" -> Some (Request Search)
  | "graded/checking" -> Some (Request Checking)
  | "graded/check" -> Some (Request Check)
  | "graded/checkCancel" -> Some (Request CheckCancel)
  | "graded/ping" -> Some (Request Ping)
  | "graded/goals" -> Some (Request Goals)
  | _ -> None

let replays : type parameters reply. (parameters, reply) t -> bool = function
  | Hover | Definition | References | DocumentHighlight | PrepareRename | Rename | Completion | CodeAction | Syntax
  | Search | Goals -> true
  | ResolveCompletion | DocumentSymbols | WorkspaceSymbols | FoldingRange | SemanticTokens | EntityDefinition
  | EntityDocumentation | Checking | Check | CheckCancel | Ping -> false

let position_codec = {Codec.encode = Lsp_json.position; decode = Lsp_json.read_position}

let document_uri = {
  Codec.encode = (fun uri -> Json.Object ["uri", Json.String uri]);
  decode = Codec.member "uri" Codec.string;
}

let uri_of = Codec.member "textDocument" document_uri

let position_of json : position =
  {uri = uri_of json; position = Codec.member "position" position_codec json}

let references_of json : references =
  {location = position_of json;
   include_declaration = Codec.member "includeDeclaration" Codec.boolean (Codec.member "context" Codec.json json)}

let rename_of json : rename = {location = position_of json; new_name = Codec.member "newName" Codec.string json}

let entity_of json : entity =
  {uri = uri_of json; kind = Codec.member "kind" Codec.string json; name = Codec.member "name" Codec.string json}

(* A query that is not a string is empty. *)
let workspace_query json =
  match[@warning "-4"] Codec.member "query" Codec.json json with Json.String query -> query | _ -> ""

let search_of json = {
  location = position_of json;
  generation = Codec.member "generation" Codec.integer json;
  version = Codec.member "version" Codec.integer (Codec.member "textDocument" Codec.json json);
  arguments = json;
}

let goals_of json = {
  location = position_of json;
  observation = Codec.optional "observation" Codec.integer json;
  expected_generation = Codec.optional "generation" Codec.integer json;
  background = Json.member_opt "background" json = Some (Json.Bool true);
}

let checking_action = {
  Codec.encode = (fun action -> Json.String (match action with Pause -> "pause" | Resume -> "resume" | Recheck -> "recheck"));
  decode = (fun json -> match Codec.(string.decode) json with
      | "pause" -> Pause | "resume" -> Resume | "recheck" -> Recheck
      | _ -> invalid_arg "The checking action must be pause, resume or recheck.");
}

let decode : type parameters reply. (parameters, reply) t -> Json.t -> parameters = function
  | Hover -> position_of
  | Definition -> position_of
  | References -> references_of
  | DocumentHighlight -> position_of
  | PrepareRename -> position_of
  | Rename -> rename_of
  | Completion -> position_of
  | Syntax -> position_of
  | ResolveCompletion -> Fun.id
  | CodeAction -> Fun.id
  | DocumentSymbols -> uri_of
  | FoldingRange -> uri_of
  | SemanticTokens -> uri_of
  | WorkspaceSymbols -> workspace_query
  | EntityDefinition -> entity_of
  | EntityDocumentation -> entity_of
  | Search -> search_of
  | Checking -> fun json -> ({uri = uri_of json; action = Codec.member "action" checking_action json} : checking)
  | Check -> Codec.member "names" (Codec.list Codec.string)
  | CheckCancel -> ignore
  | Ping -> ignore
  | Goals -> goals_of

let refused_json refused =
  Json.Object ["refused", Json.Array (List.map (fun (name, message) ->
      Json.Object ["name", Json.String name; "message", Json.String message]) refused)]

let encode : type parameters reply. (parameters, reply) t -> reply -> Json.t = function
  | Hover -> Query_result.hover_json
  | Definition -> Query_result.locations_json
  | References -> Query_result.locations_json
  | DocumentHighlight -> Query_result.highlights_json
  | PrepareRename -> Query_result.renamed_range_json
  | Rename -> Fun.id
  | EntityDefinition -> Query_result.locations_json
  | Completion -> Query_result.completion_json
  | DocumentSymbols -> Query_result.symbols_json
  | WorkspaceSymbols -> Query_result.symbols_json
  | Syntax -> Query_result.notations_json
  | EntityDocumentation -> Query_result.entity_markdown_json
  | ResolveCompletion -> Fun.id
  | FoldingRange -> Fun.id
  | SemanticTokens -> Fun.id
  | CodeAction -> Fun.id
  | Search -> Fun.id
  | Goals -> Goals_reply.encode
  | Checking -> fun () -> Json.Null
  | Check -> refused_json
  | CheckCancel -> fun () -> Json.Null
  | Ping -> fun () -> Json.Null
