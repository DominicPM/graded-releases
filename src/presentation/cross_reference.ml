[@@@warning "+4"]

(** Uses between declarations; see the interface. *)
open Graded

type user = { theory : Theory_name.t; position : int; entity : Documentation.entity }

type t = {
  users : (string * int, user list ref) Hashtbl.t;
  targets : (string, int list) Hashtbl.t;
  (** The positions of each theory's commands with users. *)
  keys : (string * int, string) Hashtbl.t;
  names : (Theory_name.t, string) Hashtbl.t;
  (** Each theory's name, written once, which every key naming it shares. *)
  lock : Mutex.t;
}

let create () =
  {users = Hashtbl.create 4096; targets = Hashtbl.create 1024; keys = Hashtbl.create 4096;
   names = Hashtbl.create 1024; lock = Mutex.create ()}

(* The caller holds the lock. *)
let name uses theory =
  match Hashtbl.find_opt uses.names theory with
  | Some name -> name
  | None -> let name = Theory_name.to_string theory in Hashtbl.add uses.names theory name; name

(* Each shown command's user, made once, with the places it uses: the
   theories declaring them stay names until the lock is held, where each is
   written once for the whole table. *)
let add uses index theory (checked : Theory_document.Presentation.t) =
  let used = ref [] in
  List.iteri (fun position ((command : Theory_syntax.command), (result : Theory_document.Presentation.result)) ->
      match Entity_index.primary command result.declared with
      | Some entity when Entity_index.shown command.node ->
          let targets = List.filter_map (fun (occurrence : Parser.occurrence) ->
              let used = match occurrence.kind with
                | Constant name -> Entity_index.entity Constant name
                | Fact name -> Entity_index.entity Fact name
                | Type_constructor name | Type_alias (name, _) -> Entity_index.type_entity index name
                | Notation _ | Variable _ | Type_variable _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> None in
              Option.bind used (fun used ->
                  Option.bind (Entity_index.command index used) (fun ((declaring, at) as target) ->
                      if at = position && Theory_name.equal declaring theory then None else Some target))) result.occurrences
            |> List.sort_uniq (fun (left, at) (right, other) ->
                match Theory_name.compare left right with 0 -> Int.compare at other | order -> order) in
          used := ({theory; position; entity}, targets) :: !used
      | _ -> ()) (Entity_index.commands theory checked);
  Mutex.protect uses.lock (fun () ->
      let own = name uses theory in
      List.iter (fun (user, targets) ->
          Hashtbl.replace uses.keys (own, user.position) (Entity_index.key user.entity);
          List.iter (fun (declaring, position) ->
              let declaring = name uses declaring in
              match Hashtbl.find_opt uses.users (declaring, position) with
              | Some users -> users := user :: !users
              | None ->
                  Hashtbl.add uses.users (declaring, position) (ref [user]);
                  Hashtbl.replace uses.targets declaring
                    (position :: Option.value ~default:[] (Hashtbl.find_opt uses.targets declaring)))
            targets) !used)

let in_order users =
  List.sort (fun a b -> compare (Theory_name.to_string a.theory, a.position) (Theory_name.to_string b.theory, b.position)) users

let used_by uses theory position =
  Mutex.protect uses.lock (fun () -> Option.map ( ! ) (Hashtbl.find_opt uses.users (Theory_name.to_string theory, position)))
  |> Option.value ~default:[]
  |> in_order
  |> List.map (fun user -> user.theory, user.entity)

let inline_limit = 48

let asset theory = "assets/uses/" ^ Theory_name.to_string theory ^ ".js"

(* A declaration's toggle and listing are a page's inserts: two for each
   command position. *)
let toggle position = Documentation_snapshot.Inserts.marker (2 * position)

let listing position = Documentation_snapshot.Inserts.marker (2 * position + 1)

let plural count noun = Printf.sprintf "%d %s%s" count noun (if count = 1 then "" else "s")

let inserts uses index theory =
  let name = Theory_name.to_string theory in
  let places = Mutex.protect uses.lock (fun () ->
      List.filter_map (fun position ->
          Option.map (fun key -> position, key) (Hashtbl.find_opt uses.keys (name, position)))
        (List.sort_uniq compare (Option.value ~default:[] (Hashtbl.find_opt uses.targets name)))) in
  List.concat_map (fun (position, key) ->
      let users = used_by uses theory position in
      let count = List.length users in
      let toggle = Html.element "button" ~attributes:["class", "toggle"; "type", "button"; "aria-expanded", "false";
                                                      "aria-controls", "uses:" ^ key]
          (Html.text (Printf.sprintf "Used by %d" count)) in
      let buffer = Html.buffer 1024 in
      let add = Html.add buffer in
      add Html.(markup "<div class=\"expander uses\" id=\"" ++ attribute ("uses:" ^ key) ++ markup "\" hidden>"
                ++ element "div" ~attributes:["class", "label"] (text ("Used by " ^ plural count "declaration"))
                ++ markup "\n<ul>");
      List.iter (fun (user_theory, (user : Documentation.entity)) ->
          Option.iter (fun href ->
              add Html.(element "li"
                          (element "a" ~attributes:["href", href] (element "code" (text (Ident.basename user.name)))
                           ++ (if Theory_name.to_string user_theory = name then empty
                               else element "span" ~attributes:["class", "in"] (text (Theory_name.to_string user_theory))))))
            (Entity_index.href index user))
        (List.filteri (fun position _ -> position < inline_limit) users);
      add (Html.markup "</ul>");
      (* The rest wait in the theory's asset of further users. *)
      if count > inline_limit then
        add (Html.element "button" ~attributes:["class", "button more-uses"; "type", "button"; "data-key", key;
                                                "data-asset", asset theory]
               (Html.text (Printf.sprintf "Show all %d" count)));
      add (Html.markup "</div>\n");
      [2 * position, toggle; 2 * position + 1, Html.contents buffer]) places

let assets index uses =
  let open Graded_wire.Json in
  let grouped = Hashtbl.create 64 in
  Mutex.protect uses.lock (fun () -> Hashtbl.fold (fun place users found -> (place, !users) :: found) uses.users [])
  |> List.iter (fun (((theory, _) as place), users) ->
      if List.length users > inline_limit then
        let key = Mutex.protect uses.lock (fun () -> Hashtbl.find uses.keys place) in
        let rest = List.filteri (fun position _ -> position >= inline_limit) (in_order users) in
        let row (user : user) = Option.map (fun href ->
            Array [String href; String (Ident.basename user.entity.name);
                   String (if Theory_name.to_string user.theory = theory then "" else Theory_name.to_string user.theory)])
            (Entity_index.href index user.entity) in
        Hashtbl.replace grouped theory
          ((key, Array [String key; Array (List.filter_map row rest)]) :: Option.value ~default:[] (Hashtbl.find_opt grouped theory)));
  (* A declaration's further users are bounded by the library's
     declarations, so no one entry comes near a file's bound; a theory's
     asset is written in as many parts as its entries take. *)
  Hashtbl.fold (fun theory entries found ->
      let entries = List.sort (fun (left, _) (right, _) -> String.compare left right) entries
                    |> List.map (fun (_, entry) -> encode ~max_bytes:Site_content.part_bytes entry) in
      Site_content.script_asset ~path:(asset (Theory_name.of_string theory))
        ~before:"window.gradedUses=window.gradedUses||new Map();for(const [key,users] of "
        ~after:")window.gradedUses.set(key,users);\n" entries
      @ found) grouped []
  |> List.sort compare
