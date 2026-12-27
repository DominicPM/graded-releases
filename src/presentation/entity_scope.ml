[@@@warning "+4"]

(** Read-only printing scopes for publication; see the interface. *)
open Graded

module View = Theory.Presentation
module Names = Map.Make (String)

(* Each theory with the names of the theories it imports, and its printing
   scope if a card may be displayed in it: a scope holds the theory's whole
   fact table, which is most of what a library's checking keeps. *)
type entry = { view : View.t option; imports : string list }

type t = { entries : entry Names.t Atomic.t; first : View.t option Atomic.t }

let create () = {entries = Atomic.make Names.empty; first = Atomic.make None}

(* Whether a checked theory has a declaration an interpretation transported:
   a later declaration of the source locale may cross the interpretation in
   a theory importing the one that made it. *)
let holds theory (entity : Documentation.entity) =
  let name = Ident.to_string entity.name in
  (* Only a fact is looked up in the theory. *)
  match[@warning "-4"] entity.kind with
  | Fact -> Option.is_some (View.find_fact theory entity.name)
  | Constant -> Term_alias.mem name (View.syntax theory).aliases
                || Option.is_some (Kernel.constant_type_opt (View.signature theory) name)
  | _ -> true

(* A card of a transported declaration is displayed in the theory of its
   interpretation or in the first theory that made the copy, so those
   theories are kept: one importing no indexed theory, where every
   declaration of a kind {!holds} always affirms is first held; one
   declaring an interpretation; one holding a copy that no import holds. A
   theory in the prelude namespace is kept for the declarations the
   bootstrap supplies. *)
let displays index name ~newly_held ~unindexed =
  Namespace.in_prelude name
  || unindexed
  || List.exists (fun (entity : Documentation.entity) -> entity.kind = Interpretation) (Entity_index.declarations index name)
  || List.exists (fun entity -> Option.is_some (Entity_index.interpretation index entity)) newly_held

(* The facts a kept scope prints cards from: all of a prelude theory's, the
   bootstrap's; otherwise the copies an interpretation transported that the
   theory may be the home of: every copy it holds where it imports no
   indexed theory, and elsewhere those of an interpretation it declares and
   those it holds although no import does. A copy held through an indexed
   import is first held, and displayed, beneath: keeping it in every scope
   above would keep each copy of the ancestry, with what derives it, as
   often as kept scopes hold it. *)
let printed index name view ~newly_held ~unindexed =
  if Namespace.in_prelude name then view
  else begin
    let key = Theory_name.to_string name and held = Hashtbl.create 64 in
    List.iter (fun (entity : Documentation.entity) ->
        if entity.kind = Fact then Hashtbl.replace held (Ident.to_string entity.name) ()) newly_held;
    View.only_facts (fun fact ->
        let entity = {Documentation.kind = Fact; name = fact} in
        Option.is_some (Entity_index.interpretation index entity)
        && (unindexed || Hashtbl.mem held (Ident.to_string fact)
            || match Entity_index.command index entity with
               | Some (declaring, _) -> Theory_name.to_string declaring = key
               | None -> false)) view
  end

let rec update cell replace =
  let found = Atomic.get cell in
  let next = replace found in
  if next == found || Atomic.compare_and_set cell found next then () else update cell replace

(* The first theory added under a name is kept. *)
let add scopes index name theory ~imports =
  let key = Theory_name.to_string name in
  if not (Names.mem key (Atomic.get scopes.entries)) then begin
    let view = View.of_theory theory and newly_held = Theory.newly_held theory in
    let unindexed = let entries = Atomic.get scopes.entries in
      not (List.exists (fun import -> Names.mem (Theory_name.to_string import) entries) imports) in
    let entry = lazy {view = (if displays index name ~newly_held ~unindexed
                              then Some (printed index name view ~newly_held ~unindexed) else None);
                      imports = List.map Theory_name.to_string imports} in
    let rec publish () =
      let found = Atomic.get scopes.entries in
      if not (Names.mem key found || Atomic.compare_and_set scopes.entries found (Names.add key (Lazy.force entry) found)) then
        publish () in
    publish ();
    let earlier = function
      | Some kept when String.compare (Theory_name.to_string (View.name kept)) key <= 0 -> Some kept
      | Some _ | None -> Some view in
    update scopes.first earlier
  end

let theory scopes name = Option.bind (Names.find_opt (Theory_name.to_string name) (Atomic.get scopes.entries)) (fun entry -> entry.view)

let first scopes = Atomic.get scopes.first

(* Where a transported declaration was first made: a kept theory that holds
   it although none of its imports does. A theory holds what an import holds,
   so an import holds it if a kept theory of its ancestry does; the first
   theory a copy is held in is kept, whichever theories import that. The
   copy exists in every theory importing one that holds it, so this depends
   only on the theory and its imports, never on which other theories a site
   has. *)
let first_made scopes entity =
  let theories = Atomic.get scopes.entries in
  let memo = Hashtbl.create 64 in
  let rec holding name = match Hashtbl.find_opt memo name with
    | Some held -> held
    | None ->
        let held = match Names.find_opt name theories with
          | None -> false
          | Some {view = Some theory; _} -> holds theory entity
          | Some {view = None; imports} -> List.exists holding imports in
        Hashtbl.add memo name held;
        held in
  Seq.find_map (fun (_, {view; imports}) ->
      match view with
      | Some theory when holds theory entity && not (List.exists holding imports) -> Some theory
      | Some _ | None -> None)
    (Names.to_seq theories)

(* A theory is its own home; every other kind lives in one. *)
let[@warning "-4"] home scopes index (entity : Documentation.entity) = match entity.kind with
  | Theory -> Option.bind (Documentation.named_theory entity) (theory scopes)
  | _ -> match Entity_index.interpretation index entity with
    | None -> Option.bind (Entity_index.command index entity) (fun (name, _) -> theory scopes name)
    | Some interpretation ->
        Option.bind (Entity_index.command index interpretation) (fun (declaring, _) ->
            (* The interpretation's theory, if the copy is there already,
               and otherwise the first theory, in name order, where the
               copy was made. *)
            match theory scopes declaring with
            | Some found when holds found entity -> Some found
            | Some _ | None -> first_made scopes entity)

let release scopes = Atomic.set scopes.entries Names.empty; Atomic.set scopes.first None
