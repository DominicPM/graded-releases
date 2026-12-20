[@@@warning "+4"]

(** Read-only printing scopes for publication; see the interface. *)
open Graded

module View = Theory.Presentation
module Names = Map.Make (String)

(* Each theory with the names of the theories it imports. *)
type t = (View.t * string list) Names.t Atomic.t

let create () = Atomic.make Names.empty

(* The first theory added under a name is kept. *)
let add scopes name theory ~imports =
  let key = Theory_name.to_string name in
  let entry = lazy (View.of_theory theory, List.map Theory_name.to_string imports) in
  let rec publish () =
    let found = Atomic.get scopes in
    if not (Names.mem key found || Atomic.compare_and_set scopes found (Names.add key (Lazy.force entry) found)) then
      publish () in
  publish ()

let theory scopes name = Option.map fst (Names.find_opt (Theory_name.to_string name) (Atomic.get scopes))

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

(* Where a transported declaration was first made: a theory that holds it
   although none of its imports does. The copy exists in every theory
   importing one that holds it, so this depends only on the theory and its
   imports, never on which other theories a site has. *)
let first_made scopes entity =
  let theories = Atomic.get scopes in
  let holding name = match Names.find_opt name theories with
    | Some (theory, _) -> holds theory entity
    | None -> false in
  Seq.find_map (fun (_, (theory, imports)) ->
      if holds theory entity && not (List.exists holding imports) then Some theory else None)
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

let release scopes = Atomic.set scopes Names.empty
