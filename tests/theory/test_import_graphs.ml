(* Random acyclic graphs of theories that declare locales, relate them by
   sublocales, reopen each other's locales and interpret them. What an import
   joins is compared with a model written from the documented contract of
   Theory.import, which works on the declarations alone. *)

open Graded
open Check

(* Every locale has one parameter, a proposition [p], and every argument and
   statement is a formula in it. *)
type formula = P | Truth | Falsity | And of formula * formula | Or of formula * formula | Implies of formula * formula

let rec text = function
  | P -> "p"
  | Truth -> "⊤"
  | Falsity -> "⊥"
  | And (a, b) -> Printf.sprintf "(%s ∧ %s)" (text a) (text b)
  | Or (a, b) -> Printf.sprintf "(%s ∨ %s)" (text a) (text b)
  | Implies (a, b) -> Printf.sprintf "(%s ⇒ %s)" (text a) (text b)

let rec at argument = function
  | P -> argument
  | Truth -> Truth
  | Falsity -> Falsity
  | And (a, b) -> And (at argument a, at argument b)
  | Or (a, b) -> Or (at argument a, at argument b)
  | Implies (a, b) -> Implies (at argument a, at argument b)

(* A locale by its full name. What a theory adds to one is a definition of a
   formula, the reflexivity of a formula, or that of an earlier definition. *)
type member = Defines of formula | States of formula | Restates of string

type command =
  | Locale of string
  | Member of {locale : string; name : string; member : member}
  | Sublocale of {source : string; label : string; target : string; argument : formula}
  | Interpretation of {name : string; target : string; argument : formula}

type node = {index : int; imports : (int * bool) list; commands : command list}

let name_of index = Printf.sprintf "T%d" index

let source name imports commands =
  let command = function
    | Locale locale -> Printf.sprintf "locale %s = fixes p : prop\n" (List.nth (String.split_on_char '.' locale) 1)
    | Member {locale; name; member} ->
        Printf.sprintf "context %s where\n  %s\nend\n" locale
          (match member with
           | Defines body -> Printf.sprintf "def %s : prop where %s = %s" name name (text body)
           | States body -> Printf.sprintf "lemma %s: shows %s ⇒ %s by iprover" name (text body) (text body)
           | Restates other -> Printf.sprintf "lemma %s: shows %s ⇒ %s by iprover" name other other)
    | Sublocale {source; label; target; argument} ->
        Printf.sprintf "context %s where\n  sublocale %s: %s (%s) by truth\nend\n" source label target (text argument)
    | Interpretation {name; target; argument} ->
        Printf.sprintf "interpretation %s: %s (%s) by truth\n" (List.nth (String.split_on_char '.' name) 1) target (text argument) in
  Printf.sprintf "theory %s where\n%s%s" name
    (String.concat "" (List.map (fun (index, public) ->
         Printf.sprintf "import %s%s\n" (name_of index) (if public then " public" else "")) imports))
    (String.concat "" (List.map command commands))

(* The theories whose declarations the imports make visible, and all those
   loaded: an import exports its own and those of its public imports. *)
let closure nodes follow imports =
  let rec visit seen index =
    if List.mem index seen then seen
    else List.fold_left visit (index :: seen) (List.filter_map follow (List.nth nodes index).imports) in
  List.fold_left (fun seen (index, _) -> visit seen index) [] imports

let visible nodes = closure nodes (fun (index, public) -> if public then Some index else None)

let loaded nodes = closure nodes (fun (index, _) -> Some index)

let commands nodes indices = List.concat_map (fun index -> (List.nth nodes index).commands) indices

(* The instances of every locale of [known] along the sublocales of [edges],
   from each locale and each interpretation of [known]: a name, the locale
   reached and its argument there. A theory that adds to a locale exports
   the locale with what it added. *)
let instances known edges =
  let rec from prefix locale argument =
    (prefix, locale, argument)
    :: List.concat_map (function
        | Sublocale edge when edge.source = locale ->
            from (prefix ^ "." ^ edge.label) edge.target (at argument edge.argument)
        | Sublocale _ | Locale _ | Member _ | Interpretation _ -> []) edges in
  let locales = List.sort_uniq String.compare (List.filter_map (function
      | Locale locale | Member {locale; _} | Sublocale {source = locale; _} -> Some locale
      | Interpretation _ -> None) known) in
  List.concat_map (fun locale -> List.map (fun instance -> true, instance) (from locale locale P)) locales
  @ List.concat_map (function
      | Interpretation {name; target; argument} -> List.map (fun instance -> false, instance) (from name target argument)
      | Locale _ | Member _ | Sublocale _ -> []) known

type instance = {
  fact : string;
  statement : string;
  definition : string option;  (** the equation of the definition it mentions, which a theory may lack *)
}

(* The facts an import of [indices] must make visible, each with its
   statement: a definition's equation is stated of the locale's constant in a
   locale, and of the interpretation's own constant in an interpretation. *)
let required nodes ~visible ~loaded =
  let known = commands nodes visible in
  List.concat_map (fun (general, (prefix, locale, argument)) ->
      let closed statement = if general then "∀p:prop. " ^ statement else statement in
      let constant name = if general then Printf.sprintf "%s.%s %s" locale name (text argument) else prefix ^ "." ^ name in
      List.filter_map (function
          | Member m when m.locale = locale ->
              let fact, statement, definition = match m.member with
                | Defines body -> m.name ^ ".def", Printf.sprintf "%s ⇔ %s" (constant m.name) (text (at argument body)), None
                | States body -> let body = text (at argument body) in m.name, body ^ " ⇒ " ^ body, None
                | Restates other ->
                    m.name, Printf.sprintf "%s ⇒ %s" (constant other) (constant other),
                    Some ((if general then locale else prefix) ^ "." ^ other ^ ".def") in
              Some {fact = prefix ^ "." ^ fact; statement = closed statement; definition}
          | Member _ | Locale _ | Sublocale _ | Interpretation _ -> None) known)
    (instances known (commands nodes loaded))

(* The names an import of [visible] may have at most: what those theories
   export, and the instances of it along the sublocales of every loaded
   theory, from any loaded locale and from the visible interpretations. *)
let permitted nodes ~visible ~loaded exported =
  let origins = List.filter (function
      | Locale _ -> true
      | Interpretation _ | Member _ | Sublocale _ -> false) (commands nodes loaded)
      @ List.filter (function
          | Interpretation _ -> true
          | Locale _ | Member _ | Sublocale _ -> false) (commands nodes visible) in
  exported @ List.concat_map (fun (_, (prefix, locale, _)) ->
      List.filter_map (fun name ->
          if String.starts_with ~prefix:(locale ^ ".") name then
            let owner = String.length locale in
            Some (prefix ^ String.sub name owner (String.length name - owner))
          else None) exported) (instances origins (commands nodes loaded))

let rec formula random size =
  if size <= 1 then if Random.State.int random 5 = 0 then Truth else P
  else
    let left = 1 + Random.State.int random (size - 1) in
    let a = formula random left and b = formula random (size - left) in
    match Random.State.int random 3 with 0 -> And (a, b) | 1 -> Or (a, b) | _ -> Implies (a, b)

let pick random choices = List.nth choices (Random.State.int random (List.length choices))

let shuffled random items =
  List.map snd (List.sort compare (List.map (fun item -> Random.State.bits random, item) items))

(* Theory [index], after [nodes]. A sublocale runs from a locale to one of a
   lower number, so that there is no cycle. *)
let node random nodes index =
  let imports =
    let chosen = List.filter (fun _ -> Random.State.int random 5 < 2) (List.init index Fun.id) in
    let chosen = if index > 0 && List.is_empty chosen then [Random.State.int random index] else chosen in
    List.map (fun import -> import, Random.State.int random 3 = 0) (shuffled random chosen) in
  let own = Printf.sprintf "%s.L%d" (name_of index) index in
  let known = commands nodes (visible nodes imports) in
  let locales = own :: List.filter_map (function Locale locale -> Some locale | Member _ | Sublocale _ | Interpretation _ -> None) known in
  let number locale = Scanf.sscanf locale "T%d." Fun.id in
  let add commands step =
    let fresh prefix = Printf.sprintf "%s_%d_%d" prefix index step in
    let locale = pick random locales in
    let argument () = formula random (1 + Random.State.int random 3) in
    let command =
      match Random.State.int random 6 with
      | 0 -> Member {locale; name = fresh "d"; member = Defines (argument ())}
      | 1 -> Member {locale; name = fresh "f"; member = States (argument ())}
      | 2 -> (
          match List.filter_map (function
              | Member {locale = other; name; member = Defines _} when other = locale -> Some name
              | Member _ | Locale _ | Sublocale _ | Interpretation _ -> None) (known @ commands) with
          | [] -> Member {locale; name = fresh "f"; member = States (argument ())}
          | definitions -> Member {locale; name = fresh "f"; member = Restates (pick random definitions)})
      | 3 -> Interpretation {name = Printf.sprintf "%s.%s" (name_of index) (fresh "I"); target = locale; argument = at Falsity (argument ())}
      | _ -> (
          match List.filter (fun target -> number target < number locale) locales with
          | [] -> Member {locale; name = fresh "d"; member = Defines (argument ())}
          | targets -> Sublocale {source = locale; label = fresh "S"; target = pick random targets; argument = argument ()}) in
    commands @ [command] in
  {index; imports; commands = List.fold_left add [Locale own] (List.init (2 + Random.State.int random 3) Fun.id)}

let base = lazy (Foundation.create (Bootstrap.create ()))

let checked imports text = (success (check_document ~imports (Lazy.force base) text)).Theory_document.theory

(* The facts of the generated theories: the base's have other names. *)
let facts theory =
  List.filter_map (fun (fact : Theory.fact) ->
      let name = Ident.to_string fact.name in
      if String.length name > 1 && name.[0] = 'T' && name.[1] <> '.' then Some (name, fact) else None) (Theory.facts theory)

let names theory = List.sort_uniq String.compare (List.map fst (facts theory))

let printed theory =
  List.sort compare (List.map (fun (name, (fact : Theory.fact)) ->
      name, List.map (fun theorem -> Printer.string_of_term (Printer.options (Theory.syntax theory)) (Kernel.conclusion theorem)) fact.theorems)
      (facts theory))

let show_names = String.concat ", "

let without removed = List.filter (fun name -> not (List.mem name removed))

(* The required facts a theory lacks. *)
let lacking theory instances = without (names theory) (List.map (fun instance -> instance.fact) instances)

let misstated theory instances =
  let present = facts theory in
  List.filter_map (fun instance ->
      let stated = Option.for_all (fun definition -> List.mem_assoc definition present) instance.definition in
      match List.assoc_opt instance.fact present with
      | Some fact when stated -> (
          let expected = Parser.parse_prop (Theory.syntax theory) instance.statement in
          match fact.theorems with
          | [theorem] when Kernel.alpha_equal (Kernel.conclusion theorem) expected -> None
          | _ -> Some instance.fact)
      | Some _ | None -> None) instances

let graph random size =
  let built = Hashtbl.create size and exported = Hashtbl.create size in
  let nodes = List.fold_left (fun nodes index ->
      let node = node random nodes index in
      let theories imports = List.map (fun (import, _) -> Hashtbl.find built import) imports in
      let name = name_of index in
      let whole = source name node.imports node.commands in
      let story = String.concat "" (List.map (fun node -> source (name_of node.index) node.imports node.commands) (nodes @ [node])) in
      let where = Printf.sprintf "%s of\n%s" name story in
      (match
         (* The join alone, before the theory declares anything. *)
         let joined = checked (theories node.imports) (source name node.imports []) in
         let seen = visible nodes node.imports and all = loaded nodes node.imports in
         let expected = required nodes ~visible:seen ~loaded:all in
         let exports = List.concat_map (Hashtbl.find exported) seen in
         let agrees what expected actual = check_eq (what ^ ", in " ^ where) ~show:show_names expected actual in
         agrees "the join has every instance its contract gives it" [] (lacking joined expected);
         agrees "the join states its instances of what was declared" [] (misstated joined expected);
         agrees "the join has nothing its contract does not give it" []
           (without (permitted nodes ~visible:seen ~loaded:all exports) (names joined));
         agrees "the join has all that its imports export" []
           (without (names joined) exports);
         let reversed = List.rev node.imports in
         check ("the order of imports is immaterial, in " ^ where)
           (printed joined = printed (checked (theories reversed) (source name reversed [])));
         let theory = checked (theories node.imports) whole in
         let nodes = nodes @ [node] in
         let expected = required nodes ~visible:(index :: seen) ~loaded:(index :: all) in
         agrees "a declaration crosses every sublocale, whoever declared it" [] (lacking theory expected);
         agrees "a declaration's instances state what was declared" [] (misstated theory expected);
         Hashtbl.replace exported index (without (names joined) (names theory));
         Hashtbl.replace built index theory
       with
       | () -> ()
       | exception (Failure message | Refusal.Refused {reason = message; _}) -> failwith (message ^ " in " ^ where));
      nodes @ [node]) [] (List.init size Fun.id) in
  ignore (nodes : node list)

let () =
  let random = random_state [|2026; 12; 22|] in
  run "an import joins exactly the instances its contract states" (fun () ->
      for _ = 1 to 12 do graph random 7 done);
  finish ()
