open Kernel

type entry = { theorem : thm; head : string; pattern : Rule_index.path }
type t = { entries : entry list; index : thm Rule_index.t }

let make entries =
  { entries; index = Rule_index.build (List.map (fun e -> e.pattern, e.theorem) entries) }

let empty = make []
let size rules = List.length rules.entries

let rec consequent term =
  let _, body = Syntax.strip_forall term in
  match Syntax.strip_implications body with
  | [], conclusion -> conclusion
  | _, rest -> consequent rest

let assertion syntax term =
  List.find_map (fun logic -> Option.map snd (Sep_vocabulary.entailment logic term))
    (Sep_vocabulary.registrations syntax)

let same th other =
  th == other || (World.equal (grade th) (grade other)
    && alpha_equal (conclusion th) (conclusion other)
    && List.equal alpha_equal (hypotheses th) (hypotheses other)
    && List.equal alpha_equal (context th) (context other)
    && List.equal String.equal (axiom_dependencies th) (axiom_dependencies other))

let insert entries entry =
  if List.exists (fun old -> same old.theorem entry.theorem) entries then entries else entries @ [entry]

let index ~right_side ~unusable rules theorems =
  let add entries theorem =
    let head rhs = Option.map (fun head -> head, rhs) (Sep_rules.head rhs) in
    match Option.bind (right_side (consequent (conclusion theorem))) head with
    | Some (head, rhs) ->
        let star ~root:_ t = Option.is_none (Sep_rules.head t) in
        insert entries { theorem; head; pattern = Rule_index.path ~star rhs }
    | None -> unusable entries in
  make (List.fold_left add rules.entries theorems)

let add ?(kind = "wp") syntax =
  let unusable _ = Refusal.refuse (kind ^ ": a rule must conclude an entailment into a constant-headed assertion") in
  index ~right_side:(assertion syntax) ~unusable

let replay =
  (* The emitting theory already checked the binary entailment. Its
     registration need not be visible in a consumer reopening the locale.
     The last argument is its transported assertion. Application still
     matches the whole theorem against the goal in the goal's logic. *)
  let right_side term = match Syntax.strip_applications term with
    | _, _ :: _ :: _ -> Some (Syntax.operand term)
    | _ -> None in
  index ~right_side ~unusable:Fun.id

let delete rules theorems =
  make (List.filter (fun e -> not (List.exists (same e.theorem) theorems)) rules.entries)

let difference left right = if left == right then empty else delete left (List.map (fun e -> e.theorem) right.entries)
let same left right =
  List.equal (fun a b -> Syntax.compare_thm a b = 0) (List.map (fun e -> e.theorem) left.entries) (List.map (fun e -> e.theorem) right.entries)
let merge databases = make (List.fold_left (fun acc rules -> List.fold_left insert acc rules.entries) [] databases)

let matching_assertion rules rhs = Rule_index.candidates ~wild:(fun _ -> false) rules.index rhs

let candidates syntax rules goal =
  match rules.entries with
  | [] -> []
  | _ -> match assertion syntax goal with
    | None -> []
    | Some rhs -> matching_assertion rules rhs

let registered_assertion syntax rules goal =
  if rules.entries = [] then None
  else Option.bind (assertion syntax goal) (fun rhs ->
      match Sep_rules.head rhs with
      | Some head when List.exists (fun entry -> entry.head = head) rules.entries -> Some rhs
      | _ -> None)
