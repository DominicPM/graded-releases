(** Checked theorems with untrusted branch names. Every operation that keeps a
    name checks it against the rule's structure; none creates a proof. *)
type cases = Continuation of string list | Induction of { predicates : int; branches : Proof_case.t list }
type t = { theorem : Kernel.thm; cases : cases option; general : Kernel.thm option; renamed : (string * string) list }

let make theorem = {theorem; cases = None; general = None; renamed = []}

let restore ~theorem ~cases ~general ~renamed = {theorem; cases; general; renamed}

let case_names value = match value.cases with
  | None -> None
  | Some (Continuation names) -> Some names
  | Some (Induction {branches; _}) -> Some (List.map (fun branch -> branch.Proof_case.name) branches)
let theorems values = List.map (fun value -> Work_budget.step (); value.theorem) values

let compatible names theorem =
  let rec implications premises term =
    match (Syntax.as_implication term) with
    | Some (premise, rest) -> implications (premise :: premises) rest
    | None -> List.rev premises, term in
  let rec spine variables premises term =
    match (Syntax.as_forall term) with
    | Some (variable, body) -> spine (variable :: variables) premises body
    | None -> match (Syntax.as_implication term) with
      | Some (premise, body) -> spine variables (premise :: premises) body
      | None -> variables, List.rev premises, term in
  let variables, premises, result = spine [] [] (Kernel.conclusion theorem) in
  let prefix = List.length premises - List.length names in
  Syntax.term_member result variables && prefix >= 0 &&
  List.for_all (fun (index, premise) ->
      if index < prefix then not (Kernel.is_free_in result premise)
      else
        let _, body = Syntax.strip_forall premise in
        let conditions, conclusion = implications [] body in
        Kernel.term_equal conclusion result && not (List.exists (Kernel.is_free_in result) conditions))
    (List.mapi (fun index premise -> index, premise) premises)

(* A name may repeat only in a run of adjacent branches, which it names as
   one group, as the completed instances of one equation are named. *)
let validate_names names =
  let rec grouped seen = function
    | first :: (second :: _ as rest) when first = second -> grouped seen rest
    | name :: rest -> not (List.mem name seen) && grouped (name :: seen) rest
    | [] -> true in
  if names = [] || List.exists ((=) "") names || not (grouped [] names) then
    Refusal.refuse "case names must be nonempty, and a repeated name must name adjacent branches"

let name_continuation names value =
  validate_names names;
  if not (compatible names value.theorem) then
    Refusal.refuse "case names do not match the continuation rule's alternatives";
  {value with cases = Some (Continuation names)}

(* Locale and proof exports can prepend alternating binders and assumptions.
   Inspect suffixes without manufacturing a theorem for any of them. *)
let induction_shape ~predicates ~branches term =
  let rec find term =
    let shape = try Some (Proof_cases.induction_cases_term ~predicates term) with Refusal.Refused _ -> None in
    match shape with
    | Some shape when List.length shape = List.length branches
        && List.map (fun branch -> branch.Proof_case.premises) shape =
           List.map (fun branch -> branch.Proof_case.premises) branches -> true
    | _ -> match (try Some (snd (Syntax.destruct_forall term)) with Refusal.Refused _ ->
                  try Some (snd (Syntax.destruct_implication term)) with Refusal.Refused _ -> None) with
      | Some body -> find body
      | None -> false in
  find term

let name_cases names value =
  validate_names names;
  if compatible names value.theorem then name_continuation names value else
  let parameters, _ = Syntax.strip_forall (Kernel.conclusion value.theorem) in
  let parameter_count = List.length parameters in
  let rec find predicates =
    if predicates > parameter_count then
      Refusal.refuse "case names require a continuation or induction rule with the same number of branches";
    let branches = try Some (Proof_cases.induction_cases ~predicates value.theorem) with Refusal.Refused _ -> None in
    match branches with
    | Some branches when List.length branches = List.length names ->
        let branches = List.map2 (fun name branch -> {branch with Proof_case.name}) names branches in
        {value with cases = Some (Induction {predicates; branches})}
    | _ -> find (predicates + 1) in
  find 1

let outer_universals theorem = fst (Syntax.strip_forall (Kernel.conclusion theorem))

let name_of variable = fst (Syntax.destruct_variable variable)

let written_name value current =
  match List.find_opt (fun (_, name) -> name = current) value.renamed with
  | Some (written, _) -> written
  | None -> current

(* The cases survive a transformation that keeps the rule's structure. *)
let surviving_cases value theorem = match value.cases with
  | Some (Continuation names) as cases when compatible names theorem -> cases
  | Some (Induction {predicates; branches}) as cases
      when induction_shape ~predicates ~branches (Kernel.conclusion theorem) -> cases
  | _ -> None

let map transform value =
  let theorem = transform value.theorem in
  let renamed = match value.renamed with
    | [] -> []
    | renamed ->
        let names = List.map name_of (outer_universals theorem) in
        List.filter (fun (_, current) -> List.mem current names) renamed in
  {theorem; cases = surviving_cases value theorem; general = None; renamed}

type isolated = { subject : Kernel.thm; others : Kernel.thm list; written : Kernel.term -> string }

(* The name an outer universal has while its value is transformed: it begins
   with a character no source can write, and numbers the universal among
   all those of the values transformed together, so that no transformation
   can name it apart from another variable or mistake it for one, and it is
   recognised afterwards wherever it went. *)
let tag index = "\000" ^ string_of_int index

let tag_index name =
  if String.length name > 1 && name.[0] = '\000' then int_of_string_opt (String.sub name 1 (String.length name - 1)) else None

(* A transformation may take an outer universal as a variable and leave it in
   the result's context rather than quantifying it again: a dictionary that
   its fact's statement quantifies without using, which no later premise
   mentions. Such a variable carries the name the universal was isolated
   under, which no proof has, so it is settled here. One the result neither
   states nor assumes about is only a witness that its type is inhabited, and
   any variable of the proof at that type, the one written as it was if there
   is one, serves as well: the result then needs no more of the proof than it
   had. Where none fits yet, because the type is still to be settled by a
   later fact, it keeps the name it was written with, as the proof's variable
   of that name and type, which it may become, has it; a variable the result
   does state something about is named apart from the proof's variables. *)
let settle_residuals ~fixed ~identity ~written result =
  let isolated variable = Option.is_some (identity (name_of variable)) in
  match List.filter isolated (Kernel.context result) with
  | [] -> result
  | residuals ->
      let stated = Kernel.free_variables (Kernel.conclusion result) @ Kernel.free_variables_of_list (Kernel.hypotheses result) in
      let taken = ref (List.map name_of (fixed @ Kernel.context result @ stated @ outer_universals result)) in
      let replacement variable =
        let fits proof_variable = Kernel.type_equal (Kernel.type_of proof_variable) (Kernel.type_of variable) in
        let named name = Kernel.make_variable (name, Kernel.type_of variable) in
        let mentioned = Syntax.term_member variable stated in
        match if mentioned then [] else List.filter fits fixed with
        | [] when not mentioned -> named (written variable)
        | [] ->
            let rec free name = if List.mem name !taken then free (name ^ "'") else name in
            let name = free (written variable) in
            taken := name :: !taken;
            named name
        | fallback :: _ as fitting ->
            Option.value ~default:fallback (List.find_opt (fun proof_variable -> name_of proof_variable = written variable) fitting) in
      Kernel.instantiate_variables (List.map (fun variable -> replacement variable, Kernel.to_variable variable) residuals) result

let transform ~fixed ?(others = []) ?(cases = true) transformation value =
  let identities = ref [] and count = ref 0 in
  let isolate fact =
    let universals = outer_universals fact.theorem in
    if universals = [] then fact.theorem
    else Logic.rename_outer_universals (List.map (fun variable ->
        let index = !count in
        incr count;
        identities := written_name fact (name_of variable) :: !identities;
        Kernel.make_variable (tag index, Kernel.type_of variable)) universals) fact.theorem in
  let subject = isolate value in
  let others = List.map isolate others in
  let identities = Array.of_list (List.rev !identities) in
  let identity name = match tag_index name with
    | Some index when index < Array.length identities -> Some identities.(index)
    | _ -> None in
  let written variable = Option.value ~default:(name_of variable) (identity (name_of variable)) in
  let result = settle_residuals ~fixed ~identity ~written (transformation {subject; others; written}) in
  (* Each universal that came through is named again as it was written,
     unless the result already has a variable of that name. A variable of the
     proof that the result does not mention is no reason to rename it: a
     parameter opened later and named as the proof's variable is the proof's
     variable, which is how a chained fact about [n] meets the goal's [n]. *)
  let universals = outer_universals result in
  let isolated variable = Option.is_some (identity (name_of variable)) in
  let theorem, renamed =
    if not (List.exists isolated universals) then result, []
    else
      let taken = ref (List.map name_of (Kernel.context result @ Kernel.free_variables (Kernel.conclusion result)
                                         @ Kernel.free_variables_of_list (Kernel.hypotheses result)
                                         @ List.filter (fun variable -> not (isolated variable)) universals)) in
      let named = List.map (fun variable ->
          if not (isolated variable) then variable
          else
            let rec free name = if List.mem name !taken then free (name ^ "'") else name in
            let name = free (written variable) in
            taken := name :: !taken;
            Kernel.make_variable (name, Kernel.type_of variable)) universals in
      Logic.rename_outer_universals named result,
      List.concat (List.map2 (fun variable renamed ->
          if isolated variable && written variable <> name_of renamed then [written variable, name_of renamed] else [])
          universals named) in
  {theorem; cases = (if cases then surviving_cases value theorem else None); general = None; renamed}

let specialise transform value =
  let specialised = map transform value in
  if specialised.theorem == value.theorem then value
  else {specialised with general = Some (Option.value ~default:value.theorem value.general)}

let general theorem values =
  List.find_map (fun value -> Work_budget.step (); if value.theorem == theorem then value.general else None) values
