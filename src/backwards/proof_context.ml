[@@@warning "+4"]

(** Every context edge records its proof-producing export operation. *)
type extension =
  | Scoped
  | Fixed of Kernel.term
  | Assumed of Kernel.term
  | Proven of Kernel.thm list
  | Defined of Kernel.term * Kernel.term * Kernel.term
  | Obtained of (Kernel.term * Kernel.thm) list

module Names = Stdlib.Set.Make (String)
module Charged_name = struct
  type t = string
  let compare left right = Work_budget.step (); String.compare left right
end
module Local_names = Stdlib.Set.Make (Charged_name)
module Facts = Stdlib.Map.Make (Charged_name)
module Table = Stdlib.Hashtbl.Make (String)

(* Everything a query needs is maintained as bindings are added, so extending
   a context, building a goal from it or validating a theorem against it costs
   in proportion to what changes rather than to everything the context holds. *)
type t = {
  signature : Kernel.signature;
  variables : Kernel.term list;
  parameters : Kernel.term list;
  (** The variables introduced by {!fix} since the root, in order, outside
      every detached block. *)
  detached : bool;
  (** Inside a free-standing block entered with {!detach}. *)
  facts : Fact_value.t list Facts.t;
  shown : (string * Fact_value.t list) list;
  (** [facts] with every shadowed binding relabelled [""]. *)
  listed : (string * Kernel.thm list) list;
  (** [shown] with the annotations dropped. *)
  entries : (string * Kernel.thm) list;
  (** [shown] expanded into labelled theorems. A new binding is prepended, so
      successive goals share the entries of every earlier binding. *)
  visible : Names.t;
  (** The labels of [shown] other than [""]. *)
  conclusions : Term_set.t;
  (** Conclusions of every bound fact, including shadowed ones. *)
  hypotheses : Term_set.t;
  (** Hypotheses of every bound fact. Together with [conclusions] and the
      current facts, these are exactly what a validated theorem may use. *)
  dependencies : Term_set.t;
  (** [hypotheses] that are no bound fact's conclusion: the logical
      dependencies a goal lists without a source-level name. *)
  bound : World.t;
  local_labels : Local_names.t;
  current : Fact_value.t list;
  parent : (t * extension) option;
  origin : t option;
  (** The root of the extension chain, or [None] for a root itself. *)
}

let record_facts c values =
  List.fold_left (fun c value ->
      let th = value.Fact_value.theorem in
      let conclusion = Kernel.conclusion th in
      let conclusions = Term_set.add conclusion c.conclusions in
      let hypotheses, dependencies = List.fold_left (fun (hypotheses, dependencies) h ->
          Term_set.add h hypotheses, if Term_set.mem h conclusions then dependencies else Term_set.add h dependencies)
          (c.hypotheses, c.dependencies) (Kernel.hypotheses th) in
      {c with conclusions; hypotheses; dependencies = Term_set.remove conclusion dependencies}) c values

let expand bindings =
  List.concat_map (fun (name, values) -> List.map (fun value -> name, value.Fact_value.theorem) values) bindings

let listing bindings = List.map (fun (name, values) -> name, Fact_value.theorems values) bindings

(* Binding a label already visible shadows the older binding, which keeps its
   proofs under the empty label. Only shadowing revisits earlier bindings. *)
let bind c name values =
  let shadowing = name <> "" && Names.mem name c.visible in
  let shown = if shadowing
    then List.map (fun (label, values) -> (if label = name then "" else label), values) c.shown
    else c.shown in
  let entries = expand [name, values] @ (if shadowing then expand shown else c.entries) in
  let listed = (name, Fact_value.theorems values) :: (if shadowing then listing shown else c.listed) in
  record_facts {c with facts = Facts.add name values c.facts; shown = (name, values) :: shown; entries; listed;
                       visible = if name = "" then c.visible else Names.add name c.visible} values

let variables c = c.variables
let bound c = c.bound
let parameters c = c.parameters
let values c = c.shown
let find_values c name = if name = "this" then Some c.current else Facts.find_opt name c.facts
let current_values c = c.current
let facts c = c.listed
let hypotheses c = Term_set.elements c.hypotheses
let find c name = Option.map Fact_value.theorems (find_values c name)
let current c = Fact_value.theorems c.current
let locally_bound c name = name = "this" || Local_names.mem name c.local_labels
let root c = match c.origin with None -> c | Some root -> root

let goal c w =
  let current = current c in
  (* Derived facts may share a hypothesis such as a conjunction that has been
     split into several named results. Keep that logical dependency even when
     it has no source-level name. Enclosing reconstruction must discharge it. *)
  let dependencies = List.fold_left (fun set th ->
      List.fold_left (fun set h -> if Term_set.mem h c.conclusions then set else Term_set.add h set) set (Kernel.hypotheses th))
      c.dependencies current in
  let dependencies = List.fold_left (fun set th -> Term_set.remove (Kernel.conclusion th) set) dependencies current in
  let this = List.map (fun th -> "this", th) current in
  (* The entries come last and are shared, not copied, so that a context
     created from this goal with this one as its base inherits them. *)
  let asl = if Term_set.is_empty dependencies then this @ c.entries
    else
      let assume = Kernel.assume ~context:(Kernel.Context.of_terms c.variables) in
      this @ List.map (fun p -> "", assume p) (Term_set.elements dependencies) @ c.entries in
  (* Lexical variables retain introduction order, whereas tactic contexts
     are sets represented by sorted lists. Their merge operations require
     this normalization at the boundary. *)
  Tactics.{ctx = Syntax.variable_set c.variables; w; bound = c.bound; asl; ambient = []}

(* The checks {!Tactics.finalise} makes against [goal c], answered from the
   maintained sets instead of a rebuilt goal. *)
let validate c th =
  if not (Admission.admits c.signature th) then
    Refusal.refuse "proof: theorem refers to declarations outside this signature";
  let available h =
    Term_set.mem h c.conclusions || Term_set.mem h c.hypotheses
    || List.exists (fun value -> let fact = value.Fact_value.theorem in
         Kernel.alpha_equal h (Kernel.conclusion fact) || List.exists (Kernel.alpha_equal h) (Kernel.hypotheses fact)) c.current in
  if not (List.for_all available (Kernel.hypotheses th)) then
    Refusal.refuse "proof: the theorem depends on an assumption outside this context";
  if not (List.for_all (fun v -> Syntax.term_member v c.variables) (Kernel.context th)) then
    Refusal.refuse "proof: the theorem uses a variable outside this context";
  if not (World.leq (Kernel.grade th) c.bound) then
    Refusal.refuse "proof: the theorem exceeds the enclosing grade allowance"

let poll control = Option.iter Search_control.poll control

let empty signature (g : Tactics.goal) =
  {signature; variables = g.ctx; parameters = []; detached = false; facts = Facts.empty; shown = []; listed = []; entries = []; visible = Names.empty;
   conclusions = Term_set.empty; hypotheses = Term_set.empty; dependencies = Term_set.empty;
   bound = g.bound; local_labels = Local_names.empty; current = []; parent = None; origin = None}

(* Group labelled theorems by label in order of first appearance, restoring
   the annotations supplied for them. *)
let group ?control values asl =
  let wanted = List.fold_left (fun names (name, _) -> Names.add name names) Names.empty asl in
  let remaining = Table.create (Names.cardinal wanted) in
  List.iter (fun (name, values) ->
      if Names.mem name wanted && not (Table.mem remaining name) then Table.add remaining name values) values;
  let annotated name th =
    let rec take prefix = function
      | [] -> Fact_value.make th
      | value :: rest when value.Fact_value.theorem == th || Syntax.compare_thm value.Fact_value.theorem th = 0 ->
          Table.replace remaining name (List.rev_append prefix rest); value
      | value :: rest -> take (value :: prefix) rest in
    take [] (Option.value ~default:[] (Table.find_opt remaining name)) in
  let table = Table.create (List.length asl) in
  let names = List.fold_left (fun names (name, th) ->
      poll control;
      let previous = Table.find_opt table name in
      Table.replace table name (annotated name th :: Option.value ~default:[] previous);
      if Option.is_none previous then name :: names else names) [] asl |> List.rev in
  names, List.map (fun name -> name, List.rev (Table.find table name)) names

(* A nested claim's goal is built from its enclosing context, then extended at
   the front by the claim's own premises. When its assumptions still end with
   that context's entries, only the new front needs importing. A tactic that
   relabels or rebuilds the assumptions copies their pairs, so the entries
   are compared label by label and theorem by theorem once the tail is not
   the same list. *)
let extension_of ?control base (g : Tactics.goal) =
  let same (name, th) (name', th') =
    Work_budget.step (); poll control;
    String.equal name name' && (th == th' || Syntax.compare_thm th th' = 0) in
  let rec split prefix extra asl =
    if extra = 0 then
      if asl == base.entries || List.for_all2 same asl base.entries then Some (List.rev prefix) else None
    else match asl with
      | [] -> None
      | entry :: rest -> Work_budget.step (); poll control; split (entry :: prefix) (extra - 1) rest in
  let extra = List.length g.asl - List.length base.entries in
  if base.entries = [] || extra < 0 || g.bound <> base.bound
     || not (List.for_all (fun v -> Work_budget.step (); poll control; Syntax.term_member v g.ctx) base.variables) then None
  else match split [] extra g.asl with
    | Some prefix when List.for_all (fun (name, _) ->
        Work_budget.step (); poll control;
        name = "" || name = "this" || not (Names.mem name base.visible)) prefix -> Some prefix
    | _ -> None

let create ?control ?base ?(values = []) ?(shadowable = []) signature (g : Tactics.goal) =
  let base = match base with
    | Some base when base.signature == signature -> Option.map (fun prefix -> base, prefix) (extension_of ?control base g)
    | _ -> None in
  let c, asl = match base with
    | Some (base, prefix) ->
        (* The inherited bindings were validated in [base], under the same
           signature and allowance and within these variables. *)
        {base with variables = g.ctx; parameters = []; detached = false; local_labels = Local_names.empty; current = []; parent = None; origin = None}, prefix
    | None -> empty signature g, g.asl in
  let names, groups = group ?control values asl in
  let current = Option.value ~default:[] (List.assoc_opt "this" groups) in
  let groups = List.remove_assoc "this" groups in
  let c = List.fold_right (fun (name, values) c -> bind c name values) groups c in
  let shadowable = Local_names.of_list shadowable in
  let local_labels = List.fold_left (fun labels name ->
      if Local_names.mem name shadowable then labels else Local_names.add name labels) Local_names.empty names in
  let c = {c with current; local_labels} in
  List.iter (fun (_, th) -> poll control; validate c th) asl;
  c

let edge c extension = {c with parent = Some (c, extension); origin = Some (root c)}

let enter c = {(edge c Scoped) with local_labels = Local_names.empty}

let detach c = {(enter c) with detached = true}

let detached c = c.detached

let set_current_values ?control c values =
  let ths = Fact_value.theorems values in
  List.iter (fun th -> poll control; validate c th) ths;
  {(edge c (Proven ths)) with current = values}

let set_current ?control c ths = set_current_values ?control c (List.map Fact_value.make ths)

let syntax c term =
  if not (Kernel.Signature.admits_term c.signature term) then
    Refusal.refuse "proof: term refers to declarations outside this signature";
  if not (World.leq (Kernel.term_support term) c.bound) then
    Refusal.refuse "proof: term exceeds the enclosing grade allowance";
  if not (Kernel.free_variables_within c.variables term) then
    Refusal.refuse "proof: term uses a variable outside this context"

let fresh c v =
  let name, _ = Syntax.destruct_variable v in
  if List.exists (fun old -> Work_budget.step (); fst (Syntax.destruct_variable old) = name) c.variables then
    Refusal.refuse ("fixed variable " ^ name ^ " already exists");
  syntax {c with variables = v :: c.variables} v

let label c name =
  if locally_bound c name then
    Refusal.refuse ("local fact " ^ name ^ " already exists")

let fix c v =
  fresh c v;
  { (edge c (Fixed v)) with variables = c.variables @ [v];
    parameters = if c.detached then c.parameters else c.parameters @ [v] }

let assume c name p =
  label c name; syntax c p;
  let value = Fact_value.make (Kernel.assume ~context:(Kernel.Context.of_terms c.variables) p) in
  bind { (edge c (Assumed p)) with local_labels = Local_names.add name c.local_labels; current = [value] } name [value]

let note_values ?control c name values =
  let ths = Fact_value.theorems values in
  label c name;
  if ths = [] then Refusal.refuse "a fact binding must contain at least one theorem";
  List.iter (fun th -> poll control; validate c th) ths;
  bind { (edge c (Proven ths)) with local_labels = Local_names.add name c.local_labels; current = values } name values

let note ?control c name ths = note_values ?control c name (List.map Fact_value.make ths)

let define c name v value =
  label c name; fresh c v; syntax c value;
  let equation = Syntax.make_equation (v, value) in
  let variables = c.variables @ [v] in
  let fact = Fact_value.make (Kernel.assume ~context:(Kernel.Context.of_terms variables) equation) in
  bind { (edge c (Defined (v, value, equation))) with variables;
    local_labels = Local_names.add name c.local_labels; current = [fact] } name [fact]

let obtain_many c variables name th =
  label c name; validate c th;
  if variables = [] then Refusal.refuse "obtain requires at least one witness";
  let _, dependencies, premise = List.fold_left (fun (context, dependencies, existence) v ->
      fresh context v;
      let x, p = Syntax.destruct_exists (Kernel.conclusion existence) in
      if not (Kernel.type_equal (Kernel.type_of x) (Kernel.type_of v)) then Refusal.refuse "obtained witness has the wrong type";
      let p = Kernel.substitute [v, Kernel.to_variable x] p in
      let context = {context with variables = context.variables @ [v]} in
      context, (v, existence) :: dependencies, Kernel.assume ~context:(Kernel.Context.of_terms context.variables) p)
      (c, [], th) variables in
  let premise = Fact_value.make premise in
  bind { (edge c (Obtained dependencies)) with variables = c.variables @ variables;
    local_labels = Local_names.add name c.local_labels; current = [premise] } name [premise]

let obtain c v name th = obtain_many c [v] name th

let export ~control inner outer theorem =
  validate inner theorem;
  let rec ascend c th =
    Search_control.step control;
    if c == outer then (validate outer th; th)
    else match c.parent with
      | None -> Refusal.refuse "proof: export target is not an ancestor"
      | Some (parent, extension) ->
          let th = match extension with
            | Scoped -> th
            | Fixed v -> Logic.generalise v th
            | Assumed p -> Logic.discharge p th
            | Proven facts -> List.fold_left (fun result fact ->
                if List.exists (Kernel.alpha_equal (Kernel.conclusion fact)) (Kernel.hypotheses result)
                then Conversion.cut_hypothesis fact result else result) th facts
            | Defined (v, value, equation) ->
                let th = Logic.discharge equation th |> Conversion.instantiate_theorem [value, Kernel.to_variable v] in
                Logic.modus_ponens th (Conversion.reflexive value)
            | Obtained dependencies -> List.fold_left (fun th (v, existence) -> Logic.choose v existence th) th dependencies in
          ascend parent th in
  ascend inner theorem
