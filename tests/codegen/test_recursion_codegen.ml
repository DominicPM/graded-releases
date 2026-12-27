(** Selected recursion needs actual finite execution, not a source equation hint. *)
open Graded
open Graded_codegen
open Check
open Codegen_check

let fixture = {|theory RecursionExample where

open import Data.Boolean.Basic
import Data.List.Basic as List
import Data.List.Container
open import Function.Basic

/// A finite recursive record used by generated clients.
data spine = Stop | Next spine

/// Preserve every constructor of the supplied record.
fun copy : spine → spine where
  copy Stop = Stop |
  copy (Next rest) = Next (copy rest)
/// The public wrapper delegates to a checked recursive helper.
def wrapped_copy : spine → spine where
  wrapped_copy value = copy value

/// Its selected code equations may use a recursive constructor copy.
def selected_copy : spine → spine where
  selected_copy value = value

lemma selected_stop:
  shows selected_copy Stop = Stop
by (simp add: selected_copy.def)

lemma selected_next:
  shows selected_copy (Next rest) = Next (selected_copy rest)
by (simp add: selected_copy.def)

lemma selected_loop:
  shows selected_copy value = selected_copy value
by simp

fun head : spine → spine where
  head Stop = Stop |
  head (Next rest) = rest
def wrapped_head : spine → spine where
  wrapped_head value = head value


/// A nonrecursive function field is data, rather than an execution certificate.
data bit = Low | High
data marked = Base | Step (bit → bit) marked
fun invoke_marked : marked → bit where
  invoke_marked Base = Low |
  invoke_marked (Step operation rest) = operation (invoke_marked rest)

fun invoke_selected : marked → bit where
  invoke_selected Base = Low |
  invoke_selected (Step operation rest) =
    (case rest of Base ⇒ operation | Step other smaller ⇒ other) (invoke_selected rest)
fun escape_marked : marked → marked where
  escape_marked Base = Base |
  escape_marked (Step operation rest) = Step (λvalue. invoke_marked (escape_marked rest)) rest
fun escape_dependent : marked → bit → bit where
  escape_dependent Base b = b |
  escape_dependent (Step operation rest) b = invoke_marked (Step (λvalue. escape_dependent rest value) Base)

/// Apply an operation to two spines.
def combine : (spine → spine → spine) → spine → spine → spine where
  combine operation a b = operation a b

/// A recursion passing itself, at the smaller count and without its
/// further arguments, to a function that applies it.
fun join : spine → spine → spine → spine where
  join Stop a b = a |
  join (Next n) a b = Next (combine (join n) a b)

/// The same with a leading parameter passed through unchanged.
fun join_by : (spine → spine) → spine → spine → spine → spine where
  join_by f Stop a b = f a |
  join_by f (Next n) a b = combine (join_by f n) a b

/// A helper that calls back into its caller forms one unproved cycle.
def ping : spine → spine where
  ping value = value
def pong : spine → spine where
  pong value = ping value
lemma ping_stop:
  shows ping Stop = Stop
by (simp add: ping.def)
lemma ping_next:
  shows ping (Next rest) = pong (Next (ping rest))
by (simp add: ping.def pong.def)

/// Schematic constructor copying does not require equality on stored values.
data chain α = End | Link α (chain α)
fun copy_chain : chain α → chain α where
  copy_chain End = End |
  copy_chain (Link item rest) = Link item (copy_chain rest)
def copy_bit_chain : chain bit → chain bit where
  copy_bit_chain value = copy_chain value
/// The first filled slot of a chain, whose case returns the bound field.
data slot α = Vacant | Filled α
fun first_filled : chain (slot α) → α → α where
  first_filled End fallback = fallback |
  first_filled (Link entry rest) fallback = (case entry of Vacant ⇒ first_filled rest fallback | Filled item ⇒ item)
/// Follow filled slots for at most a fuel of steps; the first clause
/// overlaps the two after it.
fun follow_filled : spine → slot bit → slot bit where
  follow_filled fuel Vacant = Vacant |
  follow_filled Stop (Filled item) = Vacant |
  follow_filled (Next fuel) (Filled item) = (case item of Low ⇒ Filled item | High ⇒ follow_filled fuel (Filled Low))
/// Arrays nested along their axes: an entry has one coefficient along
/// every axis.
data nest α = Entry α | Axes (List.list (nest α))
/// The coefficients along the first axis.
fun along : nest α → List.list (nest α) where
  along (Entry a) = List.Cons (Entry a) List.Nil |
  along (Axes ns) = ns
/// The numbers of coefficients below each of the first axes.
fun widths : spine → nest α → List.list spine where
  widths Stop t = List.Nil |
  widths (Next n) t = List.Cons n (List.concat (List.map (widths n) (along t)))
/// Code equations whose first clause, for an entry, overlaps the last,
/// which takes the array apart only through [along].
lemma widths_code [code]:
  shows (∀k. ∀a : α. widths (Next k) (Entry a) = List.Cons k (widths k (Entry a))) ∧
    (∀t : nest α. widths Stop t = List.Nil) ∧
    ∀k. ∀t : nest α. widths (Next k) t = List.Cons k (List.concat (List.map (widths k) (along t)))
by simp
/// Apply a step once for each link of a spine, naming each intermediate
/// value before the call on the rest of the spine receives it.
fun follow_named : spine → (bit → bit) → bit → bit where
  follow_named Stop step b = b |
  follow_named (Next rest) step b = (let next = step b in follow_named rest step next)
/// Follow a spine, naming each slot a step reaches before a case on it
/// whose branch passes the slot's content to the call on the rest.
fun follow_slots : spine → (bit → slot bit) → bit → bit where
  follow_slots Stop step b = b |
  follow_slots (Next rest) step b =
    (let reached = step b in
     (case reached of Vacant ⇒ follow_slots rest step b | Filled c ⇒ follow_slots rest step c))
/// A recursion on a chain's tail, past two links, that rebuilds the second
/// argument it matched.
fun pairwise : chain bit → chain bit → chain bit where
  pairwise End ys = End |
  pairwise (Link b End) ys = ys |
  pairwise (Link b (Link c bs)) End = End |
  pairwise (Link b (Link c bs)) (Link y ys) = Link b (pairwise (Link c bs) (Link y ys))
/// As [pairwise], with a clause for a single second link, so that the
/// second argument it rebuilds was matched two links deep.
fun pairwise_deep : chain bit → chain bit → chain bit where
  pairwise_deep End ys = End |
  pairwise_deep (Link b End) ys = ys |
  pairwise_deep (Link b (Link c bs)) End = End |
  pairwise_deep (Link b (Link c bs)) (Link y End) = Link y End |
  pairwise_deep (Link b (Link c bs)) (Link y (Link z zs)) =
    Link b (pairwise_deep (Link c bs) (Link y (Link z zs)))
/// The longer of two spines.
fun longer : spine → spine → spine where
  longer Stop n = n |
  longer (Next m) Stop = Next m |
  longer (Next m) (Next n) = Next (longer m n)
/// The length of a longest common subsequence of two chains, by the
/// recurrence on their first links, which a test marks [High] when they
/// match. Of the two calls when the links differ, one keeps the first chain
/// whole and takes apart only the second.
fun common : (α → α → bit) → chain α → chain α → spine where
  common same End ys = Stop |
  common same (Link x xs) End = Stop |
  common same (Link x xs) (Link y ys) =
    (case same x y of
       High ⇒ Next (common same xs ys) |
       Low ⇒ longer (common same xs (Link y ys)) (common same (Link x xs) ys))
fun constant_chain : chain α → chain (α → α) where
  constant_chain End = End |
  constant_chain (Link item rest) = Link (λother. item) (constant_chain rest)

/// Multiple independent children retain their source order and multiplicity.
data tree α = Leaf α | Fork (tree α) (tree α) | Triple (tree α) (tree α) (tree α)
def leaf_case : tree α → tree α where
  leaf_case value = (case value of Leaf item ⇒ Leaf item | Fork left right ⇒ Fork left right |
    Triple left middle right ⇒ Triple left middle right)
def nested_leaf_case : tree α → tree α where
  nested_leaf_case value = (case value of Leaf item ⇒ Leaf item |
    Fork left right ⇒ (case left of Leaf item ⇒ Leaf item | Fork a b ⇒ Fork a b |
      Triple a b c ⇒ Triple a b c) |
    Triple left middle right ⇒ Triple left middle right)
def enclosed_case : tree α → tree α where
  enclosed_case value = Fork value (case value of Leaf item ⇒ Leaf item | Fork left right ⇒ Fork left right |
    Triple left middle right ⇒ Triple left middle right)
lemma tree_case_loop:
  shows tree.case leaf fork triple value = tree.case leaf fork triple value
by simp
fun mirror : tree α → tree α where
  mirror (Leaf item) = Leaf item |
  mirror (Fork left right) = Fork (mirror right) (mirror left) |
  mirror (Triple left middle right) = Triple (mirror right) (mirror middle) (mirror left)
fun repaint : tree bit → bit → tree bit where
  repaint (Leaf item) colour = Leaf colour |
  repaint (Fork left right) colour = Fork (repaint left Low) (repaint right High) |
  repaint (Triple left middle right) colour = Triple (repaint left Low) (repaint middle colour) (repaint right High)
fun embedded_copy : tree α → tree α where
  embedded_copy (Leaf item) = Leaf item |
  embedded_copy (Fork left right) = Fork
    (case left of Leaf item ⇒ Leaf item | Fork a b ⇒ embedded_copy left | Triple a b c ⇒ embedded_copy left)
    (embedded_copy right) |
  embedded_copy (Triple left middle right) = Triple (embedded_copy left) (embedded_copy middle) (embedded_copy right)
def selected_tree : tree α → tree α where
  selected_tree value = value
lemma selected_leaf:
  shows selected_tree (Leaf item) = Leaf item
by (simp add: selected_tree.def)
lemma selected_fork:
  shows selected_tree (Fork left right) = Fork (selected_tree left) (selected_tree right)
by (simp add: selected_tree.def)
lemma selected_triple:
  shows selected_tree (Triple left middle right) = Triple (selected_tree left) (selected_tree middle) (selected_tree right)
by (simp add: selected_tree.def)
lemma selected_nested:
  shows selected_tree (Fork left right) = selected_tree (selected_tree (Fork left right))
by (simp add: selected_tree.def)

/// Bushes hold the list of their children: a nested datatype.
data bush α = Shrub α (List.list (bush α))

/// Relabel every node, through the map of the children.
fun relabel : (α → β) → bush α → bush β where
  relabel f (Shrub a children) = Shrub (f a) (List.map (relabel f) children)

/// The labels of a bush, each node before its children.
fun labels : bush α → List.list α where
  labels (Shrub a children) = List.Cons a (List.concat (List.map labels children))

/// Each child's labels twice over: the self calls sit inside the lambda the
/// children's map applies, rather than being the function it maps.
fun twice_labels : bush α → List.list α where
  twice_labels (Shrub a children) =
    List.Cons a (List.concat (List.map (λs. List.append (twice_labels s) (twice_labels s)) children))

/// Whether two bushes agree: their labels pass a test and their children
/// agree pairwise, the comparison mapped curried over the first children.
fun same_bush : (α → α → bool) → bush α → bush α → bool where
  same_bush d (Shrub a xs) t = (case t of Shrub b ys ⇒
    conjunction (d a b) (Data.List.Container.equal_by (λg u. g u) (List.map (λs u. same_bush d s u) xs) ys))

/// Trees whose nodes carry nothing but their children.
data rose = Bud | Twigs (List.list rose)

/// The children of a node; a bud has none.
fun twigs : rose → List.list rose where
  twigs Bud = List.Nil |
  twigs (Twigs children) = children

/// The children of every node at depth [j] reversed, in a rose of depth
/// [n]: both counts fall at the self call, which the children's map applies
/// inside a lambda, so that the step on the depth cases on the other count.
fun reverse_at : spine → spine → rose → rose where
  reverse_at j Stop r = r |
  reverse_at Stop (Next n) r = Twigs (List.reverse (twigs r)) |
  reverse_at (Next j) (Next n) r = Twigs (List.map (λs. reverse_at j n s) (twigs r))

/// Shrubs: a seedling, one wrapped shrub, or a clump of shrubs.
data shrub = Seedling | Wrap shrub | Clump (List.list shrub)

/// A shrub cut back below depth [n]. The binder [u] of the clump's lambda
/// has the name and type of the field [u] of [Wrap u] but is not that
/// field, so the shrub does not fall at every self call: the step descends
/// on the depth.
fun trim_at : spine → shrub → shrub where
  trim_at Stop s = s |
  trim_at (Next n) Seedling = Seedling |
  trim_at (Next n) (Wrap u) = Wrap (trim_at n u) |
  trim_at (Next n) (Clump us) = Clump (List.map (λu. trim_at n u) us)

/// Fans have a child at every branch index: a function-space field.
data fan α ι ρ = Blade α | Hub ι (ρ → fan α ι ρ)

/// Fold a fan, the hub receiving the whole family of its children's results.
fun fold_fan : (α → β) → (ι → (ρ → β) → β) → fan α ι ρ → β where
  fold_fan f g (Blade x) = f x |
  fold_fan f g (Hub i k) = g i (λr. fold_fan f g (k r))

/// Graft a fan at every blade.
fun graft : fan α ι ρ → (α → fan β ι ρ) → fan β ι ρ where
  graft (Blade x) f = f x |
  graft (Hub i k) f = Hub i (λr. graft (k r) f)

/// Answer every hub of a fan, reaching the blade the answers lead to: a
/// partial fold whose callbacks the fold stores in the families it builds.
def follow : (ι → ρ) → fan α ι ρ → α where
  follow respond = fold_fan (λx. x) (λi h. h (respond i))

/// Answer every hub of a fan from a state that each answer advances: a
/// partial fold into a state transformer, whose callbacks the fold takes
/// at its declared arity while the definition's lambdas take the state too.
def follow_from : (σ → ι → ρ) → (σ → σ) → fan α ι ρ → σ → α where
  follow_from answer next = fold_fan (λx s. x) (λi h s. h (answer s i) (next s))

/// The same given the fan: a fold applied to all of its arguments, into a
/// state transformer, whose callbacks it stores in the families it builds
/// at its declared arity, one argument returning the transformer.
def follow_through : (σ → ι → ρ) → (σ → σ) → fan α ι ρ → σ → α where
  follow_through answer next tree = fold_fan (λx s. x) (λi h s. h (answer s i) (next s)) tree

/// Push each element of a chain, and after it its image, onto another: the
/// function reads each element, which is then kept.
fun walk : (α → α) → chain α → chain α → chain α where
  walk f End acc = acc |
  walk f (Link x rest) acc = walk f rest (Link (f x) (Link x acc))

/// Walk a chain onto nothing, owning the function.
def walk_into : (α → α) → chain α → chain α where
  walk_into f c = walk f c End

/// Walk a chain under a composite, then walk what follows its first element
/// onto a walk of a second chain. The function, which the composite passes
/// an owned value, is lent to the outer walk while its last argument, made
/// after it, takes the function on last.
def walk_both : (α → α) → (α → α) → α → chain α → chain α → chain α where
  walk_both f g x c d = (case walk (f ∘ g) c End of End ⇒ d | Link y rest ⇒ walk f (Link x rest) (walk_into f d))

/// Groves and their rows of branches, declared together.
data grove = Grove spine row
and row = Bare | Branch grove row

/// Whether a grove's rows fit a budget of branches at each level: the
/// rows' function cases on the budget before it walks the row, yet it
/// recurses on the row, the sort it shares with the grove.
fun within : spine → grove → bool
  and within_row : spine → row → bool where
  within n (Grove s r) = within_row n r |
  within_row n Bare = True |
  within_row n (Branch g rest) = (case n of
      Stop ⇒ False
    | Next m ⇒ conjunction (within m g) (within_row m rest))

/// Claims within a budget and the alternatives of their splits, declared
/// together.
data claim = Granted spine | Divided spine alternatives | Relayed spine claim
and alternatives = Settled | Alternative claim alternatives

/// Whether a spine has stopped.
fun stopped : spine → bool where
  stopped Stop = True |
  stopped (Next _) = False

/// The predecessor of a spine, and the stopped spine for the stopped spine.
fun before : spine → spine where
  before Stop = Stop |
  before (Next n) = n

/// The budget itself after a held claim, and one more otherwise.
fun widen : bool → spine → spine where
  widen True n = n |
  widen False n = Next n

/// Whether a claim holds within a budget. A split names the budget that its
/// alternatives share by local definitions, and the call on them takes it.
fun granted : spine → claim → bool
  and granted_all : spine → alternatives → bool where
  granted n (Granted s) = (let m = before s in let k = before m in stopped k && stopped n) |
  granted n (Divided s rest) = (let m = before s in let k = before m in stopped n && granted_all k rest) |
  granted n (Relayed s c) = stopped s && granted (before n) c |
  granted_all n Settled = True |
  granted_all n (Alternative c rest) = granted n c && granted_all (Next n) rest

/// Whether a spine outlasts a budget that each step takes one from,
/// through a local definition at the top of the step.
fun outlasts : spine → spine → bool where
  outlasts n Stop = stopped n |
  outlasts n (Next s) = (let m = before n in outlasts m s)

/// The same, with the local definition inside a disjunction, whose call on
/// the defined budget the step cannot keep within the definition.
fun outlasts_within : spine → spine → bool where
  outlasts_within n Stop = stopped n |
  outlasts_within n (Next s) = stopped n || (let m = before n in outlasts_within m s)

/// Whether a claim holds within a budget, where a split takes its
/// alternatives' budget apart by a case inside a conjunction, on a value
/// that a local definition names.
fun guarded : spine → claim → bool
  and guarded_all : spine → alternatives → bool where
  guarded n (Granted s) = stopped s |
  guarded n (Divided s rest) =
    (let m = before s in stopped n && (case m of Stop ⇒ False | Next k ⇒ guarded_all k rest)) |
  guarded n (Relayed s c) = guarded n c |
  guarded_all n Settled = True |
  guarded_all n (Alternative c rest) = guarded n c && guarded_all n rest

/// Whether a split's alternatives number exactly the given count: the
/// alternatives match the count beside the structural input.
fun counted : spine → claim → bool
  and counted_all : spine → alternatives → bool where
  counted n (Granted s) = stopped s |
  counted n (Divided s rest) = counted_all s rest |
  counted n (Relayed s c) = counted n c |
  counted_all n Settled = stopped n |
  counted_all Stop (Alternative c rest) = False |
  counted_all (Next r) (Alternative c rest) = counted r c && counted_all r rest

/// Whether a claim holds when the budget of each alternative depends on
/// whether the one before it held: a call whose state needs the result of
/// another call.
fun chained : spine → claim → bool
  and chained_all : spine → alternatives → bool where
  chained n (Granted s) = stopped s |
  chained n (Divided s rest) = chained_all n rest |
  chained n (Relayed s c) = chained n c |
  chained_all n Settled = True |
  chained_all n (Alternative c rest) = (let held = chained n c in chained_all (widen held n) rest)

/// A sequence that may halt, observed through its view constructors.
codata sequence α
  /// The sequence has halted.
  = Halt
  /// One element and the rest.
  | Emit α (sequence α)

/// The first element, or a default once the sequence has halted.
fun first_or : α → sequence α → α where
  first_or d Halt = d |
  first_or d (Emit x rest) = x

/// Skip one element for each step of a spine, staying halted thereafter.
fun skip : spine → sequence α → sequence α where
  skip Stop s = s |
  skip (Next n) Halt = Halt |
  skip (Next n) (Emit x rest) = skip n rest

|}
let foundation = Foundation.create (Bootstrap.create ())
let theory, source_theory =
  let workspace = Graded_editor.Workspace.create "../src/mathematics" in
  let root = Theory_name.of_string "RecursionOverlay" and source = Theory_name.of_string "RecursionExample" in
  let read name =
    let text = if name = source then Some fixture
      else if name = root then Some {|theory RecursionOverlay where
import Language.Extraction.Recursion
import RecursionExample
|} else None in
    match text with None -> Graded_editor.Workspace.read workspace name
    | Some text -> Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:0 text) in
  match Theory_loader.load (Theory_loader.create ?verifier:(Library_fixture.verifier ()) foundation) ~read root with
  | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
  | Ok (_, entry) -> entry.theory, List.assoc source entry.dependencies
let selected ?(implementations = Equation_bundle.empty) ?(profile = Compatibility.ocaml.id) name =
  Plan.build ~implementations ~registry:Backend.defaults ~profile
    ~contexts:[source_theory] theory ["RecursionExample." ^ name]
let definition plan name =
  let program = Functional_program.build theory (Plan.functional_selection plan) in
  let item = List.find (fun (item : Functional_program.item) ->
      fst (Syntax.destruct_constant item.symbol.constant) = "RecursionExample." ^ name) program.items in
  match item.definition with Some definition -> definition
    | None -> failwith (String.concat "\n" (List.map Problem.text item.problems))
let implementation facts =
  let bundle = chosen (Equation_bundle.of_facts ~name:"selected-copy" theory
      ~constant:"RecursionExample.selected_copy" ~facts:(List.map (fun name -> "RecursionExample." ^ name) facts)) in
  chosen (Equation_bundle.select [bundle])
let refused expected = function Ok _ -> false | Error problems ->
  List.exists (fun problem -> problem.Problem.code = expected) problems

let selected_case name =
  let signature = Theory.signature theory in
  let constant = Kernel.make_constant signature ("RecursionExample." ^ name, []) in
  let symbol = match constant with Kernel.Constant (symbol, _) -> symbol | _ -> assert false in
  let registered = Option.get (Code_registry.find (Theory.environment source_theory).code symbol) in
  chosen (Equation_bundle.entry signature ~constant ~equations:[registered.equations]
    ~origin:{label = "actual selected case equations"; source = None})

let case_signature count (selection : Equation_bundle.entry) =
  let rec split count ty =
    let input, result = Syntax.destruct_function_type ty in
    if count = 0 then input, result else split (count - 1) result in
  split count (Kernel.type_of selection.constant)

let lower_case ?control ?world ?original_selection ?mappings ?on_event ?(substitution = []) name =
  let signature = Theory.signature theory in
  let constant = Kernel.instantiate substitution (Kernel.make_constant signature ("RecursionExample." ^ name, [])) in
  let symbol = match constant with Kernel.Constant (symbol, _) -> symbol | _ -> assert false in
  let entry = Option.get (Code_registry.find (Theory.environment source_theory).code symbol) in
  Functional_lower.compile ?control ?world ?original_selection ?mappings ?on_event ~syntax:(Theory.syntax source_theory)
    ~equations:[Kernel.instantiate_type_variables substitution entry.equations] theory constant

let () =
  run "generic mapping protections preserve actual case calls without source expansion" (fun () ->
      let legacy = chosen (lower_case "leaf_case") in
      let term = match legacy.body.node with Value leaf -> leaf.value | _ -> assert false in
      let head, arguments = Syntax.strip_applications term in
      let contract = {Mapping.label = "test external boundary"; statement = "external contract"; source = None} in
      let operation constant = chosen (Mapping.external_operation (Theory.signature theory)
          ~source:constant ~target:["Mapped"; "dispatch"] ~kind:Mapping.Function ~contract) in
      let protected_operation constant = chosen (Mapping.make ~operations:[operation constant] ~representations:[]) in
      let representation ty = chosen (Mapping.external_representation (Theory.signature theory)
          ~source_type:ty ~target:["Mapped"; "Value"] ~codecs:{Mapping.to_native = ["to_native"]; from_native = ["from_native"];
          constant_safe = false} ~contract) in
      let opaque = Mapping_entry.provider ~name:"external-representation"
          ~subject:(fun ty -> Mapping_entry.Representation ty) ~validate:(fun _ _ -> Ok ())
          ~evidence:(fun _ -> []) ~protection:(fun _ -> {Mapping_entry.types=[];terms=[]}) in
      let protected_representation ty = chosen (Mapping.make_entries [Mapping_entry.pack opaque ty]) in
      let resolver = Source_selection.create ~contexts:[source_theory] theory in
      let calls = ref 0 in
      let original_selection constant = incr calls; Source_selection.resolve resolver constant in
      let unchanged ?(substitution = []) mappings =
        ignore (chosen (Mapping.validate (Mapping_entry.context ~original_selection:resolver theory) mappings));
        let legacy = chosen (lower_case ~substitution "leaf_case") in
        let term = match legacy.body.node with Value leaf -> leaf.value | _ -> assert false in
        let recovered = chosen (lower_case ~original_selection ~mappings ~substitution "leaf_case") in
        List.is_empty recovered.case_evidence && match recovered.body.node with
        | Value leaf -> Kernel.term_equal leaf.value term | _ -> false in
      check "a protected exact case head remains ordinary IR" (unchanged (protected_operation head));
      let scrutinee = List.nth arguments 3 in
      let mappings = protected_representation (Kernel.type_of scrutinee) in
      check "a protected actual input type remains opaque" (unchanged mappings);
      let alpha = List.hd (Kernel.type_variables (Kernel.type_of scrutinee)) in
      let bit = Kernel.make_type (Theory.signature theory) ("RecursionExample.bit", []) in
      let mappings = protected_representation bit in
      check "a protected type nested inside the case carrier also prevents expansion"
        (unchanged ~substitution:[bit, Kernel.to_type_variable alpha] mappings);
      let handler = List.hd arguments in
      let rec constructor = function
        | Kernel.Constant _ as constant -> constant
        | Kernel.Abstraction (_, body, _) -> constructor body
        | Kernel.Application (operator, _, _) -> constructor operator
        | _ -> assert false in
      check "protected constructor calls inside a handler also prevent expansion"
        (unchanged (protected_operation (constructor handler)));
      check "conservative protection never resolves a replacement implementation" (!calls = 0);
      let mappings = chosen (Mapping.make ~operations:[] ~representations:[representation (Kernel.type_of scrutinee)]) in
      ignore (chosen (Mapping.validate (Mapping_entry.context ~original_selection:resolver theory) mappings));
      let recovered = chosen (lower_case ~original_selection ~mappings "leaf_case") in
      check "actual external ABI conversions retain ordinary source case semantics"
        (recovered.case_evidence <> [] && closed_constructive recovered.correspondence
         && match recovered.body.node with Match _ -> true | _ -> false))

let () =
  run "plans retain and validate the same mapping before source case recovery" (fun () ->
      let recovered = chosen (lower_case "leaf_case") in
      let call = match recovered.body.node with Value leaf -> leaf.value | _ -> assert false in
      let head, _ = Syntax.strip_applications call in
      let contract = Mapping.{label = "planned case boundary"; statement = "external contract"; source = None} in
      let operation signature constant = chosen (Mapping.external_operation signature ~source:constant
          ~target:["Mapped"; "dispatch"] ~kind:Mapping.Function ~contract) in
      let mappings = chosen (Mapping.make ~operations:[operation (Theory.signature theory) head] ~representations:[]) in
      let build mappings =
        let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
            ~contexts:[source_theory] theory ["RecursionExample.leaf_case"] in
        plan, Functional_program.build theory (Plan.functional_selection plan) in
      let plain_plan, plain = build Mapping.empty and plan, source = build mappings in
      let root source = List.find (fun (item : Functional_program.item) ->
          Kernel.term_equal item.symbol.constant recovered.source) source.Functional_program.items in
      check "ordinary source cases still recover without a mapping"
        (Plan.successful plain_plan && Functional_program.successful plain && (root plain).case_events <> []);
      check "the exact selected map survives both handoffs"
        (plan.mappings == mappings && source.mappings == mappings);
      check "the public source path respects protected actual case identities"
        (Plan.successful plan && Functional_program.successful source && (root source).case_events = [] &&
         List.for_all (fun (definition : Functional_program.definition) ->
           not (Kernel.term_equal definition.code.source recovered.source) || match definition.code.body.node with
             Match _ -> false | _ -> true) source.order &&
         Functional_program.validate_execution source = Ok ());
      let foreign_signature, _ = Kernel.new_basic_definition (Theory.signature theory)
        (Syntax.make_equation (Kernel.make_variable ("foreign_mapping", Kernel.type_of head), head)) in
      let foreign = Kernel.make_constant foreign_signature ("foreign_mapping", []) in
      let invalid = chosen (Mapping.make ~operations:[operation foreign_signature foreign] ~representations:[]) in
      let rejected_plan, rejected = build invalid in
      check "a retained proposal cannot bypass current nominal admission"
        (not (Plan.successful rejected_plan) && not (Functional_program.successful rejected) &&
         List.exists (fun (problem : Problem.t) -> String.starts_with ~prefix:"export.mapping" (Problem.code_name problem.code)) rejected_plan.problems))

let () =
  run "case provenance names actual selected source proofs and retains failures" (fun () ->
      let resolver = Source_selection.create ~contexts:[source_theory] theory in
      let events = ref [] in
      let on_event = function Functional_lower.Case_recovery event -> events := event :: !events | _ -> () in
      let collect original_selection name =
        events := [];
        let result = lower_case ~original_selection ~on_event name in result, List.rev !events in
      let result, trace = collect (Source_selection.resolve resolver) "leaf_case" in
      ignore (chosen result);
      check "started and certified carry the actual typed operator and proof worlds"
        (match trace with [started; certified] ->
          started.state = Functional_lower.Case_started && Option.is_none started.origin &&
          certified.state = Case_certified && Option.is_some certified.origin &&
          Kernel.term_equal started.constant certified.constant &&
          fst (Syntax.destruct_constant certified.constant) = "RecursionExample.tree.case" &&
          certified.requested_world = World.intuitionistic &&
          certified.equation_worlds = [World.intuitionistic] &&
          certified.proof_worlds = List.init 3 (fun _ -> World.intuitionistic) &&
          List.is_empty certified.problems
        | _ -> false);
      let bundle = chosen (Equation_bundle.of_facts ~name:"case-self" theory
          ~constant:"RecursionExample.tree.case" ~facts:["RecursionExample.tree_case_loop"]) in
      let implementations = chosen (Equation_bundle.select [bundle]) in
      let explicit = Source_selection.create ~implementations ~contexts:[source_theory] theory in
      let result, trace = collect (Source_selection.resolve explicit) "leaf_case" in
      check "failed explicit choices retain their actual origin and original refusal"
        (refused Problem.CaseCoverage result && match trace with [_; failed] ->
          failed.state = Case_failed && Option.is_some failed.origin &&
          Option.map fst failed.implementation = Some "case-self" && List.is_empty failed.proof_worlds &&
          List.exists (fun (p : Problem.t) -> p.code = Problem.CaseCoverage) failed.problems
        | _ -> false);
      let broken _ = Error [Problem.make Problem.PartialEmpty "first reason";
          Problem.make Problem.NativeBlocked "second reason"] in
      let _, trace = collect broken "leaf_case" in
      check "failed resolution retains every reason without invented provenance"
        (match trace with [_; failed] -> Option.is_none failed.origin &&
          List.length failed.problems = 2 && List.is_empty failed.equation_worlds | _ -> false);
      let other = Kernel.make_constant (Theory.signature theory) ("RecursionExample.spine.case", []) in
      let _, trace = collect (fun _ -> Source_selection.resolve resolver other) "leaf_case" in
      check "a wrong nominal resolver never lends its origin to the actual callee"
        (match trace with [_; failed] -> Option.is_none failed.origin &&
          fst (Syntax.destruct_constant failed.constant) = "RecursionExample.tree.case" | _ -> false);
      let count = ref 0 in
      let nested constant = incr count;
        if !count = 1 then Source_selection.resolve resolver constant else broken constant in
      let result, trace = collect nested "nested_leaf_case" in
      check "a later nested refusal keeps the earlier source contraction certificate"
        (refused Problem.PartialEmpty result &&
         List.map (fun (event : Functional_lower.case_event) -> event.state) trace =
           [Case_started; Case_certified; Case_started; Case_failed]);
      let module J = Graded_wire.Json in
      check "JSON exposes typed identity and the limited evidence scope"
        (match Functional_lower.case_event_json (List.nth trace 1) with J.Object fields ->
          List.assoc "evidenceScope" fields = J.String "source-case-contractions" &&
          (match List.assoc "symbol" fields with J.Object symbol -> List.mem_assoc "type" symbol | _ -> false)
        | _ -> false));
  run "case provenance distinguishes requested worlds from actual proof worlds" (fun () ->
      let selection = selected_case "tree.case" in
      let equations = List.map (Kernel.lift (World.classical)) selection.equations in
      let higher = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:selection.constant
          ~equations ~origin:selection.origin) in
      let bundle = chosen (Equation_bundle.make ~name:"classical-case" [higher]) in
      let implementations = chosen (Equation_bundle.select [bundle]) in
      let resolver = Source_selection.create ~world:World.classical ~implementations ~contexts:[source_theory] theory in
      let events = ref [] in
      let on_event = function Functional_lower.Case_recovery event -> events := event :: !events | _ -> () in
      let original_selection = Source_selection.resolve resolver in
      ignore (chosen (lower_case ~world:World.classical ~original_selection ~on_event "leaf_case"));
      check "C certificates retain C selected-equation and contraction worlds"
        (match !events with [certified; _] -> certified.requested_world = World.classical &&
          certified.equation_worlds = [World.classical] &&
          certified.proof_worlds = List.init 3 (fun _ -> World.classical) | _ -> false);
      events := [];
      check "I refusal reports actual C equations without inventing contraction proofs"
        (refused Problem.Grade (lower_case ~original_selection ~on_event "leaf_case") &&
         match !events with [failed; _] -> failed.requested_world = World.intuitionistic &&
           failed.state = Case_failed && failed.equation_worlds = [World.classical] &&
           List.is_empty failed.proof_worlds | _ -> false));
  run "case provenance preserves callback and cancellation boundaries" (fun () ->
      let resolver = Source_selection.create ~contexts:[source_theory] theory in
      let original_selection = Source_selection.resolve resolver in
      check "trace callback exceptions are not converted to case refusal"
        (try ignore (lower_case ~original_selection ~on_event:(function
           | Functional_lower.Case_recovery _ -> failwith "trace callback" | _ -> ()) "leaf_case"); false
         with Failure message -> message = "trace callback");
      let cancelled = ref false and events = ref [] in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let resolver = Source_selection.create ~control ~contexts:[source_theory] theory in
      let on_event = function Functional_lower.Case_recovery event ->
        events := event.state :: !events; cancelled := true | _ -> () in
      check "interrupted work emits no fabricated mathematical failure"
        (try ignore (lower_case ~control ~original_selection:(Source_selection.resolve resolver)
            ~on_event "leaf_case"); false
         with Search_control.Cancelled -> !events = [Functional_lower.Case_started]));
  run "whole source case leaves recover from the actual original selection" (fun () ->
      let resolver = Source_selection.create ~contexts:[source_theory] theory in
      let original_selection = Source_selection.resolve resolver in
      let legacy = chosen (lower_case "leaf_case") in
      check "legacy lowering does not acquire case recovery implicitly"
        (match legacy.body.node with Functional_lower.Value _ -> true | _ -> false);
      let recovered = chosen (lower_case ~original_selection "leaf_case") in
      check "the canonical case becomes three constructor alternatives"
        (match recovered.body.node with Functional_lower.Match matching -> List.length matching.branches = 3 | _ -> false);
      check "the selected source equations are unchanged"
        (List.equal (fun first last -> Syntax.compare_thm first last = 0) recovered.equations legacy.equations);
      check "case contractions and correspondence remain closed and constructive"
        (not (List.is_empty recovered.case_evidence) &&
         List.for_all closed_constructive (recovered.correspondence :: recovered.case_evidence));
      let code = chosen (Functional_ir.lower theory recovered) in
      check "the recovered case operator is no longer a global source call"
        (not (List.exists (fun constant -> fst (Syntax.destruct_constant constant) = "RecursionExample.tree.case") code.globals));
      let nested = chosen (lower_case ~original_selection "nested_leaf_case") in
      check "tail-nested cases retain their branch-local splits"
        (match nested.body.node with Functional_lower.Match matching ->
          List.exists (fun (branch : Functional_lower.branch) -> match branch.body.node with Match _ -> true | _ -> false)
            matching.branches | _ -> false);
      let generic = Kernel.make_constant (Theory.signature theory) ("RecursionExample.leaf_case", []) in
      let alpha = List.hd (Kernel.type_variables (Kernel.type_of generic)) in
      let nested_type = Kernel.make_type (Theory.signature theory) ("RecursionExample.tree", [alpha]) in
      let nested_instance = chosen (lower_case ~original_selection
          ~substitution:[nested_type, Kernel.to_type_variable alpha] "leaf_case") in
      check "nested source type instances keep checked case correspondence"
        (closed_constructive nested_instance.correspondence && not (List.is_empty nested_instance.case_evidence));
      let mirror = Kernel.make_constant (Theory.signature theory) ("RecursionExample.mirror", []) in
      let mirror_alpha = List.hd (Kernel.type_variables (Kernel.type_of mirror)) in
      let nested_mirror = Kernel.make_type (Theory.signature theory) ("RecursionExample.tree", [mirror_alpha]) in
      let unchanged_pattern = chosen (lower_case ~original_selection
          ~substitution:[nested_mirror, Kernel.to_type_variable mirror_alpha] "mirror") in
      check "enabling recovery preserves an existing nested-instance pattern tree"
        (List.is_empty unchanged_pattern.case_evidence && closed_constructive unchanged_pattern.correspondence);
      let enclosed = chosen (lower_case ~original_selection "enclosed_case") in
      check "cases inside constructor arguments are not hoisted by this fragment"
        (List.is_empty enclosed.case_evidence && match enclosed.body.node with Value _ -> true | _ -> false));
  run "a recovered case may return a field it binds" (fun () ->
      let resolver = Source_selection.create ~contexts:[source_theory] theory in
      let original_selection = Source_selection.resolve resolver in
      let recovered = chosen (lower_case ~original_selection "first_filled") in
      check "the bound field is returned from a recovered branch"
        (not (List.is_empty recovered.case_evidence) && closed_constructive recovered.correspondence));
  run "an overlapping first clause keeps its correspondence" (fun () ->
      let resolver = Source_selection.create ~contexts:[source_theory] theory in
      let original_selection = Source_selection.resolve resolver in
      let recovered = chosen (lower_case ~original_selection "follow_filled") in
      check "the overlapping clauses correspond to the decision tree" (closed_constructive recovered.correspondence));
  run "overlapping code equations lower and recurse by their first matching clause" (fun () ->
      let resolver = Source_selection.create ~contexts:[source_theory] theory in
      let original_selection = Source_selection.resolve resolver in
      let recovered = chosen (lower_case ~original_selection "widths") in
      check "the overlapping code equations correspond to the decision tree"
        (closed_constructive recovered.correspondence);
      let definition = definition (selected "widths") "widths" in
      let receipt = chosen (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code) in
      check "the overlapping code equations have finite totality"
        (closed_constructive (Functional_recursion.totality receipt)));
  run "source case recovery never falls back after an explicit original choice" (fun () ->
      let bundle = chosen (Equation_bundle.of_facts ~name:"case-self" theory
          ~constant:"RecursionExample.tree.case" ~facts:["RecursionExample.tree_case_loop"]) in
      let implementations = chosen (Equation_bundle.select [bundle]) in
      let resolver = Source_selection.create ~implementations ~contexts:[source_theory] theory in
      check "the original self equation is refused despite canonical case metadata"
        (refused Problem.CaseCoverage (lower_case ~original_selection:(Source_selection.resolve resolver) "leaf_case"));
      let broken _ = Error [Problem.make Problem.PartialEmpty "explicit original resolution failed"] in
      check "a provider error is preserved without default lookup"
        (refused Problem.PartialEmpty (lower_case ~original_selection:broken "leaf_case"));
      let resolver = Source_selection.create ~contexts:[source_theory] theory in
      let other = Kernel.make_constant (Theory.signature theory) ("RecursionExample.spine.case", []) in
      let wrong _ = Source_selection.resolve resolver other in
      check "a provider cannot substitute another nominal case operator"
        (refused Problem.CaseBinding (lower_case ~original_selection:wrong "leaf_case")));
  run "source case recovery shares cancellation with its actual proof work" (fun () ->
      let entered = ref false and cancelled = ref false and reached = ref false in
      let control = Search_control.start {Search_control.default with
          cancelled = (fun () -> !cancelled);
          trace = Some (fun event -> if !entered && event.Search_control.engine = "simp" then
            (reached := true; cancelled := true))} in
      let resolver = Source_selection.create ~control ~contexts:[source_theory] theory in
      let original_selection constant =
        let selected = Source_selection.resolve resolver constant in entered := true; selected in
      check "cancellation after original resolution is not turned into ordinary refusal"
        (try ignore (lower_case ~control ~original_selection "leaf_case"); false
         with Search_control.Cancelled -> !reached))

let () =
  run "canonical selected cases have closed contractions from their own rules" (fun () ->
      let selection = selected_case "tree.case" in
      let input, result = case_signature 3 selection in
      let receipt = chosen (Case_operator.certify ~context:source_theory theory ~input ~result selection) in
      check "every actual constructor is represented once" (List.length (Case_operator.branches receipt) = 3);
      check "every contraction is closed and constructive"
        (List.for_all (fun (branch : Case_operator.branch) -> closed_constructive branch.contraction)
          (Case_operator.branches receipt));
      check "selected equations are retained exactly"
        (List.equal (fun first last -> Syntax.compare_thm first last = 0)
          selection.equations (Case_operator.equations receipt));
      ignore (chosen (Case_operator.validate ~context:source_theory theory selection receipt)));
  run "case type schemes are freshened before nested instance matching" (fun () ->
      let selection = selected_case "tree.case" in
      let input, result = case_signature 3 selection in
      let generic = chosen (Case_operator.certify ~context:source_theory theory ~input ~result selection) in
      let first, _ = Syntax.destruct_function_type (Kernel.type_of selection.constant) in
      let alpha, beta = Syntax.destruct_function_type first in
      let nested = Kernel.make_type (Theory.signature theory) ("RecursionExample.tree", [alpha]) in
      let substitution = [nested, Kernel.to_type_variable alpha; nested, Kernel.to_type_variable beta] in
      let constant = Kernel.instantiate substitution selection.constant in
      let equations = List.map (Kernel.instantiate_type_variables substitution) selection.equations in
      let selection = chosen (Equation_bundle.entry (Theory.signature theory) ~constant ~equations ~origin:selection.origin) in
      let input, result = case_signature 3 selection in
      let receipt = chosen (Case_operator.certify ~context:source_theory theory ~input ~result selection) in
      check "nested constructor contractions remain closed"
        (List.for_all (fun (branch : Case_operator.branch) -> closed_constructive branch.contraction)
          (Case_operator.branches receipt));
      check "another type instance cannot consume a generic case receipt"
        (refused Problem.CaseBinding (Case_operator.validate ~context:source_theory theory selection generic)));
  run "case metadata never replaces the actual selected implementation" (fun () ->
      let selection = selected_case "tree.case" in
      let input, result = case_signature 3 selection in
      let receipt = chosen (Case_operator.certify ~context:source_theory theory ~input ~result selection) in
      let rec arguments index ty =
        if index = 4 then [] else
        let domain, range = Syntax.destruct_function_type ty in
        Kernel.make_variable ("argument" ^ string_of_int index, domain) :: arguments (index + 1) range in
      let variables = arguments 0 (Kernel.type_of selection.constant) in
      let application = Syntax.make_applications (selection.constant, variables) in
      let tautology = Logic.generalise_list variables (Conversion.reflexive application) in
      let changed = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:selection.constant
          ~equations:[tautology] ~origin:{label = "explicit self equation"; source = None}) in
      check "canonical registry equations cannot rescue a selected self rule"
        (refused Problem.CaseCoverage (Case_operator.certify ~context:source_theory theory ~input ~result changed));
      check "a prior receipt cannot authorize a changed selection"
        (refused Problem.CaseBinding (Case_operator.validate ~context:source_theory theory changed receipt));
      let duplicate = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:selection.constant
          ~equations:(selection.equations @ selection.equations) ~origin:selection.origin) in
      check "extra overlapping selected constructor equations are refused"
        (refused Problem.CaseCoverage (Case_operator.certify ~context:source_theory theory ~input ~result duplicate));
      let ghost = Kernel.make_variable ("ghost", Kernel.make_type_variable "Ghost") in
      let extra = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:selection.constant
          ~equations:(List.map (Logic.generalise ghost) selection.equations) ~origin:selection.origin) in
      check "unused universal binders are not silently dropped"
        (refused Problem.CaseShape (Case_operator.certify ~context:source_theory theory ~input ~result extra));
      let foreign = (success (check_document (Foundation.create (Bootstrap.create ())) "theory ForeignCase where")).theory in
      check "another nominal signature cannot consume the receipt"
        (match Case_operator.validate foreign selection receipt with Error _ -> true | Ok () -> false));
  run "case contraction proofs preserve actual selected world requirements" (fun () ->
      let selection = selected_case "tree.case" in
      let equations = List.map (Kernel.lift (World.classical)) selection.equations in
      let higher = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:selection.constant
          ~equations ~origin:selection.origin) in
      let input, result = case_signature 3 higher in
      check "the supplied equations really carry C grade" (List.for_all (at World.classical) equations);
      check "C selected equations cannot obtain an I receipt"
        (refused Problem.Grade (Case_operator.certify ~context:source_theory theory ~input ~result higher));
      let receipt = chosen (Case_operator.certify ~world:World.classical ~context:source_theory
          theory ~input ~result higher) in
      check "contractions retain their actual C proof requirement"
        (List.for_all (fun (branch : Case_operator.branch) -> at World.classical branch.contraction)
          (Case_operator.branches receipt));
      check "a C receipt cannot be consumed at I"
        (refused Problem.Grade (Case_operator.validate ~context:source_theory theory higher receipt)));
  run "case certification cancellation propagates from its actual work" (fun () ->
      let selection = selected_case "tree.case" in
      let input, result = case_signature 3 selection in
      (* Certification's first poll admits the request; every later one, made
         while the interface, contractions and evidence are checked, cancels
         it. *)
      let armed = ref false and polls = ref 0 in
      let control = Search_control.start {Search_control.default with
          cancelled = (fun () -> !armed && (incr polls; !polls > 1))} in
      armed := true;
      check "cancellation during certification is not an ordinary refusal"
        (try ignore (Case_operator.certify ~control ~context:source_theory theory ~input ~result selection); false
         with Search_control.Cancelled -> !polls > 1));
  run "case certification and revalidation share caller work budgets" (fun () ->
      let selection = selected_case "tree.case" in
      let input, result = case_signature 3 selection in
      let receipt = chosen (Case_operator.certify ~context:source_theory theory ~input ~result selection) in
      let exhaust operation =
        let control = Search_control.start {Search_control.default with max_steps = 2} in
        Search_control.step control;
        let exhausted = try ignore (operation control); false with Search_control.Resource_limit _ -> true in
        exhausted && Search_control.used control > 1 in
      check "certification retains the caller's precharged tiny allowance"
        (exhaust (fun control -> Case_operator.certify ~control ~context:source_theory theory ~input ~result selection));
      check "revalidation does not allocate a fresh hidden proof allowance"
        (exhaust (fun control -> Case_operator.validate ~control ~context:source_theory theory selection receipt)))
let target ?(profile = Compatibility.ocaml.id) () =
  let config = chosen (Profile.parse (Source.make ~uri:"file:///recursion.toml" ~version:1 (Printf.sprintf {|version = 1
theories = ["RecursionExample", "Language.Extraction.Recursion"]
roots = ["RecursionExample.selected_copy"]
[targets.native]
profile = %S
|} profile))) in
  List.hd config.targets
let rust_client ?(external_client = false) ?(client = {|fn make(depth: usize) -> Spine {
    if depth == 0 { Spine::Stop } else { Spine::Next(link::Link::new(make(depth - 1))) }
}
fn depth(value: Spine) -> usize {
    match value { Spine::Stop => 0, Spine::Next(rest) => 1 + depth(rest.into_inner()) }
}
fn main() {
    assert_eq!(depth(copy(make(0))), 0);
    assert_eq!(depth(copy(make(20))), 20);
    assert_eq!(depth(selected_copy(make(0))), 0);
    assert_eq!(depth(selected_copy(make(30))), 30);
}
|}) candidate =
  Native_client.rust ~external_client ~client candidate
let ocaml_client = Native_client.ocaml
let configured text = chosen (Profile.parse (Source.make ~uri:"file:///modules.toml" ~version:1 text))
let generate_configured configuration =
  let target = List.hd configuration.Profile.targets in
  let plan = Plan.build ~implementations:(implementation ["selected_stop"; "selected_next"])
      ~registry:Backend.defaults ~profile:target.profile ~contexts:[source_theory] theory configuration.roots in
  Generation.build ~registry:Backend.defaults ~target theory plan
let source_text candidate =
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.Native.artifacts).contents

let () =
  run "plain source patterns report requested and actual correspondence worlds separately" (fun () ->
      let module J = Graded_wire.Json in
      let constant = Kernel.make_constant (Theory.signature theory) ("RecursionExample.head", []) in
      let signature = Theory.signature theory in
      let identity = match constant with Kernel.Constant (identity, _) -> identity | _ -> assert false in
      let declared = Option.get (Code_registry.find (Theory.environment source_theory).code identity) in
      let higher = chosen (Equation_bundle.entry signature ~constant
          ~equations:[Kernel.lift (World.classical) declared.equations]
          ~origin:{label = "actual C-graded head equations"; source = None}) in
      let implementations = chosen (Equation_bundle.select [chosen (Equation_bundle.make ~name:"classical-head" [higher])]) in
      let generate world implementations =
        let plan = Plan.build ~world ~implementations ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
            ~contexts:[source_theory] theory ["RecursionExample.head"] in
        let events = ref [] in
        let result = Generation.build ~world ~on_functional_event:(fun event -> events := event :: !events)
            ~registry:Backend.defaults ~target:(target ()) theory plan in
        let source = J.member "functional" (Generation.json result) in
        let item = J.member "items" source |> J.as_array |> List.find (fun item ->
            J.member "constant" (J.member "symbol" item) = J.String "RecursionExample.head") in
        result, source, item, List.rev !events in
      List.iter (fun (world, implementations, proof_world) ->
        let result, source, item, events = generate world implementations in
        check "the nonrecursive source still generates" (Generation.successful result);
        check "final reporting distinguishes requested world from actual theorem grade"
          (J.member "requestedWorld" source = J.String (World_name.name world) &&
           J.member "correspondenceWorld" item = J.String (World_name.name proof_world) &&
           J.member "caseRecoveries" item = J.Array []);
        check "live item certification carries the actual world without inventing early proofs"
          (List.for_all (fun (event : Functional_program.event) -> event.requested_world = world &&
             (if event.state = Recovering || event.state = Reifying then Option.is_none event.correspondence_world else true)) events &&
           List.exists (fun (event : Functional_program.event) -> event.state = Source_certified &&
             event.correspondence_world = Some proof_world &&
             J.member "requestedWorld" (Functional_program.event_json event) = J.String (World_name.name world) &&
             J.member "correspondenceWorld" (Functional_program.event_json event) = J.String (World_name.name proof_world)) events))
        [World.intuitionistic, Equation_bundle.empty, World.intuitionistic;
         World.classical, Equation_bundle.empty, World.intuitionistic;
         World.classical, implementations, World.classical];
      let result, source, item, events = generate World.intuitionistic implementations in
      check "C equations rejected at I cannot acquire an apparent I proof"
        (Option.is_none result.candidate &&
         J.member "requestedWorld" source = J.String "I" && J.member "correspondenceWorld" item = J.Null &&
         List.for_all (fun (event : Functional_program.event) -> Option.is_none event.correspondence_world) events));
  run "shared generation retains live case provenance in successful and failed item reports" (fun () ->
      let module J = Graded_wire.Json in
      let generate implementations =
        let plan = Plan.build ~implementations ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
            ~contexts:[source_theory] theory ["RecursionExample.leaf_case"; "RecursionExample.copy"] in
        let live = ref [] in
        let generated = Generation.build ~registry:Backend.defaults ~target:(target ())
            ~on_functional_event:(fun event -> match event.Functional_program.recovery with
              | Some (Case_recovery case) -> live := (event.constant, case) :: !live
              | _ -> ()) theory plan in
        let program = Option.get generated.functional in
        let caller = List.find (fun (item : Functional_program.item) ->
            fst (Syntax.destruct_constant item.symbol.constant) = "RecursionExample.leaf_case") program.items in
        let retained = List.filter_map (fun (constant, case) ->
            if Kernel.term_equal constant caller.symbol.constant then Some case else None) (List.rev !live) in
        check "completed item and live events carry exactly the same case ledger"
          (List.map Functional_lower.case_event_json caller.case_events =
           List.map Functional_lower.case_event_json retained);
        let report = Generation.json generated in
        let item = J.member "items" (J.member "functional" report) |> J.as_array |> List.find (fun item ->
            J.member "constant" (J.member "symbol" item) = J.String "RecursionExample.leaf_case") in
        check "final JSON retains the exact per-item ledger"
          (J.member "caseRecoveries" item = J.Array (List.map Functional_lower.case_event_json caller.case_events));
        generated, caller, program in
      let generated, caller, _ = generate Equation_bundle.empty in
      check "successful canonical case recovery is reported independently of native-byte claims"
        (Generation.successful generated && caller.state = Source_certified &&
         List.map (fun (event : Functional_lower.case_event) -> event.state) caller.case_events =
           [Case_started; Case_certified]);
      let bundle = chosen (Equation_bundle.of_facts ~name:"case-self" theory
          ~constant:"RecursionExample.tree.case" ~facts:["RecursionExample.tree_case_loop"]) in
      let generated, caller, program = generate (chosen (Equation_bundle.select [bundle])) in
      check "failed selected cases retain provenance and do not stop independent roots"
        (Option.is_none generated.candidate && caller.state = Failed &&
         List.map (fun (event : Functional_lower.case_event) -> event.state) caller.case_events = [Case_started; Case_failed] &&
         List.exists (fun (item : Functional_program.item) -> item.state = Source_certified &&
           fst (Syntax.destruct_constant item.symbol.constant) = "RecursionExample.copy") program.items));
  run "program admission retains checked singleton recursion and progress" (fun () ->
      let events = ref [] in
      let program = Functional_program.build ~on_event:(fun event -> events := event :: !events)
          theory (Plan.functional_selection (selected "copy")) in
      check "source correspondence remains independently successful" (Functional_program.successful program);
      check "proved recursion is still a cyclic selected graph" (not (Functional_program.acyclic program));
      check "proved self loop has no outstanding SCC" (program.requires_recursion = []);
      check "only actual selected copy is ordered" (List.length program.order = 1);
      check "ordered copy retains its abstract receipt" (Option.is_some (List.hd program.order).recursion);
      ignore (chosen (Functional_program.validate_execution program));
      check "execution checking is traced" (List.exists (fun (event : Functional_program.event) ->
          event.state = Checking_recursion) !events);
      check "actual execution proof is traced" (List.exists (fun (event : Functional_program.event) ->
          event.state = Recursion_certified) !events));
  run "refused execution keeps its source proof and exact selected-call reason" (fun () ->
      let events = ref [] in
      let program = Functional_program.build ~on_event:(fun event -> events := event :: !events)
          theory (Plan.functional_selection (selected
            ~implementations:(implementation ["selected_loop"]) "selected_copy")) in
      check "tautological source equality is preserved" (Functional_program.successful program);
      check "unproved self loop remains outstanding" (List.length program.requires_recursion = 1);
      check "refused recursion is excluded from native order" (program.order = []);
      check "actual decrease diagnosis survives native admission"
        (refused Problem.RecursionDecrease (Functional_program.validate_execution program));
      check "selected SCC refusal retains the general recursion diagnosis"
        (refused Problem.FunctionalRecursion (Functional_program.validate_execution program));
      check "actual refusal and reasons are traced" (List.exists (fun (event : Functional_program.event) ->
          event.state = Recursion_refused &&
          List.exists (fun problem -> problem.Problem.code = Problem.RecursionDecrease) event.problems) !events));
  run "a mutual call cycle recurses on its shared group past a matched counter" (fun () ->
      let program = Functional_program.build theory (Plan.functional_selection (selected "within")) in
      check "both members are admitted by the group's joint induction"
        (program.requires_recursion = []);
      ignore (chosen (Functional_program.validate_execution program)));
  run "a call cycle's step keeps a call on a locally defined value within its definition" (fun () ->
      let program = Functional_program.build theory (Plan.functional_selection (selected "granted")) in
      check "both members are admitted by the group's joint induction"
        (program.requires_recursion = []);
      ignore (chosen (Functional_program.validate_execution program));
      let chained = Functional_program.build theory (Plan.functional_selection (selected "chained")) in
      check "a call whose state needs another call's result is refused as an escape"
        (refused Problem.RecursionEscape (Functional_program.validate_execution chained)));
  run "a self call on a locally defined value is kept within its definition or refused" (fun () ->
      let certified name =
        let definition = definition (selected name) name in
        Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code in
      check "a definition at the top of the step keeps its call within it"
        (match certified "outlasts" with
         | Ok receipt -> closed_constructive (Functional_recursion.totality receipt)
         | Error _ -> false);
      check "a definition inside an operation is refused as an escape before any proof"
        (refused Problem.RecursionEscape (certified "outlasts_within")));
  run "a call cycle splits a case inside a conjunction and a count beside its input" (fun () ->
      List.iter (fun name ->
          let program = Functional_program.build theory (Plan.functional_selection (selected name)) in
          check (name ^ " is admitted by the group's joint induction") (program.requires_recursion = []);
          ignore (chosen (Functional_program.validate_execution program))) ["guarded"; "counted"]);
  run "execution checking does not swallow trace failures" (fun () ->
      check "recursion progress callback propagates unchanged"
        (try ignore (Functional_program.build ~on_event:(fun event ->
             if event.Functional_program.state = Checking_recursion then failwith "recursion trace")
             theory (Plan.functional_selection (selected "copy"))); false
         with Failure message -> String.equal message "recursion trace"));
  run "an explicit private model overlay preserves source matching contexts" (fun () ->
      check "the source program has no extraction-model dependency"
        (Option.is_none (Theory.find_fact source_theory (Ident.of_string
            "Language.Extraction.Recursion.evaluates_recur_iff")));
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
          ~contexts:[source_theory] theory ["RecursionExample.copy"] in
      let program = Functional_program.build theory (Plan.functional_selection plan) in
      check "the selected definition retains the actual declaring context"
        (match (List.hd program.items).symbol.context with Some context -> context == source_theory | None -> false);
      check "private overlay proofs yield an admitted operational account"
        (List.length program.order = 1 && program.requires_recursion = []);
      ignore (chosen (Functional_program.validate_execution program));
      let unmodelled = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
          ~contexts:[source_theory] source_theory ["RecursionExample.copy"] in
      let unmodelled = Functional_program.build source_theory (Plan.functional_selection unmodelled) in
      check "an absent operational model is diagnosed without changing source certification"
        (Functional_program.successful unmodelled && refused Problem.RecursionModel
           (Functional_program.validate_execution unmodelled)));
  run "the model is the one visible package, never one chosen among several" (fun () ->
      let workspace = Graded_editor.Workspace.create "../src/mathematics" in
      let root = Theory_name.of_string "RecursionTwoModels" and source = Theory_name.of_string "RecursionExample" in
      let read name =
        let text = if name = source then Some fixture
          else if name = root then Some {|theory RecursionTwoModels where
open import Language.Extraction.Recursion
import RecursionExample

/// A second declaration of the same model.
native_mapping second : computation α β where
  recursion evaluates
  return evaluates_return_iff
  recur evaluates_recur_iff
  calls evaluates_calls_iff
  results call_results_nil_iff call_results_cons_iff
  bind evaluates_bind_iff
|} else None in
        match text with None -> Graded_editor.Workspace.read workspace name
        | Some text -> Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:0 text) in
      let two_models, source_theory = match Theory_loader.load (Theory_loader.create ?verifier:(Library_fixture.verifier ()) foundation) ~read root with
        | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
        | Ok (_, entry) -> entry.theory, List.assoc source entry.dependencies in
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id
          ~contexts:[source_theory] two_models ["RecursionExample.copy"] in
      let program = Functional_program.build two_models (Plan.functional_selection plan) in
      check "two visible models are refused rather than chosen between"
        (refused Problem.RecursionModel (Functional_program.validate_execution program)));
  run "completed generation separates source recursion proofs and failed execution" (fun () ->
      let module J = Graded_wire.Json in
      let generate facts = Generation.build ~registry:Backend.defaults ~target:(target ())
          theory (selected ~implementations:(implementation facts) "selected_copy") in
      let proved = generate ["selected_stop"; "selected_next"] |> Generation.json in
      let items = J.member "items" (J.member "functional" proved) |> J.as_array in
      check "actual selected recursion model appears in the item ledger" (List.exists (fun item ->
          match J.member "recursion" item with
          | J.Object _ as receipt -> J.member "state" receipt = J.String "source-call-model-certified"
          | _ -> false) items);
      check "call-model evidence does not certify a native runtime or bytes"
        (J.member "nativeModelChecked" proved = J.Bool false && J.member "serializedBytesChecked" proved = J.Bool false);
      let failed = generate ["selected_loop"] in
      let report = Generation.json failed in
      check "failed operational admission preserves source certification" (J.member "sourceCertified" report = J.Bool true);
      check "failed execution preserves the actual closed source-proof world"
        (J.member "items" (J.member "functional" report) |> J.as_array |> List.exists (fun item ->
          J.member "constant" (J.member "symbol" item) = J.String "RecursionExample.selected_copy" &&
          J.member "correspondenceWorld" item = J.String "I"));
      check "malicious selected loop emits no candidate" (Option.is_none failed.candidate);
      let failures = J.member "recursionProblems" (J.member "functional" report) |> J.as_array in
      check "actual selected-call failure remains in completed item ledger" (List.exists (fun item ->
          J.member "problems" item |> J.as_array |> List.exists (fun problem ->
              J.member "code" problem = J.String "export.recursion.decrease")) failures);
      check "every native item receives a terminal failed-generation status"
        (not (List.is_empty failed.native_states) && List.for_all (fun (event : Functional_native.event) ->
            event.state = Blocked || event.state = Failed) failed.native_states));
  run "Rust emits actual recursive constructor copying from checked selected bodies" (fun () ->
      let profile = Compatibility.rust.id in
      let plan = Plan.build ~implementations:(implementation ["selected_stop"; "selected_next"])
          ~registry:Backend.defaults ~profile ~contexts:[source_theory] theory
          ["RecursionExample.copy"; "RecursionExample.selected_copy"] in
      let generated = Generation.build ~registry:Backend.defaults ~target:(target ~profile ()) theory plan in
      check "actual recursive source and selected named bundle serialize" (Generation.successful generated);
      let candidate = Option.get generated.candidate in
      let code = (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents in
      check "recursive owning data receives a native link" (contains code "Link<Spine>");
      check "actual recursive calls remain in both selected native bodies"
        (contains code "copy(" && contains code "selected_copy(" && contains code "Link::new");
      check "source docs accompany native data and recursive functions"
        (contains code "/// A finite recursive record" && contains code "/// Preserve every constructor"
         && contains code "/// Its selected code equations");
      rust_client candidate;
      let failed = Generation.build ~registry:Backend.defaults ~target:(target ~profile ()) theory
          (selected ~profile ~implementations:(implementation ["selected_loop"]) "selected_copy") in
      check "malicious self equality cannot pass Rust admission"
        (Option.is_none failed.candidate && List.exists (fun problem ->
            problem.Problem.code = Problem.RecursionDecrease) failed.problems));
  run "nested Rust APIs preserve private recursive helpers and crate helper access" (fun () ->
      let text = {|version = 1
theories = ["RecursionExample", "Language.Extraction.Recursion"]
roots = ["RecursionExample.wrapped_copy", "RecursionExample.selected_copy", "RecursionExample.wrapped_head"]
[targets.rs]
profile = "rust-2024-v1"
[targets.rs.symbols."RecursionExample.copy"]
modules = ["api"]
visibility = "private"
[targets.rs.symbols."RecursionExample.wrapped_copy"]
name = "copy"
modules = ["api", "original"]
visibility = "public"
[targets.rs.symbols."RecursionExample.selected_copy"]
name = "copy"
modules = ["api", "optimized"]
visibility = "public"
[targets.rs.symbols."RecursionExample.head"]
modules = ["internal", "helpers"]
visibility = "crate"
[targets.rs.symbols."RecursionExample.wrapped_head"]
name = "tail"
modules = ["api"]
visibility = "public"
[targets.rs.datatypes."RecursionExample.spine"]
modules = ["model", "recursive"]
visibility = "public"
|} in
      let configuration = configured text in
      let generated = generate_configured configuration in
      check "nested recursive API serializes with exact declared access" (Generation.successful generated);
      let candidate = Option.get generated.candidate in
      let code = source_text candidate in
      check "private recursive helper remains private inside a public ancestor"
        (contains code "\n    fn copy(" && contains code "pub mod original" && contains code "pub mod optimized");
      check "crate helper and its module path retain crate visibility"
        (contains code "pub(crate) mod internal" && contains code "pub(crate) mod helpers" && contains code "pub(crate) fn head(");
      check "real type, value and constructor references are lexically qualified"
        (contains code "super::copy(" && contains code "super::internal::helpers::head("
         && contains code "use crate::model::recursive::Spine;");
      let docs = (List.find (fun (artifact : Native.artifact) -> artifact.role = Documentation) candidate.artifacts).contents in
      check "documentation identifies repeated names by their actual module paths"
        (contains docs "## api::copy" && contains docs "## api::original::copy"
         && contains docs "## api::optimized::copy" && contains docs "## model::recursive::Spine");
      rust_client ~external_client:true ~client:{|use model::recursive::Spine;
fn make(depth: usize) -> Spine {
    if depth == 0 { Spine::Stop } else { Spine::Next(link::Link::new(make(depth - 1))) }
}
fn depth(value: Spine) -> usize {
    match value { Spine::Stop => 0, Spine::Next(rest) => 1 + depth(rest.into_inner()) }
}
fn main() {
    assert_eq!(depth(api::original::copy(make(20))), 20);
    assert_eq!(depth(api::optimized::copy(make(30))), 30);
    assert_eq!(depth(api::tail(make(5))), 4);
}
|} candidate;
      let target = List.hd configuration.targets in
      let private_target = {target with symbols = List.map (fun (symbol : Profile.symbol) ->
          if symbol.constant = "RecursionExample.head" then {symbol with visibility = Some Layout.Private} else symbol) target.symbols} in
      let failed = generate_configured {configuration with targets = [private_target]} in
      check "a private sibling helper is refused with the exact caller and remedy"
        (Option.is_none failed.candidate && List.exists (fun problem ->
            problem.Problem.code = Problem.FunctionalVisibility && contains problem.message "api::tail"
            && contains problem.message "internal::helpers::head" && contains problem.message "explicitly select crate/public") failed.problems));
  run "crate APIs may use a private root datatype without exposing it publicly" (fun () ->
      let configuration = configured {|version = 1
theories = ["RecursionExample", "Language.Extraction.Recursion"]
roots = ["RecursionExample.copy"]
[targets.rs]
profile = "rust-2024-v1"
[targets.rs.symbols."RecursionExample.copy"]
modules = ["operations"]
visibility = "crate"
[targets.rs.datatypes."RecursionExample.spine"]
visibility = "private"
|} in
      let generated = generate_configured configuration in
      check "root-private types are accessible throughout their crate" (Generation.successful generated);
      let candidate = Option.get generated.candidate in
      let code = source_text candidate in
      check "type privacy and crate function visibility are preserved exactly"
        (contains code "\nenum Spine" && not (contains code "pub enum Spine") && contains code "pub(crate) fn copy(");
      rust_client ~client:{|fn main() {
    let input = Spine::Next(link::Link::new(Spine::Stop));
    assert!(matches!(operations::copy(input), Spine::Next(_)));
}
|} candidate;
      let target = List.hd configuration.targets in
      let leaking = {target with symbols = List.map (fun (symbol : Profile.symbol) ->
          {symbol with visibility = Some Layout.Public}) target.symbols} in
      let failed = generate_configured {configuration with targets = [leaking]} in
      check "external exposure of that private root type is refused"
        (Option.is_none failed.candidate && List.exists (fun problem ->
            problem.Problem.code = Problem.FunctionalVisibility && contains problem.message "operations::copy"
            && contains problem.message "datatype Spine" && contains problem.message "external users") failed.problems);
      let nested = {target with datatypes = List.map (fun (datatype : Profile.datatype) ->
          {datatype with modules = Some ["model"]}) target.datatypes} in
      let failed = generate_configured {configuration with targets = [nested]} in
      check "private nested types do not cover a crate API's audience"
        (Option.is_none failed.candidate && List.exists (fun problem ->
            problem.Problem.code = Problem.FunctionalVisibility && contains problem.message "operations::copy"
            && contains problem.message "model::Spine" && contains problem.message "whole crate") failed.problems));
  run "a call passing a locally defined value stays within its definition" (fun () ->
      let definition = definition (selected "follow_named") "follow_named" in
      let receipt = chosen (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code) in
      check "the call under a local definition has finite totality" (closed_constructive (Functional_recursion.totality receipt));
      ignore (chosen (Functional_recursion.validate ~equations:definition.symbol.equations theory definition.code receipt)));
  run "a case within a local definition takes its calls apart branch by branch" (fun () ->
      let definition = definition (selected "follow_slots") "follow_slots" in
      let receipt = chosen (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code) in
      check "the calls in the case's branches have finite totality" (closed_constructive (Functional_recursion.totality receipt));
      ignore (chosen (Functional_recursion.validate ~equations:definition.symbol.equations theory definition.code receipt)));
  run "optimized recursive identity is certified from its selected equations" (fun () ->
      let implementations = implementation ["selected_stop"; "selected_next"] in
      let definition = definition (selected ~implementations "selected_copy") "selected_copy" in
      let receipt = chosen (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code) in
      check "selected provenance retained" (Option.is_some definition.symbol.implementation);
      check "the actual selected body contains recursion" (List.exists (Kernel.term_equal definition.code.source) definition.code.globals);
      check "original declaration hint is unnecessary" (closed_constructive (Functional_recursion.totality receipt)));
  run "selected identity equations admit independent calls without a recursion hint" (fun () ->
      let bundle = chosen (Equation_bundle.of_facts ~name:"selected-tree" theory
          ~constant:"RecursionExample.selected_tree"
          ~facts:["RecursionExample.selected_leaf"; "RecursionExample.selected_fork"; "RecursionExample.selected_triple"]) in
      let implementations = chosen (Equation_bundle.select [bundle]) in
      let definition = definition (selected ~implementations "selected_tree") "selected_tree" in
      let receipt = chosen (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code) in
      check "actual multiple-call selection retains finite execution" (closed_constructive (Functional_recursion.totality receipt)));
  run "independent-call batches admit accumulators and invariant calls in embedded branches" (fun () ->
      let repaint = definition (selected "repaint") "repaint" in
      let receipt = chosen (Functional_recursion.certify ~equations:repaint.symbol.equations theory repaint.code) in
      check "a batch whose calls change the colour has finite execution"
        (closed_constructive (Functional_recursion.totality receipt));
      (* Its embedded branch's handler calls on a field of the input
         whatever the handler's own fields, so the call runs before the step. *)
      let embedded = definition (selected "embedded_copy") "embedded_copy" in
      let receipt = chosen (Functional_recursion.certify ~equations:embedded.symbol.equations theory embedded.code) in
      check "an embedded branch's invariant call has finite execution"
        (closed_constructive (Functional_recursion.totality receipt)));
  run "result-dependent recursive inputs do not inherit independent-call admission" (fun () ->
      let bundle = chosen (Equation_bundle.of_facts ~name:"nested-tree" theory
          ~constant:"RecursionExample.selected_tree" ~facts:["RecursionExample.selected_leaf";
            "RecursionExample.selected_nested"; "RecursionExample.selected_triple"]) in
      let implementations = chosen (Equation_bundle.select [bundle]) in
      let definition = definition (selected ~implementations "selected_tree") "selected_tree" in
      check "nested selected calls are refused at their actual input"
        (refused Problem.RecursionDecrease
           (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code)));
  run "tautological self equations cannot certify execution" (fun () ->
      let implementations = implementation ["selected_loop"] in
      let definition = definition (selected ~implementations "selected_copy") "selected_copy" in
      check "f=f is rejected at its actual nondecreasing call"
        (refused Problem.RecursionDecrease
           (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code)));
  run "native clients run functions mapped through a nested list" (fun () ->
      List.iter (fun profile ->
          let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts:[source_theory] theory
              ["RecursionExample.relabel"; "RecursionExample.labels"; "RecursionExample.same_bush"] in
          let generated = Generation.build ~registry:Backend.defaults ~target:(target ~profile ()) theory plan in
          check (profile ^ " generates functions over a nested datatype: " ^ String.concat "; "
                   (List.map Problem.text generated.problems)) (Generation.successful generated);
          let candidate = Option.get generated.candidate in
          if profile = Compatibility.rust.id then
            rust_client ~client:{|fn listed<T: Clone>(list: &List<T>) -> Vec<T> {
    match list {
        List::Nil => vec![],
        List::Cons(head, tail) => [vec![head.clone()], listed(tail)].concat(),
    }
}
fn children(bushes: Vec<Bush<u8>>) -> link::Link<List<Bush<u8>>> {
    link::Link::new(bushes.into_iter().rev().fold(List::Nil, |tail, bush| List::Cons(bush, link::Link::new(tail))))
}
fn main() {
    let sample = Bush::Shrub(1, children(vec![
        Bush::Shrub(2, children(vec![])),
        Bush::Shrub(3, children(vec![Bush::Shrub(4, children(vec![]))])),
    ]));
    assert_eq!(listed(&labels(sample.clone())), vec![1, 2, 3, 4]);
    assert_eq!(listed(&labels(relabel(&|label: u8| label * 10, sample.clone()))), vec![10, 20, 30, 40]);
    // The comparison is mapped curried over the children.
    let same = |left: Bush<u8>, right: Bush<u8>| matches!(
        same_bush(&|a: u8, b: u8| if a == b { Bool::True } else { Bool::False }, left, right),
        Bool::True
    );
    assert!(same(sample.clone(), sample.clone()));
    assert!(!same(sample.clone(), relabel(&|label: u8| label + 1, sample.clone())));
    assert!(!same(sample.clone(), Bush::Shrub(1, children(vec![Bush::Shrub(2, children(vec![]))]))));
}
|} candidate
          else
            ocaml_client ~client:{|let rec listed = function Nil -> [] | Cons (head, tail) -> head :: listed tail
let rec children = function [] -> Nil | bush :: rest -> Cons (bush, children rest)
let sample = Shrub (1, children [Shrub (2, Nil); Shrub (3, children [Shrub (4, Nil)])])
let () =
  assert (listed (labels sample) = [1; 2; 3; 4]);
  assert (listed (labels (relabel (fun label -> label * 10) sample)) = [10; 20; 30; 40]);
  let same left right = same_bush (fun a b -> if a = b then True else False) left right = True in
  assert (same sample sample);
  assert (not (same sample (relabel (fun label -> label + 1) sample)));
  assert (not (same sample (Shrub (1, children [Shrub (2, Nil)]))))
|} candidate)
        [Compatibility.ocaml.id; Compatibility.rust.id]);
  run "native clients run a recursion that splits codata by its view constructors" (fun () ->
      List.iter (fun profile ->
          let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts:[source_theory] theory
              ["RecursionExample.skip"; "RecursionExample.first_or"; "RecursionExample.Emit"; "RecursionExample.Halt"] in
          let generated = Generation.build ~registry:Backend.defaults ~target:(target ~profile ()) theory plan in
          check (profile ^ " generates skip: " ^ String.concat "; "
                   (List.map Problem.text generated.problems)) (Generation.successful generated);
          let candidate = Option.get generated.candidate in
          if profile = Compatibility.rust.id then
            rust_client ~client:{|fn steps(count: usize) -> Spine {
    if count == 0 { Spine::Stop } else { Spine::Next(link::Link::new(steps(count - 1))) }
}
fn main() {
    let sample = emit(1u8, emit(2, halt()));
    assert_eq!(first_or(0, skip(steps(0), sample.clone())), 1);
    assert_eq!(first_or(0, skip(steps(1), sample.clone())), 2);
    assert_eq!(first_or(9, skip(steps(5), sample)), 9);
}
|} candidate
          else
            ocaml_client ~client:{|let rec steps count = if count = 0 then Stop else Next (steps (count - 1))
let rec ones = lazy ({ view = Emit (1, ones) } : int sequence_layer)
let () =
  let sample = emit 1 (emit 2 halt) in
  assert (first_or 0 (skip (steps 0) sample) = 1);
  assert (first_or 0 (skip (steps 1) sample) = 2);
  assert (first_or 9 (skip (steps 5) sample) = 9);
  assert (first_or 0 (skip (steps 1000) ones) = 1)
|} candidate)
        [Compatibility.ocaml.id; Compatibility.rust.id]);
  run "a helper in the same call cycle has no earlier operational account" (fun () ->
      let bundle = chosen (Equation_bundle.of_facts ~name:"ping" theory ~constant:"RecursionExample.ping"
          ~facts:["RecursionExample.ping_stop"; "RecursionExample.ping_next"]) in
      let plan = selected ~implementations:(chosen (Equation_bundle.select [bundle])) "ping" in
      let program = Functional_program.build theory (Plan.functional_selection plan) in
      let names = List.map (fun constant -> fst (Syntax.destruct_constant constant)) program.requires_recursion in
      check "both members of the mutual cycle remain unadmitted"
        (List.mem "RecursionExample.ping" names && List.mem "RecursionExample.pong" names);
      check "execution validation refuses the cycle"
        (refused Problem.FunctionalRecursion (Functional_program.validate_execution program)));
  run "stored and selected callables are pure source values" (fun () ->
      List.iter (fun name ->
          let definition = definition (selected name) name in
          let receipt = chosen (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code) in
          check (name ^ " invokes a callable after its self call with checked finite execution")
            (closed_constructive (Functional_recursion.totality receipt))) ["invoke_marked"; "invoke_selected"];
      let definition = definition (selected "constant_chain") "constant_chain" in
      let receipt = chosen (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code) in
      check "a source lambda without self calls is an ordinary computed value"
        (closed_constructive (Functional_recursion.correctness receipt)));
  run "a self call inside a source lambda that does not depend on it runs before the step" (fun () ->
      let definition = definition (selected "escape_marked") "escape_marked" in
      let receipt = chosen (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code) in
      check "the invariant call is part of the finite call computation"
        (closed_constructive (Functional_recursion.correctness receipt)
         && closed_constructive (Functional_recursion.totality receipt)));
  run "native clients run a family of calls through a function-space field" (fun () ->
      let generate profile =
        let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts:[source_theory] theory
            ["RecursionExample.fold_fan"; "RecursionExample.graft"; "RecursionExample.follow";
             "RecursionExample.follow_from"; "RecursionExample.follow_through"] in
        Generation.build ~registry:Backend.defaults ~target:(target ~profile ()) theory plan in
      let generated = generate Compatibility.ocaml.id in
      check ("OCaml generates a fold through a function-space field: " ^ String.concat "; "
               (List.map Problem.text generated.problems)) (Generation.successful generated);
      ocaml_client ~client:{|let sample = Hub (10, fun b -> if b then Blade 1 else Hub (20, fun c -> if c then Blade 2 else Blade 3))
let total tree = fold_fan (fun x -> x) (fun i h -> i + h true + h false) tree
let () =
  assert (total sample = 36);
  assert (total (graft sample (fun x -> Blade (x * 2))) = 42);
  assert (total (graft sample (fun x -> Hub (x, fun _ -> Blade 0))) = 36);
  assert (follow (fun i -> i > 15) sample = 2);
  assert (follow (fun i -> i < 15) sample = 1);
  assert (follow_from (fun s i -> i > s) (fun s -> s - 10) sample 15 = 2);
  assert (follow_from (fun s i -> i > s) (fun s -> s + 10) sample 15 = 3);
  assert (follow_from (fun s i -> i > s) (fun s -> s + 10) sample 5 = 1);
  assert (follow_through (fun s i -> i > s) (fun s -> s - 10) sample 15 = 2);
  assert (follow_through (fun s i -> i > s) (fun s -> s + 10) sample 5 = 1)
|} (Option.get generated.candidate);
      let generated = generate Compatibility.rust.id in
      check ("Rust generates a fold through a function-space field: " ^ String.concat "; "
               (List.map Problem.text generated.problems)) (Generation.successful generated);
      (* The family is a stored closure owning clones of the callbacks. *)
      rust_client ~client:{|fn sample() -> Fan<i64, i64, bool> {
    Fan::Hub(10, Rc::new(|b: bool| if b { Fan::Blade(1) } else {
        Fan::Hub(20, Rc::new(|c: bool| if c { Fan::Blade(2) } else { Fan::Blade(3) }))
    }))
}
fn total(tree: Fan<i64, i64, bool>) -> i64 {
    fold_fan(|x: i64| x, |i: i64, h: Rc<dyn Fn(bool) -> i64>| i + h(true) + h(false), tree)
}
fn main() {
    assert_eq!(total(sample()), 36);
    assert_eq!(total(graft(sample(), |x: i64| Fan::Blade(x * 2))), 42);
    assert_eq!(total(graft(sample(), |x: i64| Fan::Hub(x, Rc::new(|_: bool| Fan::Blade(0))))), 36);
    let after = follow(|i: i64| i > 15);
    assert_eq!(after(sample()), 2);
    assert_eq!(after(sample()), 2);
    assert_eq!(follow(|i: i64| i < 15)(sample()), 1);
    let down = follow_from(|&s: &i64, i: i64| i > s, |s: i64| s - 10);
    assert_eq!(down(sample(), 15), 2);
    assert_eq!(down(sample(), 15), 2);
    let up = follow_from(|&s: &i64, i: i64| i > s, |s: i64| s + 10);
    assert_eq!(up(sample(), 15), 3);
    assert_eq!(up(sample(), 5), 1);
    let through = follow_through(|&s: &i64, i: i64| i > s, |s: i64| s - 10, sample());
    assert_eq!(through(15), 2);
    assert_eq!(through(15), 2);
    assert_eq!(follow_through(|&s: &i64, i: i64| i > s, |s: i64| s + 10, sample())(5), 1);
}
|} (Option.get generated.candidate));
  run "a callback lent to a call is not moved by a later argument of the same call" (fun () ->
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts:[source_theory] theory
          ["RecursionExample.walk_both"] in
      let generated = Generation.build ~registry:Backend.defaults ~target:(target ~profile:Compatibility.rust.id ()) theory plan in
      check ("Rust generates a call lending a callback before a later argument takes it: " ^ String.concat "; "
               (List.map Problem.text generated.problems)) (Generation.successful generated);
      rust_client ~client:{|fn chain(values: &[u64]) -> Chain<u64> {
    values.iter().rev().fold(Chain::End, |rest, &value| Chain::Link(value, link::Link::new(rest)))
}
fn length(value: Chain<u64>) -> usize {
    match value { Chain::End => 0, Chain::Link(_, rest) => 1 + length(rest.into_inner()) }
}
fn main() {
    let double = |value: u64| 2 * value;
    let next = |value: u64| value + 1;
    assert_eq!(length(walk_both(double, next, 7, chain(&[1, 2]), chain(&[3]))), 10);
    assert_eq!(length(walk_both(double, next, 7, chain(&[]), chain(&[3, 4]))), 2);
}
|} (Option.get generated.candidate));
  run "a self call passing its source lambda's binder after the input is a call of the curried step" (fun () ->
      let definition = definition (selected "escape_dependent") "escape_dependent" in
      let receipt = chosen (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code) in
      check "the call at the smaller input has a closed constructive account"
        (closed_constructive (Functional_recursion.correctness receipt)
         && closed_constructive (Functional_recursion.totality receipt));
      ignore (chosen (Functional_recursion.validate ~equations:definition.symbol.equations theory definition.code receipt)));
  let accounted name =
    let definition = definition (selected name) name in
    let receipt = chosen (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code) in
    check "the recursion has a closed constructive account"
      (closed_constructive (Functional_recursion.correctness receipt)
       && closed_constructive (Functional_recursion.totality receipt));
    ignore (chosen (Functional_recursion.validate ~equations:definition.symbol.equations theory definition.code receipt)) in
  run "a self call at the smaller input without its trailing arguments is a call of the curried step" (fun () ->
      accounted "join";
      accounted "join_by");
  run "an argument rebuilt from the fields its parameter matched passes the parameter unchanged" (fun () ->
      accounted "pairwise";
      accounted "pairwise_deep");
  run "a curried step descends on a count it can case on before the parameters it returns a function of" (fun () ->
      accounted "reverse_at");
  run "a lambda binder named as a field of another branch is not that field" (fun () ->
      accounted "trim_at");
  run "a call keeping its input whole beside a call on its tail is accounted by functional induction" (fun () ->
      let definition = definition (selected "common") "common" in
      let receipt = chosen (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code) in
      check "the functional induction principle is the proof rule"
        (Option.is_some (Functional_recursion.functional_induction receipt));
      check "the recursion has a closed constructive account"
        (closed_constructive (Functional_recursion.correctness receipt)
         && closed_constructive (Functional_recursion.totality receipt));
      ignore (chosen (Functional_recursion.validate ~equations:definition.symbol.equations theory definition.code receipt)));
  run "a self call whose input is its source lambda's binder escapes the call computation" (fun () ->
      let definition = definition (selected "twice_labels") "twice_labels" in
      check "the escaping call is refused at its lambda"
        (refused Problem.RecursionEscape
           (Functional_recursion.certify ~equations:definition.symbol.equations theory definition.code)));
  run "foreign receipts and changed selections are rejected" (fun () ->
      let first = definition (selected "copy") "copy" in
      let receipt = chosen (Functional_recursion.certify ~equations:first.symbol.equations theory first.code) in
      let next = definition (selected ~implementations:(implementation ["selected_stop"; "selected_next"]) "selected_copy") "selected_copy" in
      check "another actual source cannot reuse the receipt"
        (refused Problem.RecursionBinding
           (Functional_recursion.validate ~equations:next.symbol.equations theory next.code receipt));
      check "an empty selected equation set is refused"
        (refused Problem.RecursionEquations (Functional_recursion.validate ~equations:[] theory first.code receipt));
      let foreign = (success (check_document (Foundation.create (Bootstrap.create ())) "theory Foreign where")).theory in
      check "foreign nominal signature is refused"
        (refused Problem.RecursionSignature
           (Functional_recursion.validate ~equations:first.symbol.equations foreign first.code receipt)));
  run "an execution receipt cannot authorize a different actual type instance" (fun () ->
      let generic = definition (selected "copy_chain") "copy_chain" in
      let receipt = chosen (Functional_recursion.certify ~equations:generic.symbol.equations theory generic.code) in
      (* The plan of the caller also holds the generic constant beside the
         instance, so the instance is found by its actual type. *)
      let program = Functional_program.build theory (Plan.functional_selection (selected "copy_bit_chain")) in
      let instance = Option.get (List.find_map (fun (item : Functional_program.item) ->
          if fst (Syntax.destruct_constant item.symbol.constant) = "RecursionExample.copy_chain"
             && not (Kernel.term_equal item.symbol.constant generic.code.source) then item.definition else None) program.items) in
      check "the same declaration has different actual source types"
        (not (Kernel.term_equal generic.code.source instance.code.source));
      check "typed source and equation binding is rechecked before consumption"
        (refused Problem.RecursionBinding (Functional_recursion.validate
           ~equations:instance.symbol.equations theory instance.code receipt)));
  run "execution proof work shares the request budget" (fun () ->
      let definition = definition (selected "copy") "copy" in
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "resource exhaustion propagates instead of mathematical rejection"
        (try ignore (Functional_recursion.certify ~control ~equations:definition.symbol.equations theory definition.code); false
         with Search_control.Resource_limit _ -> true));
  finish ()
