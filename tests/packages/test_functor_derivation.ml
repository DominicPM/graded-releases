(** The structural map, membership, universal predicate and relator of a
    parametric datatype: their equations and laws at datatypes with one and
    with several live parameters, fixed parameters, function and product
    fields, and recursion, and the refusals. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let base, imports = match Library_fixture.load_all (Foundation.create bootstrap) [ "Function.Basic"; "Relation.Basic" ] with
  | base :: imports -> base, imports
  | [] -> assert false

(* The fixture with lists registered as a container, for datatypes stored in
   lists. *)
let listed = lazy (match Library_fixture.load_all (Foundation.create bootstrap)
                           [ "Function.Basic"; "Relation.Basic"; "Data.List.Basic"; "Data.List.Container" ] with
  | base :: imports -> base, imports
  | [] -> assert false)

let registered = {|derivation map by structural_map where
  identity = Function.Basic.identity,
  compose = Function.Basic.compose
using Function.Basic.identity.def Function.Basic.compose.def

derivation member by structural_member

derivation every by structural_every

derivation related by structural_related where
  identity = Relation.Basic.identity,
  compose = Relation.Basic.compose,
  converse = Function.Basic.flip
using Relation.Basic.identity.def Relation.Basic.compose.def Function.Basic.flip.def

|}

let registrations = "theory Example where\n\n" ^ registered

let checked text = check_document ~imports base (registrations ^ text)

(* A sequence type with its operations written by hand, declared before the
   registrations so that a standalone request may adopt them. *)
let sequences = {|theory Example where

data seq α = Empty | More α (seq α)

fun seq_map : (α → β) → seq α → seq β where
  seq_map f Empty = Empty |
  seq_map f (More x s) = More (f x) (seq_map f s)

fun seq_any : (α → prop) → seq α → prop where
  seq_any P Empty = ⊥ |
  seq_any P (More x s) = (P x ∨ seq_any P s)

def seq_member : α → seq α → prop where
  seq_member y s = seq_any (λx. y = x) s

fun seq_all : (α → prop) → seq α → prop where
  seq_all P Empty = ⊤ |
  seq_all P (More x s) = (P x ∧ seq_all P s)

fun seq_related : (α → β → prop) → seq α → seq β → prop where
  seq_related R Empty t = (t = Empty) |
  seq_related R (More x s) t = (case t of Empty ⇒ ⊥ | More y u ⇒ R x y ∧ seq_related R s u)

fun seq_forget : (α → β) → seq α → seq β where
  seq_forget f Empty = Empty |
  seq_forget f (More x s) = Empty

|} ^ registered

let adopting text = check_document ~imports base (sequences ^ text)

let refused name expected text = fails_reporting name expected (fun () -> success (checked text))

let fact theory name = Option.map (fun (fact : Theory.fact) -> fact.theorems) (Theory.find_fact theory (Ident.of_string name))

(* A statement on one line, as the printer lays it out. *)
let shown theory theorem =
  String.concat " " (List.filter (( <> ) "") (List.map String.trim (String.split_on_char '\n'
    (Printer.string_of_term (Printer.options (Theory.syntax theory)) (Kernel.conclusion theorem)))))

let law_names = [ "map.simps"; "member.simps"; "every.simps"; "related.simps"; "map_identity"; "map_compose"; "member_map";
                  "map_congruence"; "every_member"; "related_equal"; "related_mono"; "related_converse"; "related_compose";
                  "related_map_left"; "related_map_right"; "related_refl"; "related_member" ]

(* Every law is published, and each of its theorems is closed and
   intuitionistic. *)
let published theory prefix names =
  List.iter (fun name ->
      let name = prefix ^ "." ^ name in
      match fact theory name with
      | Some (_ :: _ as theorems) -> check (name ^ " is closed and intuitionistic") (List.for_all closed_constructive theorems)
      | Some [] | None -> check (name ^ " is published") false) names

let states theory name index expected =
  match fact theory name with
  | Some theorems when List.length theorems > index ->
      check_eq (name ^ " states its law") ~show:Fun.id expected (shown theory (List.nth theorems index))
  | _ -> check (name ^ " is published") false

let interfaces theory = List.length (Container_interface_registry.entries (Theory.environment theory).container_interfaces)

(* Whether a theorem's statement mentions the named constant. *)
let mentions name theorem =
  let rec occurs term =
    if Syntax.is_constant term then fst (Syntax.destruct_constant term) = name
    else if Syntax.is_application term then
      let operator, operand = Syntax.destruct_application term in
      occurs operator || occurs operand
    else Syntax.is_abstraction term && occurs (snd (Syntax.destruct_abstraction term)) in
  occurs (Kernel.conclusion theorem)

let tree = {|data tree α = Leaf | Node (tree α) α (tree α)
  deriving (map, member, every, related)

|}

let () =
  run "a recursive datatype with one live parameter" (fun () ->
      let result = success (checked (tree ^ {|codata forest α where
  label : α,
  branches : tree (forest α)
|})) in
      let theory = result.theory in
      published theory "Example.tree" law_names;
      check "the map and relator are registered as a container interface" (interfaces theory = 1);
      (match fact theory "Example.forest.coinduct" with
       | Some [ coinduct ] ->
           check "codata observing the datatype compares by its relator" (contains (shown theory coinduct) "Example.tree.related")
       | _ -> check "the codata is declared" false);
      states theory "Example.tree.map.simps" 1
        "∀f x1 x2 x3. Example.tree.map f (Example.Node x1 x2 x3) = Example.Node (Example.tree.map f x1) (f x2) (Example.tree.map f x3)";
      states theory "Example.tree.member.simps" 1
        "∀y x1 x2 x3. Example.tree.member y (Example.Node x1 x2 x3) ⇔ Example.tree.member y x1 ∨ y = x2 ∨ Example.tree.member y x3";
      states theory "Example.tree.related.simps" 0
        "∀(R : α → β → prop) (t : Example.tree β). Example.tree.related R Example.Leaf t ⇔ (case t of Example.Leaf ⇒ ⊤ | Example.Node _ _ _ ⇒ ⊥)";
      states theory "Example.tree.map_identity" 1 "∀t. Example.tree.map (λx. x) t = t";
      states theory "Example.tree.map_compose" 0
        "∀f g t. Example.tree.map f (Example.tree.map g t) = Example.tree.map (Function.Basic.compose f g) t";
      states theory "Example.tree.map_congruence" 0
        "∀f g s t. s = t ⇒ (∀x. Example.tree.member x t ⇒ f x = g x) ⇒ Example.tree.map f s = Example.tree.map g t";
      check "the congruence law is a named fact, not a congruence of the simplifier"
        (match fact theory "Example.tree.map_congruence" with
         | Some [ law ] ->
             not (List.exists (fun rule -> Kernel.alpha_equal (Kernel.conclusion rule) (Kernel.conclusion law))
               (Simp.congruences (Theory.simplifier theory ~control:(Search_control.start Search_control.default))))
         | _ -> false);
      states theory "Example.tree.every_member" 0
        "∀P t. Example.tree.every P t ⇔ (∀x. Example.tree.member x t ⇒ P x)";
      states theory "Example.tree.related_equal" 0 "∀s t. Example.tree.related Relation.Basic.identity s t ⇔ s = t";
      states theory "Example.tree.related_converse" 0
        "∀(R : α → β → prop) (s : Example.tree α) (t : Example.tree β). Example.tree.related (Function.Basic.flip R) t s ⇔ Example.tree.related R s t";
      states theory "Example.tree.related_compose" 0
        "∀(R : α → β → prop) (S : β → γ → prop) (s : Example.tree α) (t : Example.tree β) (u : Example.tree γ). Example.tree.related R s t ⇒ Example.tree.related S t u ⇒ Example.tree.related (Relation.Basic.compose R S) s u";
      states theory "Example.tree.related_map_left" 0
        "∀(R : β → γ → prop) (f : α → β) (s : Example.tree α) (t : Example.tree γ). Example.tree.related R (Example.tree.map f s) t ⇔ Example.tree.related (Function.Basic.compose R f) s t";
      states theory "Example.tree.related_member" 0
        "∀(R : α → β → prop) (s : Example.tree α) (t : Example.tree β) (x : α). Example.tree.related R s t ⇒ Example.tree.member x s ⇒ (∃(y : β). Example.tree.member y t ∧ R x y)");
  run "several live parameters, a fixed one, products and functions" (fun () ->
      let result = success (checked {|data choice ι α β = First α | Second β | Both (α × β) | Many (ι → β) (choice ι α β)
  deriving (map, member, every, related)
|}) in
      let theory = result.theory in
      published theory "Example.choice"
        (List.filter (fun name -> not (List.mem name [ "member.simps"; "every.simps" ])) law_names
         @ [ "member₁.simps"; "member₂.simps"; "every₁.simps"; "every₂.simps" ]);
      check "member and every are numbered" (fact theory "Example.choice.member.simps" = None);
      check "a law of one parameter is stated at each"
        (Option.map List.length (fact theory "Example.choice.member_map") = Some 2);
      check_eq "the fixed parameter stays fixed" ~show:Fun.id
        "(α → γ) → (β → δ) → Example.choice ι α β → Example.choice ι γ δ"
        (Printer.string_of_type (Printer.options (Theory.syntax theory))
           (Kernel.constant_type (Theory.signature theory) "Example.choice.map"));
      states theory "Example.choice.map.simps" 3
        "∀(f₁ : α → γ) (f₂ : β → δ) (x1 : ι → β) (x2 : Example.choice ι α β). Example.choice.map f₁ f₂ (Example.Many x1 x2) = Example.Many (Function.Basic.compose f₂ x1) (Example.choice.map f₁ f₂ x2)";
      states theory "Example.choice.every₂.simps" 3
        "∀(P : β → prop) (x1 : ι → β) (x2 : Example.choice ι α β). Example.choice.every₂ P (Example.Many x1 x2) ⇔ (∀(s : ι). P (x1 s)) ∧ Example.choice.every₂ P x2");
  run "derivations in another order state the same laws" (fun () ->
      let result = success (checked {|data reader ρ α = Pure α | Local (ρ → α) (ρ × α) | Nest (reader ρ α) ρ
  deriving (related, every, member, map)

data holder ρ α = Empty | Hold α (reader ρ (holder ρ α))
  deriving (map, member, every, related)
|}) in
      published result.theory "Example.reader" law_names;
      check "a function or pair field holding the parameter registers an interface, as does a datatype stored in it"
        (interfaces result.theory = 2);
      states result.theory "Example.holder.member.simps" 1
        ("∀(y : α) (x1 : α) (x2 : Example.reader ρ (Example.holder ρ α)). Example.holder.member y (Example.Hold x1 x2) ⇔ "
         ^ "y = x1 ∨ (∃(t : Example.holder ρ α). Example.reader.member t x2 ∧ Example.holder.member y t)");
      states result.theory "Example.reader.member.simps" 1
        "∀(y : α) (x1 : ρ → α) (x2 : Prelude.Product.product ρ α). Example.reader.member y (Example.Local x1 x2) ⇔ (∃(s : ρ). y = x1 s) ∨ y = Prelude.Product.snd x2";
      (* Holders relate through the reader's lift, which is proved exact. *)
      published result.theory "Example.holder" [ "related.simps"; "related_equal"; "related_mono"; "related_converse";
                                                 "related_compose"; "related_map_left"; "related_map_right"; "related_refl";
                                                 "related_member" ];
      states result.theory "Example.holder.related.simps" 1
        ("∀(R : α → β → prop) (x1 : α) (x2 : Example.reader ρ (Example.holder ρ α)) (t : Example.holder ρ β). "
         ^ "Example.holder.related R (Example.Hold x1 x2) t ⇔ (case t of Example.Empty ⇒ ⊥ | Example.Hold y1 y2 ⇒ "
         ^ "R x1 y1 ∧ Example.reader.related (Example.holder.related R) x2 y2)"));
  run "an interface is registered once all four operations exist" (fun () ->
      let result = success (checked {|data option α = Absent | Present α
  deriving (map, member, every, related)

data pairs α = Pairs α α
  deriving (map, related)

codata stream α where
  head : α,
  tail : option (stream α)
|}) in
      check "a datatype without recursion registers an interface, and one without membership none"
        (interfaces result.theory = 1);
      (match fact result.theory "Example.stream.coinduct" with
       | Some [ coinduct ] ->
           check "codata observing it compares by its relator" (contains (shown result.theory coinduct) "Example.option.related")
       | _ -> check "the codata is declared" false));
  run "an interface records each operation's own equations, and codata through it simplifies only its observations" (fun () ->
      let interface = "data option α = Absent | Present α\n  deriving (map, member, every, related)\n" in
      let before = (success (checked interface)).theory in
      (* The codata is declared in a theory of its own, so that the rules
         it adds are those its simplifier has beyond the interface's. *)
      let after = (success (check_document ~imports:(imports @ [ before ]) ~uri:"memory:///Observing.grd" base {|theory Observing where

open import Example

codata stream α where
  head : α,
  tail : option (stream α)

lemma tail_unfold:
  shows tail (unfold_stream step s) = option.map (unfold_stream step) (Prelude.Product.snd (step s))
by simp
|})).theory in
      let operations = [ "map"; "related"; "member"; "every" ] in
      let operation name = "Example.option." ^ name in
      (match Container_interface_registry.entries (Theory.environment before).container_interfaces with
       | [ entry ] ->
           let records name equations ~support =
             check (name ^ " equations are recorded") (List.exists (mentions (operation name)) equations);
             check (name ^ " equations state it, or what it is stated through")
               (List.for_all (fun equation -> mentions (operation name) equation || List.exists (fun constant -> mentions constant equation) support) equations);
             List.iter (fun other -> if other <> name then
                 check (name ^ " equations do not state " ^ other)
                   (not (List.exists (mentions (operation other)) equations))) operations in
           records "map" entry.map_equations ~support:[];
           records "related" entry.related_equations ~support:[ "Example.option.case" ];
           check "the relation lift's equations bring the eliminator they are stated through"
             (List.exists (mentions "Example.option.case") entry.related_equations);
           records "member" entry.member_equations ~support:[];
           records "every" entry.every_equations ~support:[]
       | _ -> check "one interface is registered" false);
      let rules theory = Simp.simp_rules (Theory.environment theory).simplifier in
      let known = rules before in
      let gained = List.filter (fun rule ->
          not (List.exists (fun old -> Kernel.alpha_equal (Kernel.conclusion old) (Kernel.conclusion rule)) known))
          (rules after) in
      let own rule = mentions "Observing.unfold_stream" rule || Option.fold ~none:false
          ~some:(fun name -> String.starts_with ~prefix:"Observing.stream." name)
          (Container_layer.internal_constant (Kernel.conclusion rule)) in
      check "the codata's observations join the simplifier" (List.exists (mentions "Observing.unfold_stream") gained);
      List.iter (fun rule ->
          check ("only the codata's own rules join the simplifier, not " ^ shown after rule) (own rule)) gained;
      check "an observation of an unfolding simplifies" (Option.is_some (fact after "Observing.tail_unfold")));
  run "a phantom parameter is live and holds no element" (fun () ->
      let result = success (checked "data tag α = Tag\n  deriving (map, member)\n") in
      published result.theory "Example.tag" [ "map.simps"; "member.simps"; "map_identity"; "member_map"; "map_congruence" ];
      states result.theory "Example.tag.member.simps" 0 "∀y. Example.tag.member y Example.Tag ⇔ ⊥");
  run "the operations are recorded for later derivations" (fun () ->
      let result = success (checked tree) in
      let state = Environment.derivations (Environment.create (Theory.environment result.theory)) in
      (match Derivation_registry.made_by state ~handler:"structural_map" ~datatype:(Ident.of_string "Example.tree") with
       | Some (registration, made) ->
           check "the registration is found" (Ident.to_string registration.name = "Example.map");
           check "the map is recorded" (List.map fst made.operations = [ "map" ]);
           check "its equations are recorded" (List.mem_assoc "simps" made.laws)
       | None -> check "the map is made" false);
      check "a registry with results joins with itself"
        (List.length (Derivation_registry.results (Derivation_registry.merge [ state; state ]))
         = List.length (Derivation_registry.results state)));
  run "existing operations are adopted and their laws proved" (fun () ->
      let result = success (adopting {|deriving (map, member, every, related) for seq where
  map = seq_map,
  member = seq_member,
  every = seq_all,
  related = seq_related
using seq_map.simps seq_member.def seq_any.simps seq_all.simps seq_related.simps
|}) in
      let theory = result.theory in
      published theory "Example.seq" (List.filter (fun name -> not (String.ends_with ~suffix:".simps" name)) law_names);
      check "adopted operations are registered as a container interface" (interfaces theory = 1);
      check "an adopted operation publishes no equations of its own" (fact theory "Example.seq.map.simps" = None);
      states theory "Example.seq.map_compose" 0 "∀f g t. Example.seq_map f (Example.seq_map g t) = Example.seq_map (Function.Basic.compose f g) t";
      states theory "Example.seq.related_member" 0
        "∀(R : α → β → prop) (s : Example.seq α) (t : Example.seq β) (x : α). Example.seq_related R s t ⇒ Example.seq_member x s ⇒ (∃(y : β). Example.seq_member y t ∧ R x y)";
      fails_reporting "an operation without the structural equations is refused"
        "deriving map for seq α: the facts given do not show that seq_forget satisfies ∀f x1 x2. seq_forget f (More x1 x2) = More (f x1) (seq_forget f x2)"
        (fun () -> success (adopting "deriving map for seq where\n  map = seq_forget\nusing seq_forget.simps\n"));
      fails_reporting "a binding names a derivation asked for" "deriving: where binds every, which is neither a derivation asked for nor an operation of a container interface"
        (fun () -> success (adopting "deriving map for seq where\n  every = seq_all\nusing seq_all.simps\n"));
      fails_reporting "an operation of another shape is refused"
        "deriving map for seq α: seq_all does not have a type of the form"
        (fun () -> success (adopting "deriving map for seq where\n  map = seq_all\nusing seq_all.simps\n")));
  run "an operation is adopted at a datatype declared after the registration" (fun () ->
      let result = success (checked {|data chain α = End | Link α (chain α)

fun chain_map : (α → β) → chain α → chain β where
  chain_map f End = End |
  chain_map f (Link x c) = Link (f x) (chain_map f c)

deriving map for chain where
  map = chain_map
using chain_map.simps
|}) in
      states result.theory "Example.chain.map_identity" 0 "∀t. Example.chain_map Function.Basic.identity t = t";
      refused "a derivation defining an operation is still asked for in the declaration"
        "chain is declared in this theory after member is registered; write deriving member at the end of its declaration"
        "data chain α = End | Link α (chain α)\n\nderiving member for chain\n");
  run "a request in another theory publishes beneath the datatype" (fun () ->
      let declared = success (check_document ~imports base {|theory Example where

data box α = Box α | Boxes (box α) (box α)
|}) in
      let result = success (check_document ~uri:"memory:///Other.grd" ~imports:(declared.theory :: imports) base
                              ("theory Other where\n\n" ^ registered ^ "deriving (map, member) for Example.box\n")) in
      published result.theory "Example.box" [ "map.simps"; "member.simps"; "map_identity"; "member_map" ];
      states result.theory "Example.box.map.simps" 0 "∀f x1. Example.box.map f (Example.Box x1) = Example.Box (f x1)");
  run "a datatype without a live parameter is refused" (fun () ->
      refused "an enumeration has nothing to map"
        "deriving map for colour: no parameter occurs only as a field, in the codomain of a function or in a product"
        "data colour = Red | Green\n  deriving map\n";
      refused "a parameter in a function's domain is fixed"
        "deriving map for sink α: no parameter occurs only as a field"
        "data sink α = Sink (α → α)\n  deriving map\n";
      let box = "data box α = Box α\n  deriving map\n\n" in
      refused "a map cannot lift a function's domain"
        "deriving map for consumer α: no parameter occurs only as a field"
        (box ^ "data consumer α = Consume (box α → ℕ)\n  deriving map\n");
      refused "an invariant argument under a map stays fixed"
        "deriving map for endo α: no parameter occurs only as a field"
        (box ^ "data endo α = Endo (box (α → α))\n  deriving map\n");
      refused "a map alone gives no membership operation"
        "only map can be derived through the maps of ordinary fields"
        (box ^ "data wrapper α = Wrap (box α)\n  deriving (map, member)\n"));
  run "a registration is checked by the shapes of its vocabulary" (fun () ->
      let declared text = success (check_document ~imports base ("theory Example where\n\n" ^ text)) in
      fails_reporting "a term of the wrong type is refused"
        "structural_map: identity must have a type of the form α → α, not (α → β) → (γ → α) → γ → β"
        (fun () -> declared "derivation map by structural_map where\n  identity = Function.Basic.compose,\n  compose = Function.Basic.compose\nusing Function.Basic.compose.def\n");
      fails_reporting "a missing fact is named by its shape"
        "structural_map: no fact given rewrites Function.Basic.compose g f x to g (f x)"
        (fun () -> declared "derivation map by structural_map where\n  identity = Function.Basic.identity,\n  compose = Function.Basic.compose\nusing Function.Basic.identity.def\n");
      fails_reporting "a scheme without roles binds none" "structural_member has no role identity"
        (fun () -> declared "derivation member by structural_member where\n  identity = Function.Basic.identity\n"));
  run "maps compose through a scalar and a list of assignments" (fun () ->
      let base, imports = Lazy.force listed in
      let result = success (check_document ~imports base (registrations ^ {|data scalar α = Literal | Subquery α | Call (Data.List.Basic.list (scalar α))
  deriving (map, member, every, related)

data assignment α = Assign ℕ (scalar α)
  deriving map

data action α = Update (Data.List.Basic.list (assignment α)) | Delete | Keep
  deriving map

lemma update_subquery:
  shows action.map f (Update (Data.List.Basic.Cons (Assign i (Subquery q)) xs)) =
          Update (Data.List.Basic.Cons (Assign i (Subquery (f q))) (Data.List.Basic.map (assignment.map f) xs))
  by simp
|})) in
      List.iter (fun name -> published result.theory name [ "map.simps"; "map_identity"; "map_compose" ])
        [ "Example.assignment"; "Example.action" ]);
  run "a datatype stored in a list registers no container interface without the relation lift" (fun () ->
      let base, imports = Lazy.force listed in
      let nested text = check_document ~imports base (registrations ^ text) in
      let result = success (nested {|data rose α = Node α (Data.List.Basic.list (rose α))
  deriving (map, member, every)
|}) in
      let theory = result.theory in
      check "no container interface is registered without the relation lift" (interfaces theory = 1));
  run "a datatype stored in a list is related through the list" (fun () ->
      let base, imports = Lazy.force listed in
      let nested text = check_document ~imports base (registrations ^ text) in
      let result = success (nested {|data rose α = Node α (Data.List.Basic.list (rose α))
  deriving (map, member, every, related)
|}) in
      let theory = result.theory in
      published theory "Example.rose" [ "related.simps"; "related_equal"; "related_mono"; "related_converse";
                                        "related_compose"; "related_map_left"; "related_map_right"; "related_refl";
                                        "related_member" ];
      states theory "Example.rose.related.simps" 0
        ("∀(R : α → β → prop) (x1 : α) (x2 : Data.List.Basic.list (Example.rose α)) (t : Example.rose β). "
         ^ "Example.rose.related R (Example.Node x1 x2) t ⇔ (case t of Example.Node y1 y2 ⇒ R x1 y1 ∧ "
         ^ "Data.List.Relation.related (Example.rose.related R) x2 y2)");
      states theory "Example.rose.related_converse" 0
        ("∀(R : α → β → prop) (s : Example.rose α) (t : Example.rose β). "
         ^ "Example.rose.related (Function.Basic.flip R) t s ⇔ Example.rose.related R s t");
      states theory "Example.rose.related_member" 0
        ("∀(R : α → β → prop) (s : Example.rose α) (t : Example.rose β) (x : α). Example.rose.related R s t ⇒ "
         ^ "Example.rose.member x s ⇒ (∃(y : β). Example.rose.member y t ∧ R x y)");
      check "the operations are registered as a container interface beside the list's" (interfaces theory = 2));
  run "a datatype stored in lists of lists is related through both lists" (fun () ->
      let base, imports = Lazy.force listed in
      let nested text = check_document ~imports base (registrations ^ text) in
      let theory = (success (nested {|data bush α = Bush α (Data.List.Basic.list (Data.List.Basic.list (bush α)))
  deriving (map, member, every, related)
|})).theory in
      published theory "Example.bush" [ "related.simps"; "related_equal"; "related_mono"; "related_converse";
                                        "related_compose"; "related_map_left"; "related_map_right"; "related_refl";
                                        "related_member" ];
      states theory "Example.bush.related.simps" 0
        ("∀(R : α → β → prop) (x1 : α) (x2 : Data.List.Basic.list (Data.List.Basic.list (Example.bush α))) "
         ^ "(t : Example.bush β). Example.bush.related R (Example.Bush x1 x2) t ⇔ (case t of Example.Bush y1 y2 ⇒ "
         ^ "R x1 y1 ∧ Data.List.Relation.related (Data.List.Relation.related (Example.bush.related R)) x2 y2)");
      check "the operations are registered as a container interface through both lists" (interfaces theory = 2));
  run "a datatype stored in a product maps, holds and is related through both components" (fun () ->
      let theory = (success (checked {|data twin α = Single α | Twin (twin α × twin α)
  deriving (map, member, every, related)
|})).theory in
      published theory "Example.twin" law_names;
      states theory "Example.twin.map.simps" 1
        ("∀f x1. Example.twin.map f (Example.Twin x1) = Example.Twin (Prelude.Product.pair "
         ^ "(Example.twin.map f (Prelude.Product.fst x1)) (Example.twin.map f (Prelude.Product.snd x1)))");
      states theory "Example.twin.map_compose" 0
        "∀f g t. Example.twin.map f (Example.twin.map g t) = Example.twin.map (Function.Basic.compose f g) t";
      states theory "Example.twin.every.simps" 1
        ("∀P x1. Example.twin.every P (Example.Twin x1) ⇔ Example.twin.every P (Prelude.Product.fst x1) ∧ "
         ^ "Example.twin.every P (Prelude.Product.snd x1)");
      states theory "Example.twin.related.simps" 1
        ("∀(R : α → β → prop) (x1 : Prelude.Product.product (Example.twin α) (Example.twin α)) (t : Example.twin β). "
         ^ "Example.twin.related R (Example.Twin x1) t ⇔ (case t of Example.Single _ ⇒ ⊥ | Example.Twin y1 ⇒ "
         ^ "Example.twin.related R (Prelude.Product.fst x1) (Prelude.Product.fst y1) ∧ "
         ^ "Example.twin.related R (Prelude.Product.snd x1) (Prelude.Product.snd y1))");
      check "the operations are registered as a container interface" (interfaces theory = 1));
  run "a datatype stored in a function space maps, holds and is related through the function" (fun () ->
      let theory = (success (checked {|data limb α = Leaflet α | Fan α (nat → limb α)
  deriving (map, member, every, related)
|})).theory in
      published theory "Example.limb" law_names;
      states theory "Example.limb.map.simps" 1
        "∀f x1 x2. Example.limb.map f (Example.Fan x1 x2) = Example.Fan (f x1) (λindex. Example.limb.map f (x2 index))";
      check "the operations are registered as a container interface through the function" (interfaces theory = 1));
  run "lists record the test, the comparison and the total of their elements with their interface" (fun () ->
      let base, imports = Lazy.force listed in
      let theory = (success (check_document ~imports base "theory Example where\n")).theory in
      let entry = List.find (fun (entry : Container_interface_registry.entry) ->
          fst (Syntax.destruct_type entry.value_type) = "Data.List.Basic.list")
          (Container_interface_registry.entries (Theory.environment theory).container_interfaces) in
      let recorded kind =
        Option.map (fun (operation : Container_interface_registry.operation) ->
            fst (Syntax.destruct_constant operation.constant), List.length operation.laws)
          (Container_interface_registry.optional entry kind) in
      check "the test is recorded with its two laws" (recorded Equal_by = Some ("Data.List.Container.equal_by", 2));
      check "the total is recorded with its law" (recorded Total = Some ("Data.List.Container.total", 1));
      check "the comparison is recorded with its six laws" (recorded Compare_by = Some ("Data.List.Container.compare_by", 6));
      check "the map's equations exclude the laws of the optional operations"
        (List.for_all (fun law -> not (Container_interface_registry.mentions
                                         (Kernel.make_constant (Theory.signature theory)
                                            ("Data.List.Container.total", [])) law)) entry.map_equations));
  run "an optional container operation needs an interface the request registers" (fun () ->
      fails_reporting "a total without an interface"
        "deriving: total is an operation of a container interface, which this request does not register"
        (fun () -> success (adopting "deriving map for seq where\n  map = seq_map,\n  total = seq_map\nusing seq_map.simps\n"));
      fails_reporting "an unknown binding"
        "deriving: where binds sum, which is neither a derivation asked for nor an operation of a container interface (equal_by, compare_by, total)"
        (fun () -> success (adopting "deriving map for seq where\n  map = seq_map,\n  sum = seq_map\nusing seq_map.simps\n")));
  run "fields of lists hold the parameter through the lists' operations" (fun () ->
      let base, imports = Lazy.force listed in
      let theory = (success (check_document ~imports base ("theory Example where\n\nopen import Data.List.Basic\n\n" ^ registered ^ {|data two_lists α = TwoLists (list α) (list α)
  deriving (map, member, every, related)

data catenable α = Empty | Catenable α (two_lists (catenable α))
  deriving (map, member, every, related)
|}))).theory in
      published theory "Example.two_lists" law_names;
      states theory "Example.two_lists.map.simps" 0
        ("∀f x1 x2. Example.two_lists.map f (Example.TwoLists x1 x2) = "
         ^ "Example.TwoLists (Data.List.Basic.map f x1) (Data.List.Basic.map f x2)");
      states theory "Example.two_lists.member.simps" 0
        ("∀y x1 x2. Example.two_lists.member y (Example.TwoLists x1 x2) ⇔ "
         ^ "Data.List.Basic.member y x1 ∨ Data.List.Basic.member y x2");
      states theory "Example.two_lists.every.simps" 0
        "∀P x1 x2. Example.two_lists.every P (Example.TwoLists x1 x2) ⇔ Data.List.Basic.all P x1 ∧ Data.List.Basic.all P x2";
      states theory "Example.two_lists.related.simps" 0
        ("∀(R : α → β → prop) (x1 : Data.List.Basic.list α) (x2 : Data.List.Basic.list α) (t : Example.two_lists β). "
         ^ "Example.two_lists.related R (Example.TwoLists x1 x2) t ⇔ (case t of Example.TwoLists y1 y2 ⇒ "
         ^ "Data.List.Relation.related R x1 y1 ∧ Data.List.Relation.related R x2 y2)");
      published theory "Example.catenable" law_names;
      states theory "Example.catenable.member.simps" 1
        ("∀y x1 x2. Example.catenable.member y (Example.Catenable x1 x2) ⇔ y = x1 ∨ "
         ^ "(∃t. Example.two_lists.member t x2 ∧ Example.catenable.member y t)");
      check "both are registered as container interfaces beside the list's" (interfaces theory = 3));
  run "a record of two lists adopts its operations and stores a nested datatype" (fun () ->
      let base, imports = Lazy.force listed in
      let theory = (success (check_document ~imports base ({|theory Example where

open import Data.List.Basic

structure queue α = Queue
  front : list α,
  rear : list α

def queue_map : (α → β) → queue α → queue β where
  queue_map f q = Queue (map f (front q)) (map f (rear q))

def queue_member : α → queue α → prop where
  queue_member y q = (member y (front q) ∨ member y (rear q))

def queue_every : (α → prop) → queue α → prop where
  queue_every P q = (all P (front q) ∧ all P (rear q))

|} ^ registered ^ {|deriving (map, member, every, related) for queue where
  map = queue_map,
  member = queue_member,
  every = queue_every
using queue_map.def queue_member.def queue_every.def front.simps rear.simps

data catenable α = Empty | Catenable α (queue (catenable α))
  deriving (map, member, every, related)
|}))).theory in
      published theory "Example.queue" (List.filter (fun name -> not (List.mem name [ "map.simps"; "member.simps"; "every.simps" ]))
                                          law_names);
      states theory "Example.queue.member_map" 0
        "∀f t y. Example.queue_member y (Example.queue_map f t) ⇔ (∃x. Example.queue_member x t ∧ y = f x)";
      published theory "Example.catenable" law_names;
      check "both are registered as container interfaces beside the list's" (interfaces theory = 3));
  run "a datatype holding its parameter in a list and stored in lists is a container" (fun () ->
      (* The skew tree's positions run through its list of trees and end
         at its element or at a position of its list of elements; the
         bootstrapped heap is then stored in skew trees. *)
      let base, imports = Lazy.force listed in
      let theory = (success (check_document ~imports base ("theory Example where\n\nopen import Data.List.Basic\n\n" ^ registered ^ {|data skew_tree α = Node α (list α) (list (skew_tree α))
  deriving (map, member, every, related)

data boot α = Empty | Boot α (skew_tree (boot α))
  deriving (map, member, every, related)
|}))).theory in
      published theory "Example.skew_tree" law_names;
      states theory "Example.skew_tree.member.simps" 0
        ("∀y x1 x2 x3. Example.skew_tree.member y (Example.Node x1 x2 x3) ⇔ y = x1 ∨ Data.List.Basic.member y x2 ∨ "
         ^ "(∃t. Data.List.Basic.member t x3 ∧ Example.skew_tree.member y t)");
      published theory "Example.boot" law_names;
      states theory "Example.boot.member.simps" 1
        "∀y x1 x2. Example.boot.member y (Example.Boot x1 x2) ⇔ y = x1 ∨ (∃t. Example.skew_tree.member t x2 ∧ Example.boot.member y t)";
      check "both are registered as container interfaces beside the list's" (interfaces theory = 3));
  run "a datatype stored in a registered datatype reuses its certified container" (fun () ->
      (* A nested occurrence of a datatype whose interface was registered
         reads the container reconstructed when it was registered, renamed
         to the occurrence's hole: the datatype is certified once, not again
         for each datatype that stores it. *)
      let base, imports = Lazy.force listed in
      let nested text = check_document ~imports base (registrations ^ text) in
      let shrub = {|data shrub σ = Bush (Data.List.Basic.list (shrub σ)) | Bud σ ℕ
  deriving (map, member, every, related)

|} in
      let twig = {|data twig τ = Tip τ | Fork (shrub (twig τ)) (twig τ)
|} in
      let _, alone = work (fun () -> success (nested shrub)) in
      let result, together = work (fun () -> success (nested (shrub ^ twig))) in
      check "the datatype stored in shrubs is declared"
        (Option.is_some (Kernel.type_symbol_opt (Theory.signature result.theory) "Example.twig"));
      check "storing it costs under a fifth of certifying the shrubs" (5 * (together - alone) < alone));
  run "a datatype's laws cost the square of its constructors, not the cube" (fun () ->
      let wide count =
        let text = "data spread α = " ^ String.concat " | " (List.init count (fun index -> Printf.sprintf "Spread%d α" index))
                   ^ "\n  deriving related\n" in
        snd (work (fun () -> success (checked text))) in
      let narrow = wide 6 and broad = wide 12 in
      check "doubling the constructors less than quintuples the work of the relator's laws" (broad < 5 * narrow));

  run "a datatype of many constructors derives its operations in bounded work" (fun () ->
      (* The relation lift's preservation is proved by a search over the
         positions of the datatype's container; handed the pairwise
         distinctness of its constructors' positions, as facts, the search
         spent more than twice the work on twelve constructors. The work the
         derivation charges, which no load changes, is bounded. *)
      let shapes = [| "α"; "(wide α)"; "α (wide α)"; "(wide α) (wide α)"; "ℕ (wide α)"; ""; "α α"; "ℕ α (wide α)" |] in
      let text = "data wide α = " ^ String.concat " | " (List.init 12 (fun index ->
          Printf.sprintf "Wide%d %s" index shapes.(index mod Array.length shapes)))
                 ^ "\n  deriving (map, member, every, related)\n" in
      let result, charged = work (fun () -> success (checked text)) in
      check "its container is registered"
        (Option.is_some (Container_interface_registry.find (Theory.environment result.theory).container_interfaces
                           ~value_type:(Kernel.make_type (Theory.signature result.theory) ("Example.wide", [ Kernel.make_type_variable "α" ]))
                           ~parameter:(Kernel.make_type_variable "α")));
      check "the derivation charges under fifty-five million steps, where it once charged 140 million"
        (charged < 55_000_000));

  finish ()
