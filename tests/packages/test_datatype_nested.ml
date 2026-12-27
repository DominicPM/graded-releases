(* Nested datatypes: a datatype stored inside a certified container. *)

open Graded
open Kernel
open Check

module Fixture = Fixture.Make (struct let theories = [ "Data.List.Basic"; "Data.List.Container"; "Data.Maybe.Container" ] end)
open Fixture
module Erasure = Container_recursive_datatype.Make (Package) (Unit_representation)

let hole = make_type_variable "ρ"
let alpha = make_type_variable "α"

let constructor name arguments = { Datatype_spec.name = Ident.of_string name; arguments }

let nested body = Datatype_spec.Nested { body; hole; sort = 0 }

let group ?(parameters = []) name constructors =
  { Datatype_spec.parameters; sorts = [ { name = Ident.of_string name; constructors } ] }

let list ty = type_ "Data.List.Basic.list" [ ty ]

(* [data rose α = Node α (list (rose α))]. *)
let rose_spec = group ~parameters:[ "α" ] "rose" [ constructor "Node" [ Field alpha; nested (list hole) ] ]

(* [data ordinal = Nought | Successor ordinal | Limit (ℕ → ordinal)]. *)
let ordinal_spec = group "ordinal" [
    constructor "Nought" [];
    constructor "Successor" [ Rec 0 ];
    constructor "Limit" [ nested (Syntax.make_function_type (Syntax.nat_type, hole)) ] ]

let constants () = List.length (Kernel.constants (Environment.signature environment))

let statement th =
  String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.concat " " (String.split_on_char '\n'
    (Printer.string_of_term (Printer.options (Environment.syntax environment)) (conclusion th))))))

let fact_named name = try Some (fact name) with Failure _ | Not_found -> None

let same_statement name expected th = check_eq name ~show:Fun.id expected (statement th)

(* The subterm relation and a fold of a nested datatype, with the checks
   every derived theorem must pass. *)
let derived name (datatype : Datatype.t) ~fold =
  let name = Ident.of_string name in
  let subterm = match Subterm.define environment ~fact:fact_named ~datatype:name datatype with
    | Some subterm -> subterm
    | None -> failwith "no subterm relation" in
  let _, folded = Datatype_fold.define environment ~name:(Generated_name.member "fold" name) datatype
      ~result_type:Syntax.nat_type ~cases:fold in
  check "its theorems are closed and constructive"
    (List.for_all closed_constructive (datatype.induct :: datatype.cases :: datatype.recursion :: folded
                                       :: subterm.well_founded :: datatype.injective @ subterm.equations));
  subterm, folded

(* The library theories the checked documents below import, loaded once. *)
let library = lazy (
  let foundation = Foundation.create (Bootstrap.create ()) in
  foundation, Library_fixture.load_all foundation
    [ "Arithmetic.Natural.Addition"; "Data.List.Basic"; "Data.List.Container"; "Data.Maybe.Basic"; "Data.Maybe.Container";
      "Function.Basic"; "Relation.Basic" ])

let document text =
  let foundation, imports = Lazy.force library in
  check_document ~imports foundation text

(* Lists and optional values, and a theory that imports lists' container
   privately, so that a theory importing it has that container in its
   ancestry but not in scope; the prelude last. *)
let hiding = lazy (
  let foundation = Foundation.create (Bootstrap.create ()) in
  foundation, Library_fixture.load_all foundation [ "Data.List.Basic"; "Data.Maybe.Basic"; "Logic.SMT.SMTLIB.Syntax" ])

(* The message with which a theory over [imports] and [workspace] refuses
   [text]. *)
let refusal ?workspace ~imports text =
  let foundation, _ = Lazy.force hiding in
  match parse_theory (Source.make ~uri:"memory:///Prefix.grd" ~version:0 text) with
  | Error (diagnostic : Diagnostic.t) -> "unparsed: " ^ diagnostic.message
  | Ok document ->
      match Theory_document.check (Theory.import ?workspace ~name:document.name foundation imports) document with
      | Error (diagnostic : Diagnostic.t) -> diagnostic.message
      | Ok _ -> "accepted"

let check_deep_equality () =
  run "a datatype nested in a nested datatype derives its equality" (fun () ->
      (* Deriving [eq] with its container operations records [shrub]'s
         test of its elements, [shrub.equal_by], with its container, so
         that [twig], stored in it, derives its equality through it. *)
      let text = {|theory Twigs where
open import Data.Boolean.Basic
open import Data.List.Basic
open import Data.List.Container
open import Data.Nat.Equality
open import Foundations.DecidableEquality
open import Function.Basic
open import Relation.Basic

/// Two colours.
data colour = Red | Green
  deriving eq

/// Shrubs: a list of shrubs, or a leaf with a colour.
data shrub σ = Bush (list (shrub σ)) | Bud σ colour
  deriving (eq, map, member, every, related)

/// Twigs: a leaf, or a shrub of twigs beside a twig.
data twig τ = Tip τ | Fork (shrub (twig τ)) (twig τ)
  deriving eq

|} in
      match Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Twigs" text with
      | entry ->
          let theory = entry.theory in
          check "the shrub's test is recorded with its laws"
            (List.for_all (fun name -> (Theory.fact theory (Ident.of_string name)).theorems <> [])
               [ "shrub.equal_by.simps"; "shrub.equal_by_map"; "shrub.equal_by_reflects" ])
      | exception Failure message -> check ("equality through a datatype stored in lists: " ^ message) false)

let check_local_induction () =
  run "a function nested through a container in a locale context registers a closed induction principle" (fun () ->
      (* The shape of a denotation's laws over a module's components: a
         datatype nested in a list of pairs, and a function recursing
         through the list's universal under a fixed parameter of the
         context, so that the function is well-founded and its principle
         is proved with the parameter fixed. *)
      let initial = Theory.import ~name:(Theory_name.of_string "Contexts") Fixture.theory [] in
      let initial = List.fold_left (fun theory namespace ->
          fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) initial ["Data.List.Basic"; "Data.List.Container"] in
      match check_theory initial "Contexts" {|data tree α
  = Leaf α
  | Node (list (nat × tree α))

locale Fixed =
  fixes good_leaf : α → prop

context Fixed where
  fun good : tree α → prop where
    good (Leaf a) = good_leaf a |
    good (Node cs) = ∀(key, d) ← cs. good d
end
|} with
      | Error diagnostic -> check ("the context's function is declared: " ^ Diagnostic.to_string diagnostic) false
      | Ok checked ->
          let theory = checked.theory in
          let signature = Theory.signature theory in
          let good = fst (List.find (fun (name, _) -> Filename.extension name = ".good") (Kernel.constants signature)) in
          match Code_registry.find (Theory.environment theory).code (constant_symbol signature good) with
          | Some {kind = Well_founded induction; _} ->
              check "the registered principle is closed"
                (hypotheses induction = [] && context induction = []);
              check "it holds at every value of the context's parameter"
                (let parameter, _ = Syntax.destruct_forall (conclusion induction) in
                 String.equal (fst (Syntax.destruct_variable parameter)) "good_leaf")
          | Some {kind = Plain | Structural | Corecursive _; _} | None ->
              check "the function is registered as well-founded" false)

let () =
  if List.tl (Array.to_list Sys.argv) = ["--deep-equality"] then begin
    check_deep_equality ();
    finish ();
    exit 0
  end;
  check_local_induction ();
  run "a nested argument's registered container is certified from what its own theory saw" (fun () ->
      (* Batched queues register their container interface where lists'
         is visible; here it is not, and the queue's interface is still
         reconstructed from the lists' interface its theory saw. *)
      let text = {|theory Queued where

open import Data.List.Basic
import Data.Queue.Batched as Queue

/// Trees whose children wait in a batched queue.
data tree α = Leaf | Node α (Queue.batched_queue (tree α))
|} in
      match Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Queued" text with
      | entry ->
          check "the datatype nested in batched queues has its induction rule"
            (Option.is_some (Theory.find_fact entry.theory (Ident.of_string "Queued.tree.induct")))
      | exception Failure message -> check ("a datatype nested in batched queues: " ^ message) false);
  run "a call under a bounded quantifier over a nested argument's members descends" (fun () ->
      (* [∀c. c ∈ ts ⇒ ⋯] is the universal predicate [∀c ← ts. ⋯], which
         may appear beside it. *)
      let text = {|theory Bounded where

open import Data.List.Basic
open import Data.List.Container

/// Rose trees.
data rose α = Node α (list (rose α))

/// Every label satisfies the predicate.
fun good : (α → prop) → rose α → prop where
  good P (Node x ts) = (P x ∧ (∀c. c ∈ ts ⇒ good P c) ∧ (∀c ← ts. good P c))
|} in
      match Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Bounded" text with
      | entry ->
          check "a bounded quantifier over a list's members has its equation"
            (Option.is_some (Theory.find_fact entry.theory (Ident.of_string "Bounded.good.simps")))
      | exception Failure message -> check ("a bounded quantifier over a list's members: " ^ message) false);
  run "a datatype nested in a list" (fun () ->
      let rose = List.hd (Package.define_types environment rose_spec) in
      same_statement "induction over the members of a list"
        "∀p. (∀x1 u1. Data.List.Basic.all p u1 ⇒ p (Node x1 u1)) ⇒ (∀d. p d)" rose.induct;
      same_statement "cases" "∀d. ∃x1 u1. d = Node x1 u1" rose.cases;
      same_statement "recursion through the list map"
        ("∀(f1 : α → Data.List.Basic.list (rose α) → Data.List.Basic.list γ → γ). ∃!(fn : rose α → γ). "
         ^ "∀(x1 : α) (u1 : Data.List.Basic.list (rose α)). fn (Node x1 u1) = f1 x1 u1 (Data.List.Basic.map fn u1)")
        rose.recursion;
      (match (List.hd rose.constructors).arguments with
       | [ _; Datatype.Nested nesting ] ->
           same_statement "the public map's composition law"
             ("∀(f : ρ → β) (g : β → γ) (value : Data.List.Basic.list ρ). Data.List.Basic.map g (Data.List.Basic.map f value) = "
              ^ "Data.List.Basic.map (λ(x : ρ). g (f x)) value")
             nesting.composition;
           check_eq "the membership at the list's constructors" ~show:(String.concat "; ")
             [ "∀(y : ρ). Data.List.Basic.member y Data.List.Basic.Nil ⇔ ⊥";
               "∀(y : ρ) (x : ρ) (x' : Data.List.Basic.list ρ). Data.List.Basic.member y (Data.List.Basic.Cons x x') ⇔ "
               ^ "y = x ∨ Data.List.Basic.member y x'" ]
             (List.map statement nesting.member_equations);
           check "the membership at the constructors is closed and constructive"
             (List.for_all closed_constructive nesting.member_equations);
           (match nesting.relation with
            | Ok relation ->
                let related = "Data.List.Relation.related" and member = "Data.List.Basic.member" in
                let lists ty names = String.concat " " (List.map (fun name ->
                    "(" ^ name ^ " : Data.List.Basic.list " ^ ty ^ ")") names) in
                List.iter2 (fun (name, expected) law -> same_statement name expected law)
                  [ "the relation lift of equality",
                    "∀" ^ lists "ρ" [ "left"; "right" ] ^ ". " ^ related ^ " (λ(a : ρ) (b : ρ). a = b) left right ⇔ left = right";
                    "the converse of the relation lift",
                    "∀(R : ρ → β → prop) " ^ lists "ρ" [ "left" ] ^ " " ^ lists "β" [ "right" ] ^ ". " ^ related
                    ^ " (λ(y : β) (x : ρ). R x y) right left ⇔ " ^ related ^ " R left right";
                    "the relation lift of a composite",
                    "∀(R : ρ → β → prop) (S : β → γ → prop) " ^ lists "ρ" [ "left" ] ^ " " ^ lists "β" [ "right" ] ^ " "
                    ^ lists "γ" [ "other" ] ^ ". " ^ related ^ " R left right ⇒ " ^ related ^ " S right other ⇒ " ^ related
                    ^ " (λ(x : ρ) (z : γ). ∃(y : β). R x y ∧ S y z) left other";
                    "the members of related lists",
                    "∀(R : ρ → β → prop) " ^ lists "ρ" [ "left" ] ^ " " ^ lists "β" [ "right" ] ^ " (x : ρ). " ^ related
                    ^ " R left right ⇒ " ^ member ^ " x left ⇒ (∃(y : β). " ^ member ^ " y right ∧ R x y)";
                    "the relation lift depends on the members",
                    "∀(R : ρ → β → prop) (S : ρ → β → prop) " ^ lists "ρ" [ "left" ] ^ " " ^ lists "β" [ "right" ]
                    ^ ". (∀(x : ρ) (y : β). " ^ member ^ " x left ⇒ " ^ member ^ " y right ⇒ R x y ⇒ S x y) ⇒ " ^ related
                    ^ " R left right ⇒ "
                    ^ related ^ " S left right";
                    "the relation lift of an image",
                    "∀(Q : β → γ → prop) (f : ρ → β) " ^ lists "ρ" [ "value" ] ^ " " ^ lists "γ" [ "other" ] ^ ". " ^ related
                    ^ " Q (Data.List.Basic.map f value) other ⇔ " ^ related ^ " (λ(x : ρ) (z : γ). Q (f x) z) value other";
                    "the relation lift to an image",
                    "∀(Q : γ → β → prop) (f : ρ → β) " ^ lists "ρ" [ "value" ] ^ " " ^ lists "γ" [ "other" ] ^ ". " ^ related
                    ^ " Q other (Data.List.Basic.map f value) ⇔ " ^ related ^ " (λ(z : γ) (x : ρ). Q z (f x)) other value" ]
                  (List.tl (Datatype_registry.relation_laws relation));
                let r = make_variable ("R", Syntax.make_function_type (hole, Syntax.make_function_type (nesting.target, prop_type))) in
                let left = make_variable ("left", list hole) and right = make_variable ("right", list nesting.target) in
                check "the relation lift is the list's, and exactly the container's relation"
                  (Syntax.is_constant relation.related
                   && fst (Syntax.destruct_constant relation.related) = related
                   && Kernel.alpha_equal (conclusion relation.related_law) (Syntax.make_iterated_forall ([ r; left; right ],
                       Syntax.make_equation (Syntax.make_applications (relation.related, [ r; left; right ]),
                                             Datatype_registry.related nesting ~element:hole r left right))));
                check "the relation laws are closed and constructive"
                  (List.for_all closed_constructive (Datatype_registry.relation_laws relation))
            | Error reason -> check ("the list's relation lift is exact, not refused: " ^ reason) false)
       | _ -> check "a field and a nested list" false);
      same_statement "injectivity compares the lists"
        "∀x1 u1 x'1 u'1. Node x1 u1 = Node x'1 u'1 ⇔ x1 = x'1 ∧ u1 = u'1" (List.hd rose.injective);
      let x = make_variable ("x", alpha) and u = make_variable ("u", list rose.ty)
      and ys = make_variable ("ys", list Syntax.nat_type) in
      let subterm, folded = derived "rose" rose ~fold:[ Syntax.make_abstractions ([ x; u; ys ], Syntax.zero_term) ] in
      same_statement "a fold receives the folded list" "∀x1 u1. rose.fold (Node x1 u1) = Zero" folded;
      same_statement "the members of the list are subterms"
        "∀y a l. rose.subterm y (Node a l) ⇔ Data.List.Basic.member y l" (List.hd subterm.equations);
      same_statement "the subterms are well-founded" "Prelude.WellFounded.well_founded rose.subterm" subterm.well_founded;
      check "the subterm documentation names the membership"
        (contains (Subterm.documentation ~datatype:(Ident.of_string "rose") subterm)
           "- `rose.subterm y (Node a l) ⇔ member y l`");
      let definition source = Definition.define environment (Parser.parse_definition (Environment.syntax environment) source) in
      same_statement "a function by pattern matching on a nested datatype"
        "∀x ts. label (Node x ts) = x" (definition "fun label : rose α → α where label (Node x ts) = x");
      let define source = Definition.define_function environment (Parser.parse_definition (Environment.syntax environment) source) in
      let size = define ("fun size : rose α → nat where "
                         ^ "size (Node x ts) = Suc (Data.List.Basic.foldr Prelude.Addition.plus_nat.add Zero (Data.List.Basic.map size ts))") in
      same_statement "structural recursion through the list map"
        "∀x ts. size (Node x ts) = Suc (Data.List.Basic.foldr Prelude.Addition.plus_nat.add Zero (Data.List.Basic.map size ts))"
        size.equations;
      same_statement "an induction hypothesis for each member of the list"
        "∀P. (∀x ts. (∀r'. Data.List.Basic.member r' ts ⇒ P r') ⇒ P (Node x ts)) ⇒ (∀r. P r)" size.induction;
      let mirror = define ("fun mirror : rose α → rose α where "
                           ^ "mirror (Node x ts) = Node x (Data.List.Basic.reverse (Data.List.Basic.map (λt. mirror t) ts))") in
      same_statement "a call under the map's lambda"
        "∀x ts. mirror (Node x ts) = Node x (Data.List.Basic.reverse (Data.List.Basic.map (λt. mirror t) ts))" mirror.equations;
      same_statement "the hypothesis is named after the lambda's binder"
        "∀P. (∀x ts. (∀t. Data.List.Basic.member t ts ⇒ P t) ⇒ P (Node x ts)) ⇒ (∀r. P r)" mirror.induction;
      let heights = define ("fun heights : rose α → Data.List.Basic.list nat where "
                            ^ "heights (Node x ts) = Data.List.Basic.map (λt. Suc (Data.List.Basic.length (heights t))) ts") in
      same_statement "a map of a function of the call, by the composition law"
        "∀x ts. heights (Node x ts) = Data.List.Basic.map (λt. Suc (Data.List.Basic.length (heights t))) ts" heights.equations;
      let graft = define ("fun graft : rose α → rose α → rose α where "
                          ^ "graft (Node x ts) s = Node x (Data.List.Basic.map (λt. graft t s) ts)") in
      same_statement "a hypothesis for each member, with the other arguments of its call"
        ("∀(P : rose α → rose α → prop). (∀(x : α) (ts : Data.List.Basic.list (rose α)) (s : rose α). "
         ^ "(∀(t : rose α). Data.List.Basic.member t ts ⇒ P t s) ⇒ P (Node x ts) s) ⇒ (∀(r : rose α) (s : rose α). P r s)")
        graft.induction;
      check "the theorems are closed and constructive"
        (List.for_all closed_constructive
           (List.concat_map (fun (result : Definition.function_) -> [ result.equations; result.induction; result.cases ])
              [ size; mirror; heights; graft ]));
      (match define ("fun tagged : rose α → Data.List.Basic.list (rose α) where "
                     ^ "tagged (Node x ts) = Data.List.Basic.map (λt. Node x (Data.List.Basic.Cons t (tagged t))) ts") with
       | _ -> check "a member used other than by a call is not structural" false
       | exception Definition.Not_structural { calls; _ } ->
           check "a member used other than by a call is not structural" (List.length calls = 1));
      let analyse source = Well_founded_definition.analyse environment ~tuple:bootstrap.tuple
          (Parser.parse_definition (Environment.syntax environment) source) in
      let tagged = analyse ("fun tagged : rose α → Data.List.Basic.list (rose α) where "
                            ^ "tagged (Node x ts) = Data.List.Basic.map (λt. Node x (Data.List.Basic.Cons t (tagged t))) ts") in
      check "the call matrix finds the guarded member smaller"
        ((Termination_search.matrix environment ~tuple:bootstrap.tuple tagged).entries = [| [| Termination_search.Less |] |]);
      let tagged = Subterm_recursion.define environment ~tuple:bootstrap.tuple ~fact tagged in
      same_statement "a call under the map that is not structural, along the subterms"
        "∀x ts. tagged (Node x ts) = Data.List.Basic.map (λt. Node x (Data.List.Basic.Cons t (tagged t))) ts"
        tagged.equations;
      same_statement "its induction has a hypothesis for each member"
        "∀P. (∀x ts. (∀t. Data.List.Basic.member t ts ⇒ P t) ⇒ P (Node x ts)) ⇒ (∀r. P r)" tagged.induction;
      check "the subterm fallback's theorems are closed and constructive"
        (List.for_all closed_constructive [ tagged.equations; tagged.induction; tagged.cases; tagged.unique ]);
      let before = constants () in
      (match Subterm_recursion.define environment ~tuple:bootstrap.tuple ~fact
               (analyse ("fun stuck : rose α → Data.List.Basic.list nat where "
                         ^ "stuck (Node x ts) = Data.List.Basic.map (λt. Data.List.Basic.length (stuck (Node x ts))) ts")) with
       | _ -> check "a call on the input itself is refused" false
       | exception Subterm_recursion.No_order matrix ->
           check_eq "the refusal sets out the call matrix" ~show:Fun.id
             "          r\n  call 1  =\n  (< smaller, = unchanged, ? unknown)" matrix);
      check "a refused definition declares nothing" (constants () = before));

  run "a nested datatype erases its live fields through its container" (fun () ->
      let bough = List.hd (Package.define_types environment
          (group ~parameters:[ "α" ] "bough" [ constructor "Bough" [ Field alpha; nested (list hole) ] ])) in
      let erasure = Erasure.erase environment ~name:(Ident.of_string "erase_bough") ~parameter:alpha bough in
      check "the erasure is closed and constructive" (closed_constructive erasure.equations);
      same_statement "a nested argument is erased by its container's map"
        "∀x1 u1. erase_bough (Bough x1 u1) = Bough Prelude.Unit.Unit (Data.List.Basic.map erase_bough u1)" erasure.equations;
      let prepared = Erasure.prepare environment ~name:(Ident.of_string "bough_container") ~parameter:alpha bough in
      check "the content and enabling graphs are closed and constructive" (List.for_all closed_constructive prepared.equations);
      (* The list's container is the one cached for its first nesting. *)
      let reads name graph text = check name (contains (statement (List.nth prepared.equations graph)) text) in
      reads "a live field ends a path" 1
        "∀x1 u1. bough_container.internal.contents (Bough x1 u1) = (λposition element. position = bough_container.internal.here bough_container.internal.slot_0_0 ∧ element = x1 ∨ (∃inner rest. position = bough_container.internal.into_0_1 inner rest ∧ (∃graph. ";
      reads "a nested argument's graph is read through its container's positions" 1
        ".internal.contents (Data.List.Basic.map bough_container.internal.contents u1) inner graph ∧ graph rest element)))";
      reads "a nested argument's enabling is read through its container's positions" 2
        ".internal.contents (Data.List.Basic.map bough_container.internal.enabled u1) inner graph ∧ graph rest)))";
      check "every enabled path stores one value, read through the list's positions"
        (closed_constructive (Container_recursive_datatype.admissibility prepared));
      check "equal erasures and contents identify values, through the list's separation"
        (closed_constructive (Container_recursive_datatype.separating prepared));
      (match Container_recursive_datatype.nested_realisations prepared with
       | [ realisation ] ->
           check "a list of shapes is realised from the graphs through its positions" (closed_constructive realisation);
           check "the realised list erases to the shapes"
             (contains (statement realisation) "Data.List.Basic.map bough_container.internal.shape u = s")
       | _ -> check "one realisation for the list of children" false);
      check "a constructor is reassembled from a realised list of children"
        (List.for_all closed_constructive (Erasure.constructor_realisation prepared));
      check "a constructor's graph is realised when its list of children is"
        (List.for_all closed_constructive (Erasure.constructor_existence prepared));
      let steps action = snd (Work_budget.measured (fun () -> ignore (action ()))) in
      let existence = steps (fun () -> Erasure.existence prepared)
      and separating = steps (fun () -> Container_recursive_datatype.separating prepared) in
      check "every admissible graph is realised, by induction over the shapes in the list"
        (closed_constructive (Erasure.existence prepared));
      let certificate, certified = Work_budget.measured (fun () -> Erasure.certify (Environment.signature environment) prepared) in
      check "the nested datatype is a certified container"
        (closed_constructive certificate.admissibility && closed_constructive certificate.representation);
      check "the certificate proves the separation once, and the existence proof shares it"
        (certified - existence < separating / 2);
      let mapping = Container_map.define environment ~name:(Ident.of_string "bough_map") certificate in
      (match Container_recursive_datatype.mapping_equations prepared ~container:certificate ~mapping with
       | [ equation ] ->
           check "the map's constructor equation is closed and constructive" (closed_constructive equation);
           check "the map maps the list of children by the list's map"
             (contains (statement equation) "(Data.List.Basic.map (bough_map f) child1)")
       | _ -> check "one map equation" false);
      let relator = Erasure.relator environment ~name:(Ident.of_string "bough_related") prepared in
      check "the relator relates values the container relates, through the list's relation lift"
        (closed_constructive (Container_recursive_datatype.relation_preserves prepared relator));
      (match relator.equations with
       | [ equation ] ->
           check "the relator's constructor equation is closed and constructive" (closed_constructive equation);
           same_statement "the children are related by the list's public relation lift"
             ("∀R argument0 child1 right. bough_related R (Bough argument0 child1) right ⇔ (∃right_field0 right_child1. "
              ^ "right = Bough right_field0 right_child1 ∧ R argument0 right_field0 ∧ "
              ^ "Data.List.Relation.related (bough_related R) child1 right_child1)") equation
       | _ -> check "one relator equation" false);
      refused_with "a container holding the live parameter is refused"
        "recursive container: a nested argument's container holds the live parameter"
        (fun () ->
          let sheaf = List.hd (Package.define_types environment (group ~parameters:[ "α" ] "sheaf"
              [ constructor "Sheaf" [ nested (list (Syntax.make_function_type (alpha, hole))) ] ])) in
          Erasure.erase environment ~name:(Ident.of_string "erase_sheaf") ~parameter:alpha sheaf));

  run "a nested datatype's container layer is derived structurally" (fun () ->
      let module Tuple = (val bootstrap.tuple) in
      let module Layers = Container_layer.Make (Package) (Unit_representation) (Tuple) in
      let twig = List.hd (Package.define_types environment
          (group ~parameters:[ "α" ] "twig" [ constructor "Twig" [ Field alpha; nested (list hole) ] ])) in
      let layer = Layers.create environment ~name:(Ident.of_string "twig_layer") ~parameter:alpha twig.ty in
      check "its map and relation lift are closed and constructive"
        (List.for_all closed_constructive (layer.preserves :: layer.map_equations));
      (match layer.map_equations with
       | [ equation ] ->
           check "the map maps the list of children by the list's map"
             (contains (statement equation) "(Data.List.Basic.map (twig_layer.internal.map f) child1)")
       | _ -> check "one map equation" false));
  run "composite and product nestings are admissible containers" (fun () ->
      let module Tuple = (val bootstrap.tuple) in
      let prepared name body =
        let datatype = List.hd (Package.define_types environment (group ~parameters:[ "α" ] name
            [ constructor (String.capitalize_ascii name ^ "Leaf") [ Field alpha ];
              constructor (String.capitalize_ascii name) [ Field alpha; nested body ] ])) in
        Erasure.prepare environment ~name:(Ident.of_string (name ^ "_container")) ~parameter:alpha datatype in
      let bush = prepared "bush" (list (list hole)) and pairing = prepared "pairing" (Tuple.product_type hole hole) in
      check "every enabled path of a list of lists stores one value, read through both lists"
        (closed_constructive (Container_recursive_datatype.admissibility bush));
      check "equal erasures and contents identify values, through the separation of both lists"
        (closed_constructive (Container_recursive_datatype.separating bush));
      check "a list of lists of shapes is realised from the graphs through both lists' positions"
        (List.for_all closed_constructive (Container_recursive_datatype.nested_realisations bush));
      let certificate = Erasure.certify (Environment.signature environment) bush in
      check "a datatype nested in a list of lists is a certified container"
        (closed_constructive certificate.admissibility && closed_constructive certificate.representation);
      let mapping = Container_map.define environment ~name:(Ident.of_string "bush_map") certificate in
      check "the map's equations map the list of lists by both lists' maps"
        (List.for_all closed_constructive (Container_recursive_datatype.mapping_equations bush ~container:certificate ~mapping));
      let relator = Erasure.relator environment ~name:(Ident.of_string "bush_related") bush in
      check "the relator relates values the container relates, through both lists' relation lifts"
        (closed_constructive (Container_recursive_datatype.relation_preserves bush relator));
      check "every enabled path of a pair stores one value, read through either component"
        (closed_constructive (Container_recursive_datatype.admissibility pairing));
      check "equal erasures and contents identify values, through the separation of both components"
        (closed_constructive (Container_recursive_datatype.separating pairing));
      check "every admissible graph is realised, by induction over the shapes in the pair"
        (closed_constructive (Erasure.existence pairing));
      let certificate = Erasure.certify (Environment.signature environment) pairing in
      check "a datatype nested in a pair is a certified container"
        (closed_constructive certificate.admissibility && closed_constructive certificate.representation);
      let mapping = Container_map.define environment ~name:(Ident.of_string "pairing_map") certificate in
      check "the map's equations map both components of the pair"
        (List.for_all closed_constructive (Container_recursive_datatype.mapping_equations pairing ~container:certificate ~mapping));
      let relator = Erasure.relator environment ~name:(Ident.of_string "pairing_related") pairing in
      check "the relator relates values the container relates, through both components"
        (closed_constructive (Container_recursive_datatype.relation_preserves pairing relator)));

  run "function nestings are containers" (fun () ->
      let limb = List.hd (Package.define_types environment (group ~parameters:[ "α" ] "limb"
          [ constructor "Leaflet" [ Field alpha ]; constructor "Fan" [ Field alpha; nested (Syntax.make_function_type (Syntax.nat_type, hole)) ] ])) in
      let prepared = Erasure.prepare environment ~name:(Ident.of_string "limb_container") ~parameter:alpha limb in
      check "every enabled path of a function stores one value, read through its arguments"
        (closed_constructive (Container_recursive_datatype.admissibility prepared));
      check "equal erasures and contents identify values, pointwise in the function"
        (closed_constructive (Container_recursive_datatype.separating prepared));
      check "a function of shapes is realised from the graphs through its arguments"
        (List.for_all closed_constructive (Container_recursive_datatype.nested_realisations prepared));
      check "every admissible graph is realised, by induction over the shapes in the function"
        (closed_constructive (Erasure.existence prepared));
      let certificate = Erasure.certify (Environment.signature environment) prepared in
      check "a datatype nested in a function space is a certified container"
        (closed_constructive certificate.admissibility && closed_constructive certificate.representation);
      let mapping = Container_map.define environment ~name:(Ident.of_string "limb_map") certificate in
      (match Container_recursive_datatype.mapping_equations prepared ~container:certificate ~mapping with
       | [ _; equation ] as equations ->
           check "the map's equations are closed and constructive" (List.for_all closed_constructive equations);
           check "the map composes the function of children with the map"
             (contains (statement equation) "(λindex. limb_map f (child1 index))")
       | _ -> check "two map equations" false);
      let relator = Erasure.relator environment ~name:(Ident.of_string "limb_related") prepared in
      check "the relator relates values the container relates, pointwise in the function"
        (closed_constructive (Container_recursive_datatype.relation_preserves prepared relator)));

  run "a datatype nested in a function space" (fun () ->
      let ordinal = List.hd (Package.define_types environment ordinal_spec) in
      same_statement "induction over every value of the function"
        "∀p. p Nought ∧ (∀t1. p t1 ⇒ p (Successor t1)) ∧ (∀u1. (∀index. p (u1 index)) ⇒ p (Limit u1)) ⇒ (∀d. p d)"
        ordinal.induct;
      same_statement "recursion through composition"
        ("∀f1 f2 f3. ∃!fn. fn Nought = f1 ∧ (∀t1. fn (Successor t1) = f2 t1 (fn t1)) ∧ "
         ^ "(∀u1. fn (Limit u1) = f3 u1 (λindex. fn (u1 index)))") ordinal.recursion;
      same_statement "injectivity compares the functions"
        "∀u1 u'1. Limit u1 = Limit u'1 ⇔ u1 = u'1" (List.nth ordinal.injective 1);
      let t = make_variable ("t", ordinal.ty) and n = make_variable ("n", Syntax.nat_type)
      and g = make_variable ("g", Syntax.make_function_type (Syntax.nat_type, ordinal.ty))
      and h = make_variable ("h", Syntax.make_function_type (Syntax.nat_type, Syntax.nat_type)) in
      let subterm, folded = derived "ordinal" ordinal
          ~fold:[ Syntax.zero_term; Syntax.make_abstractions ([ t; n ], Syntax.make_successor n);
                  Syntax.make_abstractions ([ g; h ], make_application (h, Syntax.zero_term)) ] in
      same_statement "a fold receives the folded function"
        ("ordinal.fold Nought = Zero ∧ (∀t1. ordinal.fold (Successor t1) = Suc (ordinal.fold t1)) ∧ "
         ^ "(∀u1. ordinal.fold (Limit u1) = ordinal.fold (u1 Zero))") folded;
      same_statement "every value of the function is a subterm"
        "∀y f. ordinal.subterm y (Limit f) ⇔ (∃index. y = f index)" (List.nth subterm.equations 2);
      check "the subterm documentation says what a limit stores"
        (contains (Subterm.documentation ~datatype:(Ident.of_string "ordinal") subterm)
           "- `ordinal.subterm y (Limit f) ⇔ y stored in f`");
      let definition source = Definition.define environment (Parser.parse_definition (Environment.syntax environment) source) in
      same_statement "structural recursion beside a nested argument"
        "finite Nought = Zero ∧ (∀o. finite (Successor o) = Suc (finite o)) ∧ (∀f. finite (Limit f) = Zero)"
        (definition "fun finite : ordinal → nat where finite Nought = Zero | finite (Successor o) = Suc (finite o) | finite (Limit f) = Zero");
      let define source = Definition.define_function environment (Parser.parse_definition (Environment.syntax environment) source) in
      let double = define ("fun double : ordinal → ordinal where double Nought = Nought | "
                           ^ "double (Successor o) = Successor (Successor (double o)) | double (Limit f) = Limit (λn. double (f n))") in
      same_statement "structural recursion through every value of the function"
        ("double Nought = Nought ∧ (∀o. double (Successor o) = Successor (Successor (double o))) ∧ "
         ^ "(∀f. double (Limit f) = Limit (λn. double (f n)))") double.equations;
      same_statement "an induction hypothesis for every value"
        "∀P. P Nought ∧ (∀o. P o ⇒ P (Successor o)) ∧ (∀f. (∀n. P (f n)) ⇒ P (Limit f)) ⇒ (∀o. P o)" double.induction;
      let first = define ("fun first : ordinal → nat where first Nought = Zero | "
                          ^ "first (Successor o) = Suc (first o) | first (Limit f) = first (f Zero)") in
      same_statement "a call on one value of the function"
        "∀P. P Nought ∧ (∀o. P o ⇒ P (Successor o)) ∧ (∀f. P (f Zero) ⇒ P (Limit f)) ⇒ (∀o. P o)" first.induction;
      check "the theorems are closed and constructive"
        (List.for_all closed_constructive
           (List.concat_map (fun (result : Definition.function_) -> [ result.equations; result.induction; result.cases ])
              [ double; first ])));

  run "an inductive relation through a container's operations" (fun () ->
      let syntax () = Environment.syntax environment in
      ignore (Package.define_types environment
                (Parser.parse_datatype (syntax ()) "data branching α = Bud | Shoot α (Data.List.Basic.list (branching α))"));
      let relation text = List.hd (Inductive.define environment (Parser.parse_relation (syntax ()) text)).relations in
      let grown = relation
          "inductive grown : branching α → prop where grown Bud | Data.List.Basic.all grown ts ⇒ grown (Shoot x ts)" in
      same_statement "a rule applying the universal predicate to the relation is stated as written"
        "∀ts x. Data.List.Basic.all grown ts ⇒ grown (Shoot x ts)" (List.nth grown.rules 1);
      same_statement "its induction assumes the property of every member"
        "∀r. r Bud ∧ (∀ts x. Data.List.Basic.all r ts ⇒ r (Shoot x ts)) ⇒ (∀a0. grown a0 ⇒ r a0)" grown.induct;
      let pruned = relation
          "inductive pruned : branching α → prop where pruned Bud | Data.List.Basic.all (λt. pruned t ∧ t ≠ Bud) ts ⇒ pruned (Shoot x ts)" in
      same_statement "a universal predicate over a formula of the relation"
        "∀ts x. Data.List.Basic.all (λt. pruned t ∧ t ≠ Bud) ts ⇒ pruned (Shoot x ts)" (List.nth pruned.rules 1);
      let alike = relation
          ("inductive alike : branching α → branching α → prop where alike Bud Bud | "
           ^ "Data.List.Relation.related alike ss ts ⇒ alike (Shoot x ss) (Shoot x ts)") in
      same_statement "a rule relating lists pointwise by the relation"
        "∀ss ts x. Data.List.Relation.related alike ss ts ⇒ alike (Shoot x ss) (Shoot x ts)" (List.nth alike.rules 1);
      check "the relations' theorems are closed and constructive"
        (List.for_all closed_constructive
           (List.concat_map (fun (relation : Inductive.t) -> relation.induct :: relation.cases :: relation.rules)
              [ grown; pruned; alike ]));
      refused_reporting "the relation negated inside the universal predicate"
        "is not monotone in withered: ¬withered t uses it other than under conjunction, disjunction, a quantifier, an implication whose antecedent does not mention it or a registered monotone operator"
        (fun () -> relation
            "inductive withered : branching α → prop where Data.List.Basic.all (λt. ¬ withered t) ts ⇒ withered (Shoot x ts)"));

  run "structural recursion through composite and product nestings" (fun () ->
      let syntax () = Environment.syntax environment in
      let define source = Definition.define_function environment (Parser.parse_definition (syntax ()) source) in
      ignore (Package.define_types environment (Parser.parse_datatype (syntax ())
                "data thicket α = Brush α (Data.List.Basic.list (Data.Maybe.Basic.maybe (thicket α)))"));
      let prune = define "fun prune : thicket α → thicket α where prune (Brush x ts) = Brush x (Data.List.Basic.map (Data.Maybe.Basic.map prune) ts)" in
      same_statement "a composite map of the function"
        "∀x ts. prune (Brush x ts) = Brush x (Data.List.Basic.map (Data.Maybe.Basic.map prune) ts)" prune.equations;
      same_statement "an induction hypothesis under both memberships"
        ("∀P. (∀x ts. (∀m t'. Data.List.Basic.member m ts ⇒ Data.Maybe.Basic.maybe.member t' m ⇒ P t') ⇒ P (Brush x ts)) "
         ^ "⇒ (∀t. P t)") prune.induction;
      let count = define ("fun count : thicket α → Data.List.Basic.list (Data.Maybe.Basic.maybe nat) where "
                          ^ "count (Brush x ts) = Data.List.Basic.map (Data.Maybe.Basic.map (λt. Suc (Data.List.Basic.length (count t)))) ts") in
      same_statement "a composite map of a function of the call, by the composition law"
        ("∀x ts. count (Brush x ts) = Data.List.Basic.map (Data.Maybe.Basic.map (λt. Suc (Data.List.Basic.length (count t)))) ts")
        count.equations;
      let module Tuple = (val bootstrap.tuple) in
      ignore (Package.define_types environment
                (group "halves" [ constructor "Whole" []; constructor "Halves" [ nested (Tuple.product_type hole hole) ] ]));
      let swap = define ("fun swap : halves → halves where swap Whole = Whole | swap (Halves p) = "
                         ^ "Halves (Prelude.Product.pair (swap (Prelude.Product.snd p)) (swap (Prelude.Product.fst p)))") in
      same_statement "calls on the projections of a product"
        ("swap Whole = Whole ∧ (∀p. swap (Halves p) = Halves (Prelude.Product.pair (swap (Prelude.Product.snd p)) "
         ^ "(swap (Prelude.Product.fst p))))") swap.equations;
      same_statement "an induction hypothesis for each projection"
        "∀P. P Whole ∧ (∀p. P (Prelude.Product.snd p) ⇒ P (Prelude.Product.fst p) ⇒ P (Halves p)) ⇒ (∀h. P h)"
        swap.induction;
      check "the theorems are closed and constructive"
        (List.for_all closed_constructive
           (List.concat_map (fun (result : Definition.function_) -> [ result.equations; result.induction; result.cases ])
              [ prune; count; swap ])));

  run "nesting through a container without public operations is refused" (fun () ->
      ignore (Package.define_types environment
                (Parser.parse_datatype (Environment.syntax environment) "data bag α = Empty | Put α (bag α)"));
      let before = constants () in
      refused_reporting "an unregistered recursive container" "is not public"
        (fun () -> Package.define_types environment
            (group ~parameters:[ "α" ] "heap" [ constructor "Heap" [ Field alpha; nested (type_ "bag" [ hole ]) ] ]));
      check "a refused container leaves no declarations" (constants () = before));

  run "a nested argument that cannot be empty needs another constructor" (fun () ->
      let before = constants () in
      refused_reporting "no finite value, the nested argument named" "stream_like has no finite constructor-generated value: no constructor builds one without a value of stream_like, counting nested arguments, as of Grow"
        (fun () -> Package.define_types environment
            (group "stream_like" [ constructor "Grow" [ nested (Syntax.make_function_type (Syntax.nat_type, hole)) ] ]));
      check "a refused uninhabited type leaves no declarations" (constants () = before));

  run "a nested argument beside a constructor of empty fields" (fun () ->
      let empty = (Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name = Ident.of_string "nested_empty"; representation = Ident.of_string "nested_empty_rep";
            parameters = []; predicate = make_abstraction (make_variable ("n", Syntax.nat_type), Syntax.falsity_term) })).ty in
      let group = Package.define_group environment
          (group "grow_or_stop" [ constructor "Grow_on" [ nested (Syntax.make_function_type (Syntax.nat_type, hole)) ];
                                  constructor "Stop_empty" [ Field empty ] ]) in
      check "the constructor holding no value of the type is chosen, and its empty field is a premise"
        (match Syntax.strip_implications (conclusion (List.hd group.inhabited)) with
         | [ premise ], _ -> type_equal (type_of (fst (Syntax.destruct_exists premise))) empty
         | _ -> false));

  run "a nested argument an empty container fills is no blocker" (fun () ->
      let empty = (Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name = Ident.of_string "rooted_empty"; representation = Ident.of_string "rooted_empty_rep";
            parameters = []; predicate = make_abstraction (make_variable ("n", Syntax.nat_type), Syntax.falsity_term) })).ty in
      let group = Package.define_group environment (group "rooted" [ constructor "Rooted" [ Field empty; nested (list hole) ] ]) in
      check "the type is inhabited on condition of its empty field alone, its list being empty"
        (match Syntax.strip_implications (conclusion (List.hd group.inhabited)) with
         | [ premise ], _ -> type_equal (type_of (fst (Syntax.destruct_exists premise))) empty
         | _ -> false);
      check "the theorem is closed and constructive" (closed_constructive (List.hd group.inhabited)));

  run "products and composites of containers" (fun () ->
      let module Tuple = (val bootstrap.tuple) in
      let declared spec = List.hd (Package.define_types environment spec) in
      let bin = declared (group "bin" [ constructor "Tip" []; constructor "Fork" [ nested (Tuple.product_type hole hole) ] ]) in
      check "a product, which has no registered interface, records no membership at constructors"
        (match (List.nth bin.constructors 1).arguments with
         | [ Datatype.Nested nesting ] -> nesting.member_equations = []
         | _ -> false);
      same_statement "a product is mapped componentwise"
        ("∀f1 f2. ∃!fn. fn Tip = f1 ∧ (∀u1. fn (Fork u1) = f2 u1 (Prelude.Product.pair (fn (Prelude.Product.fst u1)) "
         ^ "(fn (Prelude.Product.snd u1))))") bin.recursion;
      let deep = declared (group ~parameters:[ "α" ] "deep"
                             [ constructor "Deep" [ Field alpha; nested (list (type_ "Data.Maybe.Basic.maybe" [ hole ])) ] ]) in
      same_statement "a composite is mapped by composing the public maps"
        "∀p. (∀x1 u1. Data.List.Basic.all (Data.Maybe.Basic.all p) u1 ⇒ p (Deep x1 u1)) ⇒ (∀d. p d)" deep.induct;
      let pairs = declared (group "pairs" [ constructor "Leaves" [];
                                            constructor "Pairs" [ nested (list (Tuple.product_type Syntax.nat_type hole)) ] ]) in
      same_statement "a fixed field contributes nothing to the hypothesis"
        "∀p. p Leaves ∧ (∀u1. Data.List.Basic.all (λvalue. p (Prelude.Product.snd value)) u1 ⇒ p (Pairs u1)) ⇒ (∀d. p d)"
        pairs.induct;
      same_statement "an inner map passed unapplied is unfolded"
        ("∀f1 f2. ∃!fn. fn Leaves = f1 ∧ (∀u1. fn (Pairs u1) = f2 u1 (Data.List.Basic.map (λvalue. Prelude.Product.pair "
         ^ "(Prelude.Product.fst value) (fn (Prelude.Product.snd value))) u1))") pairs.recursion);

  run "a recursive occurrence away from the declared parameters inside a field is refused as non-regular" (fun () ->
      let scope = Namespace.open_namespace (Ident.of_string "Prelude.Product") Namespace.empty in
      let datatype text () = Parser.parse_datatype (Environment.syntax environment) ~scope text in
      refused_at "an occurrence nested in a certified container" ~at:"1:42"
        "constructor Bush: the recursive occurrence bush (α × α) must use the declared parameters, as bush α: \
         a nonuniform occurrence is supported only as a field of its own, not inside another type [datatype.non_regular]"
        (datatype "data bush α = Bush (Data.List.Basic.list (bush (α × α)))");
      refused_at "an observation of codata" ~at:"1:39"
        "observation tail: the recursive occurrence pairs (α × α) must use the declared parameters, as pairs α: \
         a non-regular type, which needs polymorphic recursion, is supported only as a datatype [datatype.non_regular]"
        (fun () -> Parser.parse_codata (Environment.syntax environment) ~scope
            "codata pairs α where head : α, tail : pairs (α × α)"));

  run "a nested data declaration is read and published" (fun () ->
      let spec = Parser.parse_datatype (Environment.syntax environment)
          "data forest α = Grove α (Data.List.Basic.list (forest α)) (Data.Maybe.Basic.maybe (forest α))" in
      (match (List.hd spec.sorts).constructors with
       | [ { arguments = [ Field _; Nested first; Nested second ]; _ } ] ->
           check "each nested occurrence becomes the hole of its body"
             (type_equal first.body (list first.hole) && type_equal second.body (type_ "Data.Maybe.Basic.maybe" [ second.hole ]))
       | _ -> check "a field, then two nested arguments" false);
      let initial = Theory.import ~name:(Theory_name.of_string "Nested") Fixture.theory [] in
      check_ok "a theory declaring a rose tree"
        (check_theory initial "Nested" {|open Data.List.Basic

/// Finitely branching trees labelled by α.
data tree α = Branch α (list (tree α))

/// The members of a branch's list are its immediate subterms.
lemma branch_subterm:
  shows tree.subterm t (Branch x ts) ⇔ member t ts
by simp

/// Each branch paired with the trees below it, defined along the
/// subterms, since a branch is used other than as a call's argument.
fun below : tree α → list (list (tree α)) where
  below (Branch x ts) = map (λt. Cons t (concat (below t))) ts

/// Its equation joins the simplifier.
lemma below_branch:
  shows below (Branch x ts) = map (λt. Cons t (concat (below t))) ts
by simp

/// Trees whose labels all satisfy p.
inductive labelled (p : α → prop) : tree α → prop where
  p x ∧ all (λt. labelled t) ts ⇒ labelled (Branch x ts)

/// A tree labelled by p has a label satisfying p.
lemma labelled_root:
  assumes labelled p (Branch x ts)
  shows p x
using assms labelled.cases by auto
|}));

  run "a map written through more definitions than are unfolded is refused saying so" (fun () ->
      (* The map of the children is written through 66 definitions, each
         unfolding to the one before it: only the nearest 64 are unfolded,
         so the map is not read as the public map, and the refusal says why. *)
      let link k =
        let body = if k = 1 then "map (Product.map f Function.Basic.identity) children"
          else Printf.sprintf "link%d f children" (k - 1) in
        Printf.sprintf "/// The map of the children, by link %d.\ndef link%d : (tree → tree) → list (tree × ℕ) → list (tree × ℕ) where\n  link%d f children = %s\n" k k k body in
      let text = {|theory Far where
open import Arithmetic.Natural.Addition
open import Data.List.Basic
open import Data.List.Container
import Data.Product.Basic as Product
open import Function.Basic
open import Relation.Basic

/// Trees whose children carry labels.
data tree = Node (list (tree × ℕ))

|} ^ String.concat "\n" (List.init 66 (fun index -> link (index + 1))) ^ {|
/// Mirrors the children through the farthest link.
fun mirror_far : tree → tree where
  mirror_far (Node children) = Node (link66 mirror_far children)
|} in
      fails_reporting "the refusal names the limit"
        "define: the recursive call mirror_far t' in equation 1 is not on an immediate subterm of a pattern, and no lexicographic order of the arguments decreases along their subterms in every call:\n          t\n  call 1  ?\n  (< smaller, = unchanged, ? unknown)\n  call 1 is mirror_far t\nFor well-founded recursion along another order, give a `termination` clause\nOnly the first 64 definitions a map over a nested argument is written through were unfolded to read it as that argument's map [declaration.failed]"
        (fun () -> Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Far" text));
  run "recursive calls under tuple patterns and inner maps of a nested datatype" (fun () ->
      (* A tuple pattern under the map reads by projections, and a map
         written through definitions by their unfoldings, so that the map is
         the public map of [list (tree × ℕ)]; a call under any other
         function a map applies is guarded by its elements' memberships,
         which together store its argument in the nested field. *)
      let header = {|open import Arithmetic.Natural.Addition
open import Data.List.Basic
open import Data.List.Container
import Data.Product.Basic as Product
open import Function.Basic
open import Relation.Basic
|} in
      let text = "theory Inner where\n" ^ header ^ {|
/// Trees whose children carry labels.
data tree = Node (list (tree × ℕ))

/// Mirrors the children, the tuple pattern read by projections.
fun mirror : tree → tree where
  mirror (Node children) = Node (map (λ(t, n). (mirror t, n)) children)

/// Its equation computes.
lemma mirror_leaf:
  shows mirror (Node [(Node [], 0)]) = Node [(Node [], 0)]
by simp

/// Mirrors the children through the product's map, a definition that
/// unfolds to the public map.
fun mirror_map : tree → tree where
  mirror_map (Node children) = Node (map (Product.map mirror_map Function.Basic.identity) children)

/// The map of the children's trees, as a definition.
def map_children : (tree → tree) → list (tree × ℕ) → list (tree × ℕ) where
  map_children f children = map (Product.map f Function.Basic.identity) children

/// Mirrors the children through that definition.
fun mirror_children : tree → tree where
  mirror_children (Node children) = Node (map_children mirror_children children)

/// Its equation is stated through the definition.
lemma mirror_children_node:
  shows mirror_children (Node children) = Node (map_children mirror_children children)
by simp

/// Trees whose children carry a label and a weight.
data rose = Rose (list (ℕ × (rose × ℕ)))

/// Renumbers the weights through a nested tuple pattern.
fun renumber : rose → rose where
  renumber (Rose children) = Rose (map (λ(n, (r, k)). (n, (renumber r, Suc k))) children)

/// Each child's size with its weight, which is no public map: defined
/// along the subterms, the call on r guarded by its pair's membership.
fun sizes : rose → list (ℕ × ℕ) where
  sizes (Rose children) = map (λ(n, (r, k)). (length (sizes r), k)) children

/// Its equation computes.
lemma sizes_leaf:
  shows sizes (Rose [(1, (Rose [], 2))]) = [(0, 2)]
by simp

/// Containers of one optional value.
data ex σ = Leaf | Sub σ
  deriving (map, member, every, related)

/// Join conditions.
data jn ε = Plain | On ε
  deriving (map, member, every, related)

/// Named or derived sources.
data src σ = Named ℕ | Derived σ
  deriving (map, member, every, related)

/// Queries whose items nest in three containers.
data item = Item (list (src item × jn (ex item)))

/// Calls under an inner map's lambda and through a map passed the
/// function itself: each argument is stored in the item.
fun count : item → ℕ where
  count (Item xs) = length (map (λp. (src.map (λq. Suc (count q)) (fst p), jn.map (ex.map count) (snd p))) xs)

/// Its equation computes.
lemma count_item:
  shows count (Item xs) = length xs
by simp

/// Its induction rule reaches every stored item.
lemma count_count:
  shows count i = count i
by (induct i rule: count.induct; simp)
|} in
      (match Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Inner" text with
       | _ -> ()
       | exception Failure message -> check ("calls under tuple patterns and inner maps: " ^ message) false);
      let unstored = "theory Unstored where\n" ^ header ^ {|
/// Trees of pairs.
data tree = Node (list (tree × ℕ))

/// Calls itself on its own argument under the map.
fun loop : tree → ℕ where
  loop (Node children) = length (map (λ(t, n). loop (Node children)) children)
|} in
      match Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Unstored" unstored with
      | _ -> check "a call on a value that is not stored is refused" false
      | exception Failure message ->
          check ("a call on a value that is not stored is refused, naming it: " ^ message)
            (contains message "the recursive call loop (Unstored.Node children)"));

  run "a recursive call on an unstored argument is refused under a map" (fun () ->
      let header = {|open import Arithmetic.Natural.Addition
open import Data.List.Basic
open import Data.List.Container
open import Data.Maybe.Basic
open import Data.Maybe.Container

/// Trees whose children carry an optional child beside them.
data tangle = Leaf | Knot (list (maybe tangle × tangle))
|} in
      let unordered = "theory Unordered where\n" ^ header ^ {|
/// A call on an argument that no guard stores.
fun stuck : tangle → ℕ where
  stuck Leaf = 0 |
  stuck (Knot children) = length (Data.List.Basic.map (λ(extra, child). stuck child + stuck (Knot [])) children)
|} in
      fails_reporting "the refusal names the call no argument orders" "\n  call 2 is stuck (Unordered.Knot Data.List.Basic.Nil)\n"
        (fun () -> success (document unordered)));

  run "recursion through operations whose results' members are their arguments' members" (fun () ->
      let header = {|open import Data.List.Basic
open import Data.List.Container

/// Trees with two lists of children.
data bramble α = Bramble α (list (bramble α)) (list (bramble α))
|} in
      (* The library registers the laws of reversal and concatenation, but
         none for a reversal onto an accumulator. *)
      let laws = {|
/// A member of a list reversed onto another is a member of one of them.
lemma member_reversed_onto [recursion]:
  assumes x ∈ reverse_onto xs ys
    shows x ∈ xs ∨ x ∈ ys
using assms
by (simp add: reverse_onto_reverse member_reverse)
|} in
      let reversed = {|
/// The labels: a node's own, then its children's, the first list of
/// children read from its end.
fun labels : bramble α → list α where
  labels (Bramble x l r) = x # concat (map labels (reverse_onto l r))
|} in
      fails_reporting "without the law, the call through a reversal has no order" "the recursive call labels"
        (fun () -> success (document ("theory Unreversed where\n" ^ header ^ reversed)));
      let theory = (success (document ("theory Reversed where\n" ^ header ^ laws ^ reversed))).theory in
      check "the definition is published with its equations"
        (Option.is_some (Theory.find_fact theory (Ident.of_string "Reversed.labels.simps"))));

  run "deriving operations through a map of a component is refused" (fun () ->
      let header = {|open import Arithmetic.Natural.Addition
open import Data.List.Basic
open import Data.List.Container
open import Function.Basic
open import Relation.Basic

/// Trees whose children carry labels.
data tree = Leaf ℕ | Node (list (tree × ℕ))
|} in
      (* The laws of a derived operation cannot be proved through such a
         map, which is said before any of them is attempted. *)
      List.iter (fun operation ->
          let derived = "theory Parts where\n" ^ header
                        ^ "\n/// Trees of labelled children.\ndata labelled α = Tip α | Fork (list (ℕ × labelled α))\n  deriving ("
                        ^ operation ^ ")\n" in
          fails_reporting ("deriving " ^ operation ^ " through a map applying its function to a component")
            ("deriving " ^ operation ^ " for labelled α: the datatype is stored in list (ℕ × labelled α), whose map applies its function to a part")
            (fun () -> success (document derived)))
        [ "map"; "related" ]);

  run "a nested argument whose container another theory registers names that theory" (fun () ->
      let prefix = "\n/// Tries keyed by κ.\ndata prefix_tree κ β = PrefixNode (maybe β) (list (κ × prefix_tree κ β))\n" in
      let header = "theory Prefix where\nopen import Data.List.Basic\nopen import Data.Maybe.Basic\n" in
      let basic, maybe, syntax, prelude = match snd (Lazy.force hiding) with
        | [ basic; maybe; syntax; prelude ] -> basic, maybe, syntax, prelude
        | _ -> failwith "three theories and the prelude" in
      let named = "; no certified container for Data.List.Basic.list is in scope: Data.List.Container registers one, \
                   which is not imported here: import it" in
      let advice = "; derive or register its container with deriving (map, member, every, related)" in
      let names message = Text.contains message named && not (Text.contains message advice) in
      (* [Logic.SMT.SMTLIB.Syntax] loads the container but does not export it. *)
      let hidden = refusal ~imports:[ basic; maybe; syntax; prelude ]
          (header ^ "import Logic.SMT.SMTLIB.Syntax\n" ^ prefix) in
      check ("a theory of the ancestry that registers it is named: " ^ hidden)
        (Text.contains hidden "is not public" && names hidden);
      let workspace = {Theory.no_workspace with containers = (fun _ name ->
          if name = "Data.List.Basic.list" then [ Theory_name.of_string "Data.List.Container" ] else [])} in
      let elsewhere = refusal ~workspace ~imports:[ basic; maybe; prelude ] (header ^ prefix) in
      check ("a theory of the workspace that registers it is named: " ^ elsewhere) (names elsewhere);
      let alone = refusal ~imports:[ basic; maybe; prelude ] (header ^ prefix) in
      check ("without one, deriving the container is advised: " ^ alone)
        (Text.contains alone advice && not (Text.contains alone "Data.List.Container"));
      check_ok "the import it names is all the declaration needs"
        (document ("theory Prefixes where\nopen import Data.List.Basic\nopen import Data.List.Container\n\
                    open import Data.Maybe.Basic\n" ^ prefix)));

  finish ()
