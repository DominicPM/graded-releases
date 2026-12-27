(* Existing heterogeneous library interfaces remain the public operations. *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.List.Basic";"Data.List.Relation"] end)
open Fixture
module Recursive = Container_recursive_datatype.Make (Package) (Unit_representation)
module Tuple = (val bootstrap.tuple)
module Observations = Container_layer.Make (Package) (Unit_representation) (Tuple)
module Codata_package = Codata.Make (Package) (Unit_representation) (Tuple)

let equations name = (Theory.fact theory (Ident.of_string name)).theorems

let () =
  run "existing library list operations certify without public replacements" (fun () ->
      let signature = Environment.signature environment in
      let declaration = { Container_interface_spec.datatype = Ident.of_string "Data.List.Basic.list";
                          mapping = make_constant signature ("Data.List.Basic.map", []);
                          lifting = make_constant signature ("Data.List.Relation.related", []);
                          member = make_constant signature ("Data.List.Basic.member", []);
                          every = make_constant signature ("Data.List.Basic.all", []); invariance = None;
                          equal_by = None; compare_by = None; total = None } in
      let source = Datatype.datatype environment (Ident.of_string "Data.List.Basic.list") in
      let parameter = List.hd (type_variables source.ty) in
      let support = Ident.of_string "library_list_interface" in
      let prepared = Recursive.prepare environment ~name:(Generated_name.internal "container" support) ~parameter source in
      let container = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Recursive.certify (Environment.signature environment) prepared) in
      let mapping = Container_map.define environment ~name:(Generated_name.internal "map" support) container in
      let constant = Kernel.make_constant_at_type (Environment.signature environment) ("Data.List.Basic.map",type_of mapping.constant) in
      let compatibility = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_compatibility.mapping source ~derived:mapping
          ~rules:(Container_recursive_datatype.mapping_equations prepared ~container ~mapping) ~constant
          ~equations:(equations "Data.List.Basic.map.simps")) in
      let computation = Rewrite.pure_rewrite_rule [compatibility] mapping.computation in
      let mapping = Container_map.certify (Environment.signature environment) container
          ~target_parameter:mapping.target_parameter ~constant ~computation in
      let relator = Recursive.relator environment ~name:(Generated_name.internal "related" support) prepared in
      let related = Kernel.make_constant_at_type (Environment.signature environment)
          ("Data.List.Relation.related",type_of relator.constant) in
      let related_equations = equations "Data.List.Relation.related.simps" @ equations "Data.List.Basic.list.case.simps" in
      let compatibility = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_compatibility.relator source ~derived:relator.constant ~rules:relator.equations ~constant:related
          ~equations:related_equations) in
      (* The proof does some tens of thousands of units of work, none of
         them charged to the budget of the proof that wants it. *)
      check "a compatibility proof works on a count of its own, not the budget of the proof that wants it"
        (match Work_budget.with_limit ~steps:5000 ~poll:(fun () -> ()) (fun () ->
             Container_compatibility.relator source ~derived:relator.constant ~rules:relator.equations ~constant:related
               ~equations:related_equations) with
         | _ -> true
         | exception Work_budget.Exhausted -> false);
      (* Uncharged work still runs the observations of the scopes around
         it, so a request that is cancelled stops the proof. All the work
         charged outside the proof is less than 5,000 units, under 80 polls
         at one in 64, and the proof makes some 340: the 151st poll falls
         within it. *)
      let polls = ref 0 in
      let control = Search_control.start { Search_control.default with cancelled = (fun () -> incr polls; !polls > 150) } in
      check "a compatibility proof stops when the request that wants it is cancelled"
        (match Search_control.observe control (fun () ->
             Container_compatibility.relator source ~derived:relator.constant ~rules:relator.equations ~constant:related
               ~equations:related_equations) with
         | _ -> false
         | exception Search_control.Cancelled -> true);
      let preserves = Container_recursive_datatype.relation_preserves prepared relator in
      let preserves = Rewrite.pure_rewrite_rule [compatibility] preserves in
      let related_monotone = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_compatibility.relator_monotone source ~derived:relator.constant ~rules:relator.equations ~constant:related
          ~compatible:compatibility) in
      let shown law =
        Printer.string_of_term (Printer.options (Environment.syntax environment)) (conclusion law)
        |> String.split_on_char '\n' |> List.map String.trim |> String.concat " " in
      check "the monotonicity of the existing library relation is closed and constructive" (closed_constructive related_monotone);
      check_eq "the existing library relation is monotone in its element relation" ~show:Fun.id
        "∀(R : α → α → prop) (S : α → α → prop) (left : Data.List.Basic.list α) (right : Data.List.Basic.list α). (∀(x : α) (y : α). R x y ⇒ S x y) ⇒ Data.List.Relation.related R left right ⇒ Data.List.Relation.related S left right"
        (shown related_monotone);
      let element_type = container.presentation.parameter in
      let member = Kernel.make_constant_at_type (Environment.signature environment)
          ("Data.List.Basic.member",Syntax.make_function_type (element_type,Syntax.make_function_type (source.ty,prop_type)))
      and every = Kernel.make_constant_at_type (Environment.signature environment)
          ("Data.List.Basic.all",Syntax.make_function_type (Syntax.make_function_type (element_type,prop_type),Syntax.make_function_type (source.ty,prop_type))) in
      let member_equations = equations "Data.List.Basic.member_nil" @ equations "Data.List.Basic.member_cons"
      and every_equations = equations "Data.List.Basic.all.simps" in
      let member_law = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_compatibility.member source prepared.presentation ~rules:prepared.equations ~fields:[]
          ~constant:member ~equations:member_equations) in
      let every_member = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Container_compatibility.every source prepared.presentation ~every ~member ~every_equations ~member_equations) in
      let layer = Container_layer.from_interface (Environment.signature environment) ~datatype:source ~container ~mapping
          ~lifting:related ~preserves ~map_equations:(equations "Data.List.Basic.map.simps") ~related_equations
          ~public_membership:(member,member_law,every,every_member) in
      check "the stored values are the existing library membership and universal predicate"
        (term_equal layer.member member && term_equal layer.every every
         && closed_constructive layer.member_law && closed_constructive layer.every_law);
      check "the certified map is the existing heterogeneous library map"
        (fst (Syntax.destruct_constant layer.mapping.constant) = "Data.List.Basic.map"
         && not (type_equal parameter layer.mapping.target_parameter));
      check "the certified relation specialises the existing heterogeneous library relation"
        (fst (Syntax.destruct_constant layer.lifting) = "Data.List.Relation.related");
      check "existing library operations have closed constructive map and lifting certificates"
        (closed_constructive layer.mapping.computation && closed_constructive layer.preserves);
      let entry = Container_interface_registry.make (Environment.signature environment) ~value_type:source.ty ~parameter
          ~target_parameter:mapping.target_parameter ~mapping:mapping.constant
          ~map_equations:layer.map_equations ~lifting:layer.lifting ~related_equations
          ~member ~member_equations ~every ~every_equations ~monotone:[] in
      let initial = Container_interface_registry.empty in
      let registered = Container_interface_registry.register initial entry in
      check "public interface registration is persistent and does not mutate earlier states"
        (Container_interface_registry.entries initial = [] && List.length (Container_interface_registry.entries registered) = 1);
      let live = make_type_variable "live" in
      let instance = substitute_types [live,to_type_variable parameter] source.ty in
      check "registered interfaces match the actual datatype and live parameter at fresh instances"
        (Option.is_some (Container_interface_registry.find registered ~value_type:instance ~parameter:live));
      let merged = Container_interface_registry.merge [registered;registered] in
      check "shared imports coalesce one public interface registration"
        (List.length (Container_interface_registry.entries merged) = 1);
      let alternative = Container_interface_registry.make (Environment.signature environment) ~value_type:source.ty ~parameter
          ~target_parameter:mapping.target_parameter ~mapping:mapping.constant ~map_equations:layer.map_equations
          ~lifting:relator.constant ~related_equations:relator.equations ~member ~member_equations ~every ~every_equations ~monotone:[] in
      conflicts_with "different public interfaces for one datatype and live parameter cannot silently shadow"
        "conflicting imported container interface Data.List.Basic.list/0"
        (fun () -> Container_interface_registry.merge [registered;Container_interface_registry.register initial alternative]);
      invalid_with "public interface hints retain nominal signature provenance"
        "container interface: an operation has a foreign signature or the wrong datatype instance"
        (fun () -> Container_interface_registry.make Signature.initial ~value_type:source.ty ~parameter
          ~target_parameter:mapping.target_parameter ~mapping:mapping.constant ~map_equations:layer.map_equations
          ~lifting:layer.lifting ~related_equations ~member ~member_equations ~every ~every_equations ~monotone:[]);
      let foreign = Environment.create Environment.initial in
      let unchanged = Environment.snapshot foreign in
      invalid_with "a foreign interface cannot be published and leaves the receiving snapshot unchanged"
        "container interface: an operation has a foreign signature or the wrong datatype instance"
        (fun () -> Environment.register_container_interface foreign entry);
      check "a foreign interface cannot be published and leaves the receiving snapshot unchanged"
        (Environment.snapshot foreign == unchanged
         && Container_interface_registry.entries (Environment.container_interfaces foreign) = []);
      let foreign_snapshot = Environment.with_registries ~container_interfaces:registered Environment.initial in
      invalid_with "snapshot reconstruction rejects foreign interface provenance"
        "container interface: an operation has a foreign signature or the wrong datatype instance"
        (fun () -> Environment.validated foreign_snapshot);
      check "interface differences preserve import-local registration boundaries"
        (Container_interface_registry.entries (Container_interface_registry.difference registered merged) = []
         && List.length (Container_interface_registry.entries (Container_interface_registry.difference registered initial)) = 1);
      let original = Environment.snapshot environment in
      (try Environment.transaction environment (fun () ->
        Container_layer.register_interface environment ~datatype:source ~parameter layer ~related_equations
          ~member_equations ~every_equations ~related_monotone;
        raise Exit) with Exit -> ());
      check "failed declarations roll public interface registration back atomically"
        (Container_interface_registry.entries (Environment.container_interfaces environment) = []);
      Container_layer.register_interface environment ~datatype:source ~parameter layer ~related_equations
        ~member_equations ~every_equations ~related_monotone;
      let published = Environment.snapshot environment in
      check "checked interface publication preserves earlier immutable snapshots"
        (Container_interface_registry.entries original.container_interfaces = []
         && List.length (Container_interface_registry.entries published.container_interfaces) = 1);
      (match Container_interface_registry.entries published.container_interfaces with
       | [ entry ] ->
           check "a published interface's monotonicity laws are closed and constructive"
             (List.for_all closed_constructive entry.monotone);
           check_eq "a published interface records the monotonicity of its universal predicate and relation lift"
             ~show:(String.concat "\n")
             [ "∀P Q value. (∀x. P x ⇒ Q x) ⇒ Data.List.Basic.all P value ⇒ Data.List.Basic.all Q value";
               "∀(R : α → α → prop) (S : α → α → prop) (left : Data.List.Basic.list α) (right : Data.List.Basic.list α). (∀(x : α) (y : α). R x y ⇒ S x y) ⇒ Data.List.Relation.related R left right ⇒ Data.List.Relation.related S left right" ]
             (List.map shown entry.monotone)
       | _ -> check "one interface is published" false);
      let imported = Environment.merge [published;published] in
      check "environment import joins preserve exactly one shared interface"
        (List.length (Container_interface_registry.entries imported.container_interfaces) = 1);
      let local = Environment.difference published original in
      let absent = Environment.difference published imported in
      check "environment differences publish only locally registered interfaces"
        (List.length (Container_interface_registry.entries local.container_interfaces) = 1
         && Container_interface_registry.entries absent.container_interfaces = []);
      let absent = Environment.create original in
      let untouched = Environment.snapshot absent in
      check "missing registered interfaces leave the receiving environment untouched"
        (Option.is_none (Observations.registered absent ~name:(Ident.of_string "missing_interface") ~parameter source.ty)
         && Environment.snapshot absent == untouched);
      let live = make_type_variable "β" in
      let value_type = substitute_types [live,to_type_variable parameter] source.ty in
      let reused = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Observations.registered environment ~name:(Ident.of_string "registered_library_list") ~parameter:live value_type)
        |> Option.get in
      check "instantiated registry reuse retains the actual existing public operations"
        (fst (Syntax.destruct_constant reused.mapping.constant) = "Data.List.Basic.map"
         && fst (Syntax.destruct_constant reused.lifting) = "Data.List.Relation.related"
         && type_equal reused.container.presentation.parameter live
         && not (type_equal reused.mapping.target_parameter live));
      check "instantiated registry reuse states membership by the existing public operations"
        (fst (Syntax.destruct_constant reused.member) = "Data.List.Basic.member"
         && fst (Syntax.destruct_constant reused.every) = "Data.List.Basic.all"
         && closed_constructive reused.member_law && closed_constructive reused.every_law);
      check "map-target coincidence is freshened before source substitution"
        (closed_constructive reused.mapping.computation && closed_constructive reused.preserves);
      let before = Environment.signature environment in
      let inferred = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Observations.create environment ~name:(Ident.of_string "inferred_library_list") ~parameter:live
          value_type) in
      check "a registered interface is rebuilt once in a theory, declaring nothing more"
        (inferred == reused && Signature.same_declarations before (Environment.signature environment));
      check "observation inference rechecks a registered recursive datatype and retains its public interface"
        (fst (Syntax.destruct_constant inferred.mapping.constant) = "Data.List.Basic.map"
         && fst (Syntax.destruct_constant inferred.lifting) = "Data.List.Relation.related"
         && closed_constructive inferred.mapping.computation && closed_constructive inferred.preserves
         && List.length inferred.constructors = List.length source.constructors);
      let incomplete = Container_interface_registry.make (Environment.signature environment) ~value_type:source.ty ~parameter
          ~target_parameter:mapping.target_parameter ~mapping:mapping.constant ~map_equations:[]
          ~lifting:layer.lifting ~related_equations:[] ~member ~member_equations:[] ~every ~every_equations:[] ~monotone:[] in
      let failing = Environment.create original in
      Environment.register_container_interface failing incomplete;
      let unchanged = Environment.snapshot failing in
      refused_with "hints cannot replace compatibility proofs and failed reconstruction rolls back every declaration"
        "container compatibility: map: proof: unsolved goals"
        (fun () -> Observations.registered failing ~name:(Ident.of_string "incomplete_interface") ~parameter source.ty);
      check "hints cannot replace compatibility proofs and failed reconstruction rolls back every declaration"
        (Environment.snapshot failing == unchanged);
      let fresh = Environment.create original in
      let facts = equations "Data.List.Basic.map.simps" @ related_equations @ member_equations @ every_equations in
      Observations.register fresh ~name:(Ident.of_string "source_container_interface") declaration ~facts;
      check "parsed public interfaces are certified before native registration"
        (List.length (Container_interface_registry.entries (Environment.container_interfaces fresh)) = 1);
      let unchanged = Environment.snapshot fresh in
      refused_with "duplicate interface declarations fail without altering the environment"
        "container: a public interface is already registered for this datatype and live parameter"
        (fun () -> Observations.register fresh ~name:(Ident.of_string "duplicate_container_interface") declaration ~facts);
      check "duplicate interface declarations fail without altering the environment"
        (Environment.snapshot fresh == unchanged);
      let fresh = Environment.create original in
      let unchanged = Environment.snapshot fresh in
      refused_with "wrong map operations are rejected before any declaration is published"
        "container: map needs one independent source and target element type variable"
        (fun () -> Observations.register fresh ~name:(Ident.of_string "wrong_container_operation")
          {declaration with mapping=declaration.lifting} ~facts);
      check "wrong map operations are rejected before any declaration is published"
        (Environment.snapshot fresh == unchanged);
      refused_with "maps for another nominal datatype are rejected without changing the environment"
        "container: map must act on the named datatype"
        (fun () -> Observations.register fresh ~name:(Ident.of_string "wrong_container_datatype")
          {declaration with datatype=Ident.of_string "Data.Maybe.Basic.maybe"} ~facts);
      check "maps for another nominal datatype are rejected without changing the environment"
        (Environment.snapshot fresh == unchanged));
  run "an adopting deriving request registers the existing operations as an interface" (fun () ->
      let imports = Library_fixture.load_all foundation ["Data.List.Basic";"Data.List.Relation";"Function.Basic";"Relation.Basic"] in
      let checked = success (check_document ~imports foundation {|theory SourceContainer where
open import Function.Basic
open import Relation.Basic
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
deriving (map, member, every, related) for seq where
  map = seq_map,
  member = seq_member,
  every = seq_all,
  related = seq_related
using seq_map.simps seq_member.def seq_any.simps seq_all.simps seq_related.simps
lemma retained:
  shows seq_map f Empty = Empty
by (simp only: seq_map.simps)
|}) in
      let state = Theory.environment checked.theory in
      check "the request publishes one checked interface without replacing operations"
        (List.length (Container_interface_registry.entries state.container_interfaces) = 1
         && Option.is_some (Theory.find_fact checked.theory (Ident.of_string "SourceContainer.retained")));
      let occurrences = List.concat_map (fun (result : Theory_document.result) -> result.occurrences) checked.results in
      let prepared = Graded_presentation.Source_html.display
          ~type_entity:(fun name -> Some {Documentation.kind=Type;name=Ident.of_string name}) ~constructor:(fun _ -> false)
          (Source.text checked.document.source,occurrences) in
      let referenced = ref [] in
      let linker : Graded_presentation.Documentation_html.linker = {
        href=(fun entity -> Some ("checked/" ^ Ident.to_string entity.Documentation.name));
        referenced=(fun entity -> referenced := entity :: !referenced);popups=true;deferred=false} in
      let html = Graded_presentation.(Html.to_string (Source_html.all prepared linker)) in
      check "HTML highlights the request and links its resolved datatype, operations and facts"
        (contains html "<span class=\"k\">deriving</span>"
         && contains html "href=\"checked/SourceContainer.seq\""
         && contains html "href=\"checked/SourceContainer.seq_map\""
         && contains html "href=\"checked/SourceContainer.seq_related\""
         && contains html "href=\"checked/SourceContainer.seq_map.simps\"");
      check "HTML source references retain public operation popup identities"
        (List.exists (fun (entity : Documentation.entity) -> entity.kind = Constant
            && Ident.to_string entity.name = "SourceContainer.seq_map") !referenced);
      let source = Source.make ~uri:"memory:///BadContainer.grd" ~version:1 {|theory BadContainer where
import Data.List.Basic as List
import Data.List.Relation as Relation
open import Function.Basic
open import Relation.Basic
deriving (map, related) for List.list where map = List.map, related = Relation.related
using Missing.equations
|} in
      let document = success (parse_theory source) in
      let initial = Theory.import ~name:document.name foundation imports in
      let prefix = ref None in
      let rejected = match Theory_document.check ~options:{Theory_document.default_check_options with on_failure = Some (fun failed -> prefix := Some failed.theory)} initial document with
        | Ok _ -> false
        | Error diagnostic -> contains diagnostic.message "unknown fact" in
      check "unknown equation facts reject the request without publishing hints or helper symbols"
        (rejected && match !prefix with
          | None -> false
          | Some prefix -> Container_interface_registry.entries (Theory.environment prefix).container_interfaces = []
              && Theory.signature prefix == Theory.signature initial));
  run "codata observations use the actual recursive library list interface" (fun () ->
      let codata = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata rose α where label : α, children : Data.List.Basic.list (rose α)")) in
      let rec public_constants term =
        if Syntax.is_constant term then not (Generated_name.is_internal (fst (Syntax.destruct_constant term)))
        else if Syntax.is_application term then let f,x = Syntax.destruct_application term in public_constants f && public_constants x
        else if Syntax.is_abstraction term then public_constants (snd (Syntax.destruct_abstraction term))
        else true in
      let rec contains_constant name term =
        if Syntax.is_constant term then fst (Syntax.destruct_constant term) = name
        else if Syntax.is_application term then let f,x = Syntax.destruct_application term in contains_constant name f || contains_constant name x
        else if Syntax.is_abstraction term then contains_constant name (snd (Syntax.destruct_abstraction term))
        else false in
      check "recursive-list codata publishes closed constructive coinduction and unfolding"
        (List.for_all closed_constructive (codata.coinduct :: codata.representation_coinduct :: codata.unfold_simps));
      check "recursive-list coinduction retains the public library relation without representation constants"
        (public_constants (conclusion codata.coinduct)
         && contains_constant "Data.List.Relation.related" (conclusion codata.coinduct));
      let presentation = Parser.parse_cofun (Environment.syntax environment)
          "cofun unary_rose : α → rose α where label (unary_rose x) = x | children (unary_rose x) = Data.List.Basic.Cons (unary_rose x) Data.List.Basic.Nil" in
      let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
      check "registered recursive-list constructors guard recursive copattern calls"
        (List.length equations = 2 && List.for_all closed_constructive equations);
      ignore (Corec.computation_rules (Environment.syntax environment) presentation equations);
      let presentation = Parser.parse_cofun (Environment.syntax environment)
          "cofun rose_map : (α → β) → rose α → rose β where label (rose_map f t) = f (label t) | children (rose_map f t) = Data.List.Basic.map (rose_map f) (children t)" in
      let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
      check "a certified recursive-list map guards a type-changing corecursive function"
        (List.length equations = 2 && List.for_all closed_constructive equations
         && List.length (type_variables (constant_type (Environment.signature environment) "rose_map")) = 2);
      ignore (Corec.computation_rules (Environment.syntax environment) presentation equations);
      let before_invalid = Environment.snapshot environment in
      refused_with "a certified map cannot inspect a recursive result to obtain its input list"
        "cofun: a certified map source inspects a recursive result"
        (fun () -> Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment
          (Parser.parse_cofun (Environment.syntax environment)
            "cofun rose_bad : rose α → rose α where label (rose_bad t) = label t | children (rose_bad t) = Data.List.Basic.map (λu. u) (children (rose_bad t))"));
      check "a rejected certified-map source restores the whole environment"
        (Environment.snapshot environment == before_invalid));
  finish ()
