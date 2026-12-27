(* Composed observation functors and their checked copattern definitions. *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Numerals ()
open Fixture
module Tuple = (val bootstrap.tuple)
module Layers = Container_layer.Make (Package) (Unit_representation) (Tuple)
module Trees = Final_tree.Make (Package)
module Codata_package = Codata.Make (Package) (Unit_representation) (Tuple)

let rec public_constants term =
  if Syntax.is_constant term then not (Generated_name.is_internal (fst (Syntax.destruct_constant term)))
  else if Syntax.is_application term then let f,x = Syntax.destruct_application term in public_constants f && public_constants x
  else if Syntax.is_abstraction term then public_constants (snd (Syntax.destruct_abstraction term))
  else true

(* The name a cofun or codata source declares, to say which instance a check is about. *)
let declared_name source = List.nth (String.split_on_char ' ' source) 1

let () =
  ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
      "data list_step α σ = Done | Next α σ"));
  ignore (Definition.define environment (Parser.parse_definition (Environment.syntax environment)
      "fun layer_case : γ → (α → σ → γ) → list_step α σ → γ where layer_case d f Done = d | layer_case d f (Next x rest) = f x rest"));
  Environment.add_mixfixes environment
    [Mixfix.make ~name:(Ident.of_string "layer_case_analysis") ~pattern:[] ~precedence:Mixfix.atom_precedence
       ~expansion:(Cases ("layer_case",["Done";"Next"])) ()];
  run "recursive datatype observations derive public structural interfaces" (fun () ->
      ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data branch_sequence σ = NoBranches | Branch σ (branch_sequence σ)"));
      let codata = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata branching α where branch_label : α, branches : branch_sequence (branching α)")) in
      check "unregistered recursive observations publish constructive laws with public relations"
        (List.for_all closed_constructive (codata.coinduct :: codata.representation_coinduct :: codata.unfold_simps)
         && public_constants (conclusion codata.coinduct));
      check "recursive observation relation uses its codata and observation namespace"
        (Syntax.is_constant (Parser.parse_term (Environment.syntax environment) "branching.branches.related")));
  run "datatype observations compose two finite certified layers" (fun () ->
      let codata = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata nested_layers α where nested_view : list_step α (list_step α (nested_layers α))")) in
      check "a terminating outer layer preserves unconditional inhabitance" (Syntax.is_exists (conclusion codata.inhabited));
      check "composed datatype observations publish closed constructive coinduction and unfolding"
        (List.for_all closed_constructive (codata.coinduct :: codata.representation_coinduct :: codata.unfold_simps));
      check "nested codata coinduction exposes public constructors without representation constants"
        (public_constants (conclusion codata.coinduct));
      let presentation = Parser.parse_cofun (Environment.syntax environment)
          "cofun nested_empty : nested_layers α where nested_view nested_empty = Done" in
      let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
      check "composed existing-value preservation reconstructs closed constructive copattern equations"
        (List.length equations = 1 && List.for_all closed_constructive equations);
      ignore (Corec.computation_rules (Environment.syntax environment) presentation equations);
      List.iter (fun source ->
        let presentation = Parser.parse_cofun (Environment.syntax environment) source in
        let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
            Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
        check (declared_name source ^ ": two-layer guarded copattern equations are closed and constructive")
          (List.length equations = 1 && List.for_all closed_constructive equations);
        ignore (Corec.computation_rules (Environment.syntax environment) presentation equations))
        ["cofun nested_repeat : α → nested_layers α where nested_view (nested_repeat x) = Next x (Next x (nested_repeat x))";
         "cofun nested_map : (α → β) → nested_layers α → nested_layers β where nested_view (nested_map f t) = (case nested_view t of Done ⇒ Done | Next x Done ⇒ Next (f x) Done | Next x (Next y rest) ⇒ Next (f x) (Next (f y) (nested_map f rest)))"];
      check "nested map retains independent source and target element types"
        (List.length (type_variables (constant_type (Environment.signature environment) "nested_map")) = 2);
      (* Compiling a definition and checking its computation rules read the
         right side by one guard grammar, so both refuse a case analysis
         whose scrutinee holds a recursive call. *)
      let inspected name = Printf.sprintf
          "layer_case Done (λy rest. Next y rest) (nested_view (%s x))" name in
      refused_with "a compiled definition refuses a scrutinee holding a recursive call"
        "cofun: a case scrutinee inspects a recursive result"
        (fun () -> Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
             Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment
               (Parser.parse_cofun (Environment.syntax environment)
                  ("cofun inspecting : α → nested_layers α where nested_view (inspecting x) = " ^ inspected "inspecting"))));
      let presentation = Parser.parse_cofun (Environment.syntax environment)
          "cofun nested_repeat : α → nested_layers α where nested_view (nested_repeat x) = Next x (Next x (nested_repeat x))" in
      let rule = Parser.parse_term (Environment.syntax environment)
          ("∀x. nested_view (nested_repeat x) = " ^ inspected "nested_repeat") in
      refused_with "a computation rule with the same right side is refused by the same grammar"
        "cofun: a computation rule nests or inspects a recursive continuation"
        (fun () -> Corec.computation_rules (Environment.syntax environment) presentation [Conversion.assumption rule]));
  run "finite observations contain product and fixed-domain continuation layers" (fun () ->
      List.iter (fun source ->
        let codata = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
          Codata_package.define environment (Parser.parse_codata (Environment.syntax environment) source)) in
        check (declared_name source ^ ": terminating outer observations need no field or index inhabitants")
          (Syntax.is_exists (conclusion codata.inhabited));
        check (declared_name source ^ ": composed product and indexed observations have closed constructive public laws")
          (List.for_all closed_constructive (codata.coinduct :: codata.unfold_simps)
           && public_constants (conclusion codata.coinduct)))
        ["codata nested_product α where grouped_view : list_step α (Prelude.Product.product (nested_product α) (nested_product α))";
         "codata nested_function α ι where branch_view : list_step α (ι → nested_function α ι)"]);
  run "nested inference supports repeated shared live arguments" (fun () ->
      ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data layer_pair α β = BothLayers α β"));
      ignore (Definition.define environment (Parser.parse_definition (Environment.syntax environment)
          "fun pair_case : (α → β → γ) → layer_pair α β → γ where pair_case f (BothLayers x y) = f x y"));
      Environment.add_mixfixes environment
        [Mixfix.make ~name:(Ident.of_string "pair_case_analysis") ~pattern:[] ~precedence:Mixfix.atom_precedence
           ~expansion:(Cases ("pair_case",["BothLayers"])) ()];
      let codata = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata shared_layers α where shared_view : layer_pair (list_step α (shared_layers α)) (list_step α (shared_layers α))")) in
      check "shared nested observations have constructive public laws without inhabitants"
        (Syntax.is_exists (conclusion codata.inhabited) && closed_constructive codata.coinduct
         && public_constants (conclusion codata.coinduct));
      let codata = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata different_layers α where different_view : layer_pair (different_layers α) (list_step α (different_layers α))")) in
      check "different finite live arguments have constructive public coinduction and unfolding"
        (List.for_all closed_constructive (codata.coinduct :: codata.representation_coinduct :: codata.unfold_simps)
         && public_constants (conclusion codata.coinduct));
      check "different-field observations publish their explicit public relation"
        (Syntax.is_constant (Parser.parse_term (Environment.syntax environment) "different_layers.different_view.related"));
      List.iter (fun source ->
        let presentation = Parser.parse_cofun (Environment.syntax environment) source in
        let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
        check (declared_name source ^ ": different-field guarded copatterns reconstruct exact constructive equations")
          (List.length equations = 1 && List.for_all closed_constructive equations);
        ignore (Corec.computation_rules (Environment.syntax environment) presentation equations))
        ["cofun different_repeat : α → different_layers α where different_view (different_repeat x) = BothLayers (different_repeat x) (Next x (different_repeat x))";
         "cofun different_map : (α → β) → different_layers α → different_layers β where different_view (different_map f t) = (case different_view t of BothLayers left Done ⇒ BothLayers (different_map f left) Done | BothLayers left (Next x rest) ⇒ BothLayers (different_map f left) (Next (f x) (different_map f rest)))"];
      check "different-field source maps retain independent source and target label types"
        (List.length (type_variables (constant_type (Environment.signature environment) "different_map")) = 2);
      ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data recursive_pair α β = PairStop | PairMore α β (recursive_pair α β)"));
      ignore (Work_budget.with_limit ~steps:8000000 ~poll:(fun () -> ()) (fun () ->
        Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata different_recursive α where recursive_view : recursive_pair (different_recursive α) (list_step α (different_recursive α))")));
      check "a recursive datatype with different live arguments observes through a recursive polynomial layer"
        (List.length (type_variables (constant_type (Environment.signature environment) "recursive_view")) = 1));
  run "finite datatype observations infer nested constructor field functors" (fun () ->
      ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data field_layer σ = NoField | WithFields σ (list_step nat σ)"));
      let codata = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata field_nested α where field_label : α, field_view : field_layer (field_nested α)")) in
      check "nested constructor fields produce public constructive coinduction and unfolding"
        (List.for_all closed_constructive (codata.coinduct :: codata.representation_coinduct :: codata.unfold_simps)
         && public_constants (conclusion codata.coinduct));
      check "nested constructor fields publish their observation relation"
        (Syntax.is_constant (Parser.parse_term (Environment.syntax environment) "field_nested.field_view.related"));
      List.iter (fun source ->
        let presentation = Parser.parse_cofun (Environment.syntax environment) source in
        let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
        check (declared_name source ^ ": nested constructor fields support guarded continuation and existing observation resumption")
          (List.length equations = 2 && List.for_all closed_constructive equations);
        ignore (Corec.computation_rules (Environment.syntax environment) presentation equations))
        ["cofun field_repeat : α → field_nested α where field_label (field_repeat x) = x | field_view (field_repeat x) = WithFields (field_repeat x) (Next Zero (field_repeat x))";
         "cofun field_clone : field_nested α → field_nested α where field_label (field_clone t) = field_label t | field_view (field_clone t) = field_view t"]);
  run "actual codata inference composes three finite datatype layers" (fun () ->
      let codata = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
        Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata deeply_nested α where deep_view : list_step α (list_step α (list_step α (deeply_nested α)))")) in
      check "three nested finite layers retain unconditional inhabitance and public constructive coinduction"
        (Syntax.is_exists (conclusion codata.inhabited) && closed_constructive codata.coinduct
         && public_constants (conclusion codata.coinduct)));
  run "final trees construct admissible graphs for composed finite layers" (fun () ->
      let alpha = make_type_variable "α" and outer_parameter = make_type_variable "outer" and parameter = make_type_variable "live" in
      let layer name parameter =
        let body = make_type (Environment.signature environment) ("list_step",[alpha;parameter]) in
        Layers.create environment ~name:(Ident.of_string name) ~parameter body in
      let outer = layer "tree_outer_layer" outer_parameter and inner = layer "tree_inner_layer" parameter in
      let composed = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Layers.compose environment ~name:(Ident.of_string "tree_composed_layer") outer inner) in
      let tree = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Trees.create environment ~name:(Ident.of_string "composed_tree") ~parameters:["α"] composed.container) in
      check "composed final tree observations and coinduction are closed constructive certificates"
        (List.for_all closed_constructive [tree.root_shape_law;tree.out_law;tree.coinduct]));
  run "copatterns compose finite layers with products and fixed index domains" (fun () ->
      let composed = Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata composed α where composed_label : α, pieces : Prelude.Product.product (composed α) (list_step α (composed α)), choices : nat → list_step α (composed α)") in
      check "composed observations retain conditional inhabitance" (Syntax.is_implication (conclusion composed.inhabited));
      List.iter (fun source ->
        let presentation = Parser.parse_cofun (Environment.syntax environment) source in
        let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
            Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
        check (declared_name source ^ ": composed copattern equations are closed and constructive")
          (List.length equations = 3 && List.for_all closed_constructive equations);
        ignore (Corec.computation_rules (Environment.syntax environment) presentation equations))
        ["cofun composed_repeat : α → composed α where composed_label (composed_repeat x) = x | pieces (composed_repeat x) = Prelude.Product.pair (composed_repeat x) (Next x (composed_repeat x)) | choices (composed_repeat x) n = Next x (composed_repeat x)";
         "cofun composed_clone : composed α → composed α where composed_label (composed_clone t) = composed_label t | pieces (composed_clone t) = pieces t | choices (composed_clone t) n = choices t n";
         "cofun composed_rebuild : composed α → composed α where composed_label (composed_rebuild t) = composed_label t | pieces (composed_rebuild t) = Prelude.Product.pair (Prelude.Product.fst (pieces t)) (Prelude.Product.snd (pieces t)) | choices (composed_rebuild t) n = choices t n"];
      let snapshot = Environment.snapshot environment in
      refused_with "composed observations cannot inspect their recursive continuations"
        "cofun: recursive calls must be guarded by certified layer constructors or maps"
        (fun () -> Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment
          (Parser.parse_cofun (Environment.syntax environment)
            "cofun composed_bad : α → composed α where composed_label (composed_bad x) = x | pieces (composed_bad x) = Prelude.Product.pair (composed_bad x) Done | choices (composed_bad x) n = choices (composed_bad x) n"));
      check "failed composed corecursion restores the whole environment"
        (Environment.snapshot environment == snapshot));
  run "function-valued product fields construct and resume pointwise layers" (fun () ->
      let codata = Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata function_product α where lambda_view : Prelude.Product.product (nat → list_step α (function_product α)) (function_product α)") in
      check "terminating function layers need no element parameter" (Syntax.is_exists (conclusion codata.inhabited));
      List.iter (fun source ->
        let presentation = Parser.parse_cofun (Environment.syntax environment) source in
        let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
            Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
        check (declared_name source ^ ": function-valued product copatterns reconstruct closed constructive equations")
          (List.length equations = 1 && List.for_all closed_constructive equations);
        ignore (Corec.computation_rules (Environment.syntax environment) presentation equations))
        ["cofun function_product_zero : function_product α where lambda_view function_product_zero = Prelude.Product.pair (λn : nat. Done) function_product_zero";
         "cofun function_product_clone : function_product α → function_product α where lambda_view (function_product_clone t) = Prelude.Product.pair (λn : nat. Prelude.Product.fst (lambda_view t) n) (Prelude.Product.snd (lambda_view t))"]);
  run "indexed optional layers retain constructor-pattern copattern rows" (fun () ->
      ignore (Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata indexed_layer α where indexed_view : nat → list_step α (indexed_layer α)"));
      let presentation = Parser.parse_cofun (Environment.syntax environment)
          "cofun indexed_rows : α → indexed_layer α where indexed_view (indexed_rows x) Zero = Done | indexed_view (indexed_rows x) (Suc n) = Next x (indexed_rows x)" in
      let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
      check "indexed layer patterns reconstruct each closed constructive equation"
        (List.length equations = 2 && List.for_all closed_constructive equations);
      ignore (Corec.computation_rules (Environment.syntax environment) presentation equations));
  finish ()
