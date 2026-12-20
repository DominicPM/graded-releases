(* Membership, every, relation lifting and the generic map laws of certified
   containers, and the public member and every forms of each kind of layer,
   including empty position types and empty function domains. *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Numerals ()
open Fixture
module Tuple = (val bootstrap.tuple)
module Layers = Container_layer.Make (Package) (Unit_representation) (Tuple)

let budget f = Work_budget.with_limit ~steps:50000000 ~poll:(fun () -> ()) f

let parameter = make_type_variable "α"

let create name body = budget (fun () -> Layers.create environment ~name:(Ident.of_string name) ~parameter body)


let empty_type = lazy (Environment.declare environment (fun signature -> Subtype.define signature
    { Subtype_spec.name=Ident.of_string "empty_membership_index";
      representation=Ident.of_string "represent_empty_membership_index";parameters=[];
      predicate=make_abstraction (make_variable ("p",prop_type),Syntax.falsity_term) })).ty

let list_type = lazy (
  let datatype = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
      "data membership_list σ = MembershipNil | MembershipCons σ (membership_list σ)")) in
  fun element -> substitute_types [element,to_type_variable (make_type_variable "σ")] datatype.ty)

let contents_at (c : Container.presentation) value position element =
  Syntax.make_applications (c.contents,[value;position;element])

let instance (container : Container.t) element =
  (Container.instantiate [element,to_type_variable container.presentation.parameter] container).presentation

let law_body law = Syntax.strip_forall (conclusion law)

let check_law name law variables expected =
  let actual,body = law_body law in
  check (name ^ " is a closed constructive law")
    (closed_constructive law);
  check (name ^ " states exactly the expected law")
    (List.length actual = List.length variables
     && List.for_all2 (fun a b -> type_equal (type_of a) (type_of b)) actual variables
     && Kernel.alpha_equal body (substitute (List.combine actual (List.map to_variable variables)) expected))

let check_membership name (container : Container.t) =
  let c = container.presentation in
  let value = make_variable ("value",c.value_type) and x = make_variable ("x",c.parameter) in
  let predicate = make_variable ("P",Syntax.make_function_type (c.parameter,prop_type)) in
  let position = make_variable ("position",c.position_type) in
  check (name ^ ": member is a stored position")
    (Kernel.alpha_equal (Container.member c x value) (Syntax.make_exists (position,contents_at c value position x)));
  check (name ^ ": every constrains each stored value")
    (Kernel.alpha_equal (Container.every c predicate value)
       (Syntax.make_iterated_forall ([position;x],Syntax.make_implication (contents_at c value position x,
          make_application (predicate,x)))))

let check_relations name (container : Container.t) =
  let c = container.presentation in
  let position = make_variable ("position",c.position_type) and x = make_variable ("x",c.parameter) in
  let unique = budget (fun () -> Container.relate_unique container) in
  let variables,_ = law_body unique in
  let relation = List.hd variables in
  let _,rest = Syntax.destruct_function_type (type_of relation) in
  let target,_ = Syntax.destruct_function_type rest in
  let t = instance container target in
  let value = make_variable ("value",c.value_type) and y = make_variable ("y",target) in
  let other = make_variable ("other",t.value_type) in
  check (name ^ ": the unique relation lift reaches a fresh element type")
    (not (Syntax.type_member target (type_variables c.value_type)));
  check_law (name ^ ": relate_unique") unique [relation;value]
    (Syntax.make_implication (
       Syntax.make_iterated_forall ([position;x],Syntax.make_implication (contents_at c value position x,
         Syntax.make_unique_exists (y,Syntax.make_applications (relation,[x;y])))),
       Syntax.make_unique_exists (other,Container.related c relation value other)));
  let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
  let a = make_variable ("a",c.parameter) and b = make_variable ("b",c.parameter) in
  let equality = Syntax.make_abstractions ([a;b],Syntax.make_equation (a,b)) in
  check_law (name ^ ": related_equality") (budget (fun () -> Container.related_equality container)) [left;right]
    (Syntax.make_equation (Container.related c equality left right,Syntax.make_equation (left,right)));
  (* The converse, membership, guarded monotonicity and composition laws,
     at fresh element types. *)
  let element_types law =
    let variables,_ = law_body law in
    List.sort_uniq type_compare (List.filter (fun ty -> not (Syntax.type_member ty (c.parameter :: type_variables c.value_type)))
      (List.concat_map (fun v -> type_variables (type_of v)) variables)) in
  let target_of law = match element_types law with
    | [ target ] -> target
    | _ -> failwith (name ^ ": a law over one fresh element type") in
  let converse = budget (fun () -> Container.related_converse container) in
  let target = target_of converse in
  let t = instance container target in
  let r = make_variable ("R",Syntax.make_function_type (c.parameter,Syntax.make_function_type (target,prop_type))) in
  let q = make_variable ("S",type_of r) in
  let a = make_variable ("x",c.parameter) and b = make_variable ("y",target) in
  let other = make_variable ("right",t.value_type) in
  check_law (name ^ ": related_converse") converse [r;left;other]
    (Syntax.make_equation (Container.related t (Syntax.make_abstractions ([b;a],Syntax.make_applications (r,[a;b]))) other left,
       Container.related c r left other));
  let member = budget (fun () -> Container.related_member container) in
  check_law (name ^ ": related_member") member [r;left;other;a]
    (Syntax.make_implication (Container.related c r left other,Syntax.make_implication (Container.member c a left,
       Syntax.make_exists (b,Syntax.make_conjunction (Container.member t b other,Syntax.make_applications (r,[a;b]))))));
  check_law (name ^ ": related_mono_member") (budget (fun () -> Container.related_mono_member container)) [r;q;left;other]
    (Syntax.make_implication (
       Syntax.make_iterated_forall ([a;b],Syntax.make_implication (Container.member c a left,
         Syntax.make_implication (Container.member t b other,
           Syntax.make_implication (Syntax.make_applications (r,[a;b]),Syntax.make_applications (q,[a;b]))))),
       Syntax.make_implication (Container.related c r left other,Container.related c q left other)));
  let compose = budget (fun () -> Container.related_compose container) in
  match element_types compose with
  | [ first; second ] ->
      let middle_type,final_type = if type_equal first target then first,second else second,first in
      let m = instance container middle_type and u = instance container final_type in
      let r = make_variable ("R",Syntax.make_function_type (c.parameter,Syntax.make_function_type (middle_type,prop_type))) in
      let q = make_variable ("S",Syntax.make_function_type (middle_type,Syntax.make_function_type (final_type,prop_type))) in
      let b = make_variable ("y",middle_type) and z = make_variable ("z",final_type) in
      let middle = make_variable ("middle",m.value_type) and right = make_variable ("right",u.value_type) in
      check_law (name ^ ": related_compose") compose [r;q;left;middle;right]
        (Syntax.make_implication (Container.related c r left middle,Syntax.make_implication (Container.related m q middle right,
           Container.related c (Syntax.make_abstractions ([a;z],Syntax.make_exists (b,Syntax.make_conjunction (
               Syntax.make_applications (r,[a;b]),Syntax.make_applications (q,[b;z]))))) left right)))
  | _ -> check (name ^ ": related_compose is over two fresh element types") false

let check_map name (container : Container.t) (mapping : Container_map.t) =
  let c = container.presentation and target = mapping.target_parameter in
  let t = instance container target in
  let map f value = Syntax.make_applications (mapping.constant,[f;value]) in
  let function_ name = make_variable (name,Syntax.make_function_type (c.parameter,target)) in
  let f = function_ "f" and g = function_ "g" in
  let value = make_variable ("value",c.value_type) and position = make_variable ("position",c.position_type) in
  let x = make_variable ("x",c.parameter) and y = make_variable ("y",target) in
  let law what = budget (fun () -> what container mapping) in
  check_law (name ^ ": contents_map") (law Container_map.contents_map) [f;value;position;y]
    (Syntax.make_equation (contents_at t (map f value) position y,
       Syntax.make_exists (x,Syntax.make_conjunction (contents_at c value position x,
         Syntax.make_equation (y,make_application (f,x))))));
  check_law (name ^ ": congruence") (law Container_map.congruence) [f;g;value]
    (Syntax.make_implication (
       Syntax.make_iterated_forall ([position;x],Syntax.make_implication (contents_at c value position x,
         Syntax.make_equation (make_application (f,x),make_application (g,x)))),
       Syntax.make_equation (map f value,map g value)));
  let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
  let a = make_variable ("a",c.parameter) and b = make_variable ("b",c.parameter) in
  let injective = Syntax.make_iterated_forall ([a;b],Syntax.make_implication (
      Syntax.make_equation (make_application (g,a),make_application (g,b)),Syntax.make_equation (a,b))) in
  check_law (name ^ ": injective") (law Container_map.injective) [g;left;right]
    (Syntax.make_implication (injective,Syntax.make_implication (
       Syntax.make_equation (map g left,map g right),Syntax.make_equation (left,right))));
  let image = make_variable ("value",t.value_type) and preimage = make_variable ("source",c.value_type) in
  check_law (name ^ ": lift") (law Container_map.lift) [g;image]
    (Syntax.make_implication (injective,Syntax.make_implication (
       Syntax.make_iterated_forall ([position;y],Syntax.make_implication (contents_at t image position y,
         Syntax.make_exists (x,Syntax.make_equation (make_application (g,x),y)))),
       Syntax.make_exists (preimage,Syntax.make_equation (map g preimage,image)))));
  let relation = make_variable ("G",Syntax.make_function_type (c.parameter,Syntax.make_function_type (target,prop_type))) in
  check_law (name ^ ": related_map") (law Container_map.related_map) [relation;f;value]
    (Syntax.make_implication (
       Syntax.make_iterated_forall ([position;x],Syntax.make_implication (contents_at c value position x,
         Syntax.make_applications (relation,[x;make_application (f,x)]))),
       Container.related c relation value (map f value)));
  (* Fusion with the map on either side, to a third element type. *)
  let final = Container.fresh_element ~avoid:[target] ~name:"γ" container in
  let u = instance container final in
  let other = make_variable ("other",u.value_type) and z = make_variable ("z",final) in
  let q = make_variable ("Q",Syntax.make_function_type (target,Syntax.make_function_type (final,prop_type))) in
  check_law (name ^ ": related_map_left") (budget (fun () -> Container_map.related_map_left ~final container mapping))
    [q;f;value;other]
    (Syntax.make_equation (Container.related t q (map f value) other,
       Container.related c (Syntax.make_abstractions ([x;z],Syntax.make_applications (q,[make_application (f,x);z])))
         value other));
  let q = make_variable ("Q",Syntax.make_function_type (final,Syntax.make_function_type (target,prop_type))) in
  check_law (name ^ ": related_map_right") (budget (fun () -> Container_map.related_map_right ~final container mapping))
    [q;f;value;other]
    (Syntax.make_equation (Container.related u q other (map f value),
       Container.related u (Syntax.make_abstractions ([z;x],Syntax.make_applications (q,[z;make_application (f,x)])))
         other value))

let check_all name (container,mapping) =
  check_membership name container;
  check_relations name container;
  check_map name container mapping

let define_datatype text = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) text))

let option_type = lazy (
  let datatype = define_datatype "data membership_option σ = MembershipNone | MembershipSome σ" in
  fun element -> substitute_types [element,to_type_variable (make_type_variable "σ")] datatype.ty)

let triple_type = lazy (
  let datatype = define_datatype "data membership_triple σ τ = MembershipTriple σ τ σ" in
  fun element fixed -> substitute_types [element,to_type_variable (make_type_variable "σ");
    fixed,to_type_variable (make_type_variable "τ")] datatype.ty)

(* The eliminator of a named datatype at [prop], applied to branches. *)
let case_of name value branches =
  let combinator = Datatype.eliminator (Datatype.datatype environment (Ident.of_string name)) in
  let expected = List.fold_right (fun branch range -> Syntax.make_function_type (type_of branch,range))
      branches (Syntax.make_function_type (type_of value,prop_type)) in
  Syntax.make_applications (instantiate (Syntax.type_match (type_of combinator) expected []) combinator,branches @ [value])

let y = make_variable ("y",parameter)
let predicate = make_variable ("P",Syntax.make_function_type (parameter,prop_type))
let holds x = make_application (predicate,x)
let index_variable domain = make_variable ("index",domain)

(* The public member and every forms of a layer, given as functions of the
   layer value, and their exact laws against the semantic forms. *)
let check_layer name (layer : Container_layer.t) ?member ?every ?relation () =
  let c = layer.container.presentation in
  let value = make_variable ("value",c.value_type) in
  (* The exact relation lift, from the parameter to the map's target. *)
  let target = layer.mapping.target_parameter in
  let r = make_variable ("R",Syntax.make_function_type (c.parameter,Syntax.make_function_type (target,prop_type))) in
  let left = make_variable ("left",c.value_type)
  and right = make_variable ("right",(instance layer.container target).value_type) in
  (match relation,Deferred.force layer.relation with
   | None,Error _ -> ()
   | Some expected,Ok (actual,law) ->
       check (name ^ ": the relation lift has its public form")
         (Kernel.alpha_equal actual (Syntax.make_abstractions ([r;left;right],expected r left right)));
       check_law (name ^ ": relation law") law [r;left;right]
         (Syntax.make_equation (Syntax.make_applications (actual,[r;left;right]),Container.related c r left right))
   | Some _,Error reason -> check (name ^ ": the relation lift is proved exact, not refused: " ^ reason) false
   | None,Ok _ -> check (name ^ ": no relation lift is claimed exact") false);
  Option.iter (fun member -> check (name ^ ": member has its public form")
    (Kernel.alpha_equal layer.member (Syntax.make_abstractions ([y;value],member value)))) member;
  Option.iter (fun every -> check (name ^ ": every has its public form")
    (Kernel.alpha_equal layer.every (Syntax.make_abstractions ([predicate;value],every value)))) every;
  check_law (name ^ ": member law") layer.member_law [y;value]
    (Syntax.make_equation (Syntax.make_applications (layer.member,[y;value]),Container.member c y value));
  check_law (name ^ ": every law") layer.every_law [predicate;value]
    (Syntax.make_equation (Syntax.make_applications (layer.every,[predicate;value]),Container.every c predicate value))

let check_layer_all name (layer : Container_layer.t) =
  check_all name (layer.container,layer.mapping);
  check_layer name layer

let pointwise domain body g =
  let index = index_variable domain in
  body (make_application (g,index)) index

let () =
  let fixed = make_type_variable "fixed" and delta = make_type_variable "δ" in
  run "identity layer" (fun () ->
    let layer = create "membership_identity" parameter in
    check_layer_all "identity" layer
      ~member:(fun value -> Syntax.make_equation (y,value)) ~every:holds
      ~relation:(fun r left right -> Syntax.make_applications (r,[left;right])) ());
  run "constant layer" (fun () ->
    let layer = create "membership_constant" fixed in
    check_layer_all "constant" layer ~member:(fun _ -> Syntax.falsity_term) ~every:(fun _ -> Syntax.truth_term)
      ~relation:(fun _ left right -> Syntax.make_equation (left,right)) ());
  run "constant layer at an empty position type" (fun () ->
    let container = Container.constant (Environment.signature environment) ~position_type:(Lazy.force empty_type)
        ~parameter fixed in
    let mapping = budget (fun () -> Container_map.define environment ~name:(Ident.of_string "membership_empty_constant_map") container) in
    check_all "empty-position constant" (container,mapping));
  let function_forms domain =
    (fun g -> pointwise domain (fun at index -> Syntax.make_exists (index,Syntax.make_equation (y,at))) g),
    (fun g -> pointwise domain (fun at index -> Syntax.make_forall (index,holds at)) g),
    (fun r left right -> let index = index_variable domain in
      Syntax.make_forall (index,Syntax.make_applications (r,[make_application (left,index);make_application (right,index)]))) in
  run "function layer" (fun () ->
    let member,every,relation = function_forms delta in
    check_layer_all "function" (create "membership_function" (Syntax.make_function_type (delta,parameter)))
      ~member ~every ~relation ());
  run "function layer over an empty domain" (fun () ->
    let empty = Lazy.force empty_type in
    let member,every,relation = function_forms empty in
    check_layer_all "empty-domain function" (create "membership_empty_function" (Syntax.make_function_type (empty,parameter)))
      ~member ~every ~relation ());
  run "product layer" (fun () ->
    check_layer_all "product" (create "membership_product" (Tuple.product_type parameter fixed))
      ~member:(fun value -> Syntax.make_disjunction (Syntax.make_equation (y,Tuple.mk_fst value),Syntax.falsity_term))
      ~every:(fun value -> Syntax.make_conjunction (holds (Tuple.mk_fst value),Syntax.truth_term))
      ~relation:(fun r left right -> Syntax.make_conjunction (
        Syntax.make_applications (r,[Tuple.mk_fst left;Tuple.mk_fst right]),
        Syntax.make_equation (Tuple.mk_snd left,Tuple.mk_snd right))) ());
  run "list layer" (fun () ->
    let layer = create "membership_list_layer" (Lazy.force list_type parameter) in
    let c = layer.container.presentation in
    check_layer_all "list" layer ~member:(Container.member c y) ~every:(Container.every c predicate) ());
  run "composition layer" (fun () ->
    let list = Lazy.force list_type in
    check_layer_all "composition" (create "membership_composition" (list (list parameter))) ());
  run "function of products layer" (fun () ->
    check_layer_all "function of products" (create "membership_function_product"
      (Syntax.make_function_type (delta,Tuple.product_type parameter parameter)))
      ~member:(pointwise delta (fun at index -> Syntax.make_exists (index,Syntax.make_disjunction (
        Syntax.make_equation (y,Tuple.mk_fst at),Syntax.make_equation (y,Tuple.mk_snd at)))))
      ~every:(pointwise delta (fun at index -> Syntax.make_forall (index,Syntax.make_conjunction (
        holds (Tuple.mk_fst at),holds (Tuple.mk_snd at)))))
      ~relation:(fun r left right -> let index = index_variable delta in
        let related project = Syntax.make_applications (r,[project (make_application (left,index));
                                                            project (make_application (right,index))]) in
        Syntax.make_forall (index,Syntax.make_conjunction (related Tuple.mk_fst,related Tuple.mk_snd))) ());
  let option_forms element value =
    let field = make_variable ("field",element) in
    case_of "membership_option" value [Syntax.falsity_term;make_abstraction (field,Syntax.make_equation (y,field))],
    case_of "membership_option" value [Syntax.truth_term;make_abstraction (field,holds field)] in
  run "finite datatype layer" (fun () ->
    let option = Lazy.force option_type in
    check_layer_all "option" (create "membership_option_layer" (option parameter))
      ~member:(fun value -> fst (option_forms parameter value)) ~every:(fun value -> snd (option_forms parameter value)) ());
  run "finite datatype layer with a fixed field" (fun () ->
    let triple = Lazy.force triple_type in
    let first = make_variable ("first",parameter) and middle = make_variable ("middle",fixed)
    and last = make_variable ("last",parameter) in
    let branch body = Syntax.make_abstractions ([first;middle;last],body) in
    check_layer_all "triple" (create "membership_triple_layer" (triple parameter fixed))
      ~member:(fun value -> case_of "membership_triple" value [branch (Syntax.make_disjunction (
        Syntax.make_equation (y,first),Syntax.make_equation (y,last)))])
      ~every:(fun value -> case_of "membership_triple" value [branch (Syntax.make_conjunction (holds first,holds last))]) ());
  run "composition of finite datatype layers" (fun () ->
    let option = Lazy.force option_type in
    let nested_value = make_variable ("nested",option parameter) in
    let outer value =
      let field = make_variable ("outer",option parameter) in
      case_of "membership_option" value [Syntax.falsity_term;
        make_abstraction (field,Syntax.make_equation (nested_value,field))] in
    check_layer_all "nested option" (create "membership_nested_option" (option (option parameter)))
      ~member:(fun value -> Syntax.make_exists (nested_value,Syntax.make_conjunction (outer value,
        fst (option_forms parameter nested_value))))
      ~every:(fun value -> let field = make_variable ("outer",option parameter) in
        case_of "membership_option" value [Syntax.truth_term;
          make_abstraction (field,snd (option_forms parameter field))]) ());
  finish ()
