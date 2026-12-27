[@@@warning "+4"]

open Kernel
open Syntax

let fact theory kind name =
  match Theory.resolve_fact theory name with
  | None -> Refusal.refuse ("native mapping: unknown " ^ kind ^ " " ^ Ident.to_string name)
  | Some fact -> match fact.theorems with
    | [theorem] -> fact, theorem
    | _ -> Refusal.refuse ("native mapping: " ^ kind ^ " must select exactly one source theorem")

let model_of ~control ~world ?evaluation theory name =
  let evidence kind name =
    let fact, theorem = fact theory kind name in
    {Native_natural_model.fact = fact.name; theorem; origin = List.nth_opt fact.origins 0} in
  let evaluation = Option.map (evidence "evaluation law") evaluation in
  let model = Native_natural_model.make ~control ?evaluation (Theory.signature theory)
      (evidence "arithmetic model" name) in
  Native_natural_model.admit ~control ~bound:(world) (Theory.signature theory) model;
  model

let certificate_of theory name =
  let fact, theorem = fact theory "certificate" name in
  {Native_mapping_registry.fact = fact.name; theorem; origin = List.nth_opt fact.origins 0}

let width_equality ?control ?(world = World.intuitionistic) theory source_width width =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let proposition = make_equation (source_width, Native_mapping_registry.width_numeral ~control width) in
  let script = match Proof_script.parse (Source.whole (Source.make ~uri:"generated:///native-mapping-width" ~version:0 "simp")) with
    | Ok script -> script
    | Error diagnostic -> Refusal.refuse (Diagnostic.to_string diagnostic) in
  match Proof_method.prove ~control theory (Tactics.mk_goal ~bound:(world) proposition) script with
  | Ok theorem -> theorem
  | Error diagnostic -> Refusal.refuse ("native mapping: cannot prove the requested logical width: " ^ Diagnostic.to_string diagnostic)

let unsigned ?control ?(world = World.intuitionistic) ?evaluation theory ~name ~source_type ~width ~encode ~decode
    ~model ~certificate ~requests ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let model = model_of ~control ~world ?evaluation theory model in
  let certificate = certificate_of theory certificate in
  let bound = world and signature = Theory.signature theory in
  let theorem = certificate.theorem in
  if not (Signature.admits signature theorem && World.leq (grade theorem) bound
          && context theorem = [] && hypotheses theorem = []
          && free_variables (conclusion theorem) = [] && term_type_variables (conclusion theorem) = []) then
    Refusal.refuse "native mapping: certificate must be closed, ground and available in the requested world";
  let source_width = match snd (strip_applications (conclusion theorem)) with
    | [_; _; _; width; _; _] -> width
    | _ -> Refusal.refuse "native mapping: expected an arithmetic-model representation certificate" in
  let width_equality = width_equality ~control ~world theory source_width width in
  let entry = Native_mapping_registry.make ~control signature ~name ~source_type ~width
      ~encode ~decode ~model ~certificate ~width_equality ~requests ~origin in
  Native_mapping_registry.admit ~control ~bound signature entry;
  entry

let family ?control ?(world = World.intuitionistic) ?evaluation theory ~name ~source_type ~dictionaries ~width
    ~encode ~decode ~model ~certificate ~requests ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let model = model_of ~control ~world ?evaluation theory model in
  let certificate = certificate_of theory certificate in
  let signature = Theory.signature theory in
  let family = Native_mapping_registry.make_family ~control signature ~name ~source_type
      ~dictionaries ~width ~encode ~decode ~model ~certificate ~requests ~origin in
  Native_mapping_registry.admit_family ~control ~bound:(world) signature family;
  family

let rec result_type ty = match ty with
  | Type_application (symbol, [_; rest], _) when symbol_equal symbol function_symbol -> result_type rest
  | Type_application _ | Type_variable _ -> ty

(* The one presentation of [ty] the theory declares, by its kind. *)
let presentation_of theory kind ty =
  let shown = Printer.string_of_type (Printer.options (Theory.syntax theory)) ty in
  let candidates = List.filter_map (fun package ->
      match Native_datatype_package.project package with
      | Some (entry : Native_datatype_package.entry) when Native_datatype_package.kind entry.presentation = kind ->
          Native_datatype_package.at entry ty
      | _ -> None) (Target_mapping_registry.entries (Theory.environment theory).target_mappings) in
  match candidates with
  | [presentation] -> presentation
  | [] -> Refusal.refuse ("native mapping: " ^ shown ^ " has no " ^ kind ^ " presentation in scope")
  | _ -> Refusal.refuse ("native mapping: " ^ shown ^ " has several " ^ kind ^ " presentations in scope")

let datatype ?control ?(world = World.intuitionistic) theory ~name ~source_type ~presentation ~operations ~targets ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let signature = Theory.signature theory and bound = world in
  let environment = Environment.create (Theory.environment theory) in
  let declared = List.find_map (fun (_, (datatype : Datatype.t)) ->
      Search_control.step control;
      match type_match_opt datatype.ty source_type [] with
      | Some substitution when type_equal (substitute_types substitution datatype.ty) source_type ->
          Some (Datatype.instantiate substitution datatype)
      | Some _ | None -> None) (Datatype.datatypes environment) in
  let declared = match declared with
    | Some declared -> declared
    | None -> Refusal.refuse "native mapping: a datatype presentation needs a checked datatype declaration of the source type" in
  (* Each presented constant at the source type: a constructor builds it, and
     a reflection consumes it. *)
  let at_source ~from constant =
    let ty = type_of constant in
    let anchor = if from then fst (destruct_function_type ty) else result_type ty in
    match type_match_opt anchor source_type [] with
    | Some substitution -> Kernel.instantiate substitution constant
    | None ->
        Refusal.refuse ("native mapping: " ^ fst (destruct_constant constant) ^ " is not stated over the source type") in
  let presentation = match presentation with
    | Native_datatype_package.Boolean {falsity; truth; reflection} ->
        Native_datatype_package.Boolean {falsity = at_source ~from:false falsity; truth = at_source ~from:false truth;
                                         reflection = at_source ~from:true reflection}
    | Option {none; some} -> Option {none = at_source ~from:false none; some = at_source ~from:false some}
    | List {nil; cons} -> List {nil = at_source ~from:false nil; cons = at_source ~from:false cons}
    | Tuple {constructor} -> Tuple {constructor = at_source ~from:false constructor} in
  let presented = Native_datatype_package.constructors presentation in
  let actual = List.map (fun (constructor : Datatype.constructor) -> constructor.constant) declared.constructors in
  if not (List.length presented = List.length actual
          && List.for_all (fun constructor -> List.exists (term_equal constructor) actual) presented
          && List.for_all (fun constructor -> List.exists (term_equal constructor) presented) actual) then
    Refusal.refuse ("native mapping: a " ^ Native_datatype_package.kind presentation
              ^ " presentation names every constructor of the source datatype exactly once");
  (* A Boolean's meaning is its reflection: proved from the reflection's own
     checked equations, never assumed from its name. *)
  let laws = match presentation with
    | Boolean {falsity; truth; reflection} ->
        let equations = match reflection with
          | Constant (symbol, _) ->
              (match Code_registry.find (Theory.environment theory).code symbol with
               | Some entry -> Code_registry.validate signature entry; entry.equations
               | None -> Refusal.refuse "native mapping: the Boolean reflection has no checked equations")
          | Variable _ | Application _ | Abstraction _ -> assert false in
        let simplifier = Simp.with_control (Simp.with_bound (Simp.addsimps Simp.basic_ss [equations]) bound) control in
        List.map (fun statement ->
            Search_control.step control;
            try Tactics.prove ~bound statement (Simp.full_simp_tactic simplifier [])
            with Refusal.Refused {origin; reason = message} -> Refusal.refuse_as origin ("native mapping: the Boolean reflection law is not proved: " ^ message))
          (Native_datatype_package.reflection_laws ~falsity ~truth ~reflection)
    | Option _ | List _ | Tuple _ -> [] in
  let operations = List.map (fun (operation, written, source) ->
      let fact, theorem = fact theory (Native_datatype_package.keyword operation ^ " law") written in
      let origin = match fact.origins with origin :: _ -> Some origin | [] -> Some source in
      Native_datatype_package.law ~control signature ~operation ~fact:fact.name ~theorem ~origin) operations in
  (* A list's scans answer in the Boolean of their tests' results, whose
     presentation gives the law's truth values. *)
  let answers = match presentation, operations with
    | List _, (law : Native_datatype_package.law) :: _ ->
        (match List.rev (snd (strip_applications (conclusion law.theorem))) with
         | operation :: _ ->
             (match presentation_of theory "boolean" (result_type (type_of operation)) with
              | Native_datatype_package.Boolean {falsity; truth; _} -> Some (falsity, truth)
              | Option _ | List _ | Tuple _ -> assert false)
         | [] -> None)
    | (Boolean _ | Option _ | List _ | Tuple _), _ -> None in
  (* The declaration's distinctness and injectivity laws, which the entry
     carries so that it is rechecked as free wherever it is validated. *)
  let freeness = Native_datatype_package.free_laws source_type presentation (Datatype.distinct declared @ declared.injective) in
  let entry = Native_datatype_package.make ~control signature ~name ~source_type ~presentation
      ~evidence:((declared.cases :: freeness) @ laws) ~laws:operations ~answers ~targets ~origin in
  Native_datatype_package.admit ~control ~bound signature entry;
  entry

let natural ?control ?(world = World.intuitionistic) theory ~name ~source_type ~laws ~targets ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  if not (type_equal source_type nat_type) then
    Refusal.refuse "native mapping: an arbitrary-precision presentation is stated over the natural numbers";
  let signature = Theory.signature theory and bound = world in
  let laws = List.map (fun (role, written, source) ->
      let fact, theorem = fact theory (Native_natural_package.role_keyword role ^ " law") written in
      let origin = match fact.origins with origin :: _ -> Some origin | [] -> Some source in
      Native_natural_package.law ~control signature ~role ~fact:fact.name ~theorem ~origin) laws in
  (* The result of the operation a law binds last, whose presentation gives
     the law's truth value or pair. *)
  let result role =
    List.find_map (fun (law : Native_natural_package.law) ->
        if law.role <> role then None
        else match List.rev (snd (strip_applications (conclusion law.theorem))) with
          | operation :: _ -> Some (result_type (type_of operation))
          | [] -> None) laws in
  (* The equality and comparison tests answer in one Boolean type, so either
     result gives its presentation. *)
  let truth = Option.map (fun ty -> match presentation_of theory "boolean" ty with
      | Native_datatype_package.Boolean {truth; _} -> truth
      | Option _ | List _ | Tuple _ -> assert false) (match result Equality with Some ty -> Some ty | None -> result Comparison) in
  let pair = Option.map (fun ty -> match presentation_of theory "tuple" ty with
      | Native_datatype_package.Tuple {constructor} -> constructor
      | Boolean _ | Option _ | List _ -> assert false) (result Division) in
  let entry = Native_natural_package.make ~control signature ~name ~laws ~truth ~pair ~targets ~origin in
  Native_natural_package.admit ~control ~bound signature entry;
  entry

(* The declared datatype of a type, at its own parameters. *)
let declaration control theory ty =
  let environment = Environment.create (Theory.environment theory) in
  List.find_map (fun (_, (datatype : Datatype.t)) ->
      Search_control.step control;
      match type_match_opt datatype.ty ty [] with
      | Some substitution when type_equal (substitute_types substitution datatype.ty) ty -> Some datatype
      | Some _ | None -> None) (Datatype.datatypes environment)

let recursion ?control ?(world = World.intuitionistic) theory ~name ~source_type ~relation ~laws ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let computation = match as_type source_type with
    | Some (computation, [first; second]) when is_type_variable first && is_type_variable second
                                               && not (type_equal first second) -> computation
    | Some _ | None ->
        Refusal.refuse "native mapping: a recursion model is stated over its computation type at two distinct type variables" in
  let constant (constructor : Datatype.constructor) = fst (destruct_constant constructor.constant) in
  let[@warning "-4"] return_, recur, calls, bind, list = match declaration control theory source_type with
    | Some {constructors = return_ :: recur :: ({arguments = [_; Field list; _]; _} as calls) :: rest; _}
      when List.compare_length_with rest 1 <= 0 ->
        constant return_, constant recur, constant calls,
        (match rest with [] -> None | [bind] -> Some (constant bind) | _ -> assert false), list
    | Some _ -> Refusal.refuse "native mapping: a recursion model's computation datatype has three constructors, \
                          returning, recurring and making calls, optionally followed by a Bind constructor"
    | None -> Refusal.refuse "native mapping: a recursion model needs a checked datatype declaration of its computation type" in
  let nil, cons = match declaration control theory list with
    | Some {constructors = [nil; cons]; _} -> constant nil, constant cons
    | _ -> Refusal.refuse "native mapping: the calls of a recursion model are a checked list datatype of two constructors" in
  let laws = List.map (fun (role, written, source) ->
      let fact, theorem = fact theory (Native_recursion_package.role_keyword role ^ " law") written in
      role, fact.name, theorem, (match fact.origins with origin :: _ -> Some origin | [] -> Some source)) laws in
  let signature = Theory.signature theory in
  let entry = Native_recursion_package.make ~control ?bind signature ~name ~computation ~constructors:(return_, recur, calls)
      ~list:(fst (destruct_type list)) ~list_constructors:(nil, cons) ~relation:(fst (destruct_constant relation))
      ~laws ~origin in
  Native_recursion_package.admit ~control ~bound:(world) signature entry;
  entry

(* A branching model, over its computation type at three distinct type
   variables, whose two constructors settle and branch. *)
let branching ?control ?(world = World.intuitionistic) theory ~name ~source_type ~relation ~laws ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let computation = match as_type source_type with
    | Some (computation, ([_; _; _] as parameters)) when List.for_all is_type_variable parameters
          && List.length (List.sort_uniq compare (List.map destruct_type_variable parameters)) = 3 -> computation
    | Some _ | None ->
        Refusal.refuse "native mapping: a branching model is stated over its computation type at three distinct type variables" in
  let constant (constructor : Datatype.constructor) = fst (destruct_constant constructor.constant) in
  let settle, branch = match declaration control theory source_type with
    | Some {constructors = [settle; branch]; _} -> constant settle, constant branch
    | Some _ -> Refusal.refuse "native mapping: a branching model's computation datatype has two constructors, \
                          settling and branching"
    | None -> Refusal.refuse "native mapping: a branching model needs a checked datatype declaration of its computation type" in
  let laws = List.map (fun (role, written, source) ->
      let fact, theorem = fact theory (Native_recursion_package.role_keyword role ^ " law") written in
      role, fact.name, theorem, (match fact.origins with origin :: _ -> Some origin | [] -> Some source)) laws in
  let signature = Theory.signature theory in
  let entry = Native_recursion_package.make_branching ~control signature ~name ~computation
      ~constructors:(settle, branch) ~relation:(fst (destruct_constant relation)) ~laws ~origin in
  Native_recursion_package.admit_branching ~control ~bound:world signature entry;
  entry

(* An array presentation: the source type's one constructor wraps a list,
   whose declared constructors and the option presentation of the index
   law's result anchor the laws. *)
let array ?control ?(world = World.intuitionistic) theory ~name ~source_type ~wrap ~laws ~targets ~origin =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let signature = Theory.signature theory and bound = world in
  let instance ty = function
    | Some (datatype : Datatype.t) -> Datatype.instantiate (type_match datatype.ty ty []) datatype
    | None -> Refusal.refuse "native mapping: an array presentation needs checked datatype declarations of the array and its list" in
  let declared = instance source_type (declaration control theory source_type) in
  let written = Option.map (fun substitution -> Kernel.instantiate substitution wrap)
      (type_match_opt (result_type (type_of wrap)) source_type []) in
  let wrap = match declared.constructors, written with
    | [constructor], Some written when term_equal written constructor.constant -> constructor.constant
    | _ -> Refusal.refuse "native mapping: an array presentation names the one constructor of the source datatype" in
  let list = match type_of wrap with
    | Type_application (symbol, [list; _], _) when symbol_equal symbol function_symbol -> list
    | Type_application _ | Type_variable _ -> Refusal.refuse "native mapping: the array constructor wraps a list" in
  let nil, cons = match (instance list (declaration control theory list)).constructors with
    | [nil; cons] -> nil.constant, cons.constant
    | _ -> Refusal.refuse "native mapping: the array constructor wraps a list datatype of two constructors" in
  let laws = List.map (fun (role, written, source) ->
      let fact, theorem = fact theory (Native_array_package.role_keyword role ^ " law") written in
      let origin = match fact.origins with origin :: _ -> Some origin | [] -> Some source in
      Native_array_package.law ~control signature ~role ~fact:fact.name ~theorem ~origin) laws in
  let none, some = match List.find_opt (fun (law : Native_array_package.law) -> law.role = Index) laws with
    | Some law ->
        let operation = type_of (Native_array_package.operation law) in
        let[@warning "-4"] arguments = match operation with
          | Type_application (_, [array; Type_application (_, [index; _], _)], _) -> [array; index]
          | _ -> [] in
        if not (List.length arguments = 2 && type_equal (List.nth arguments 1) nat_type) then
          Refusal.refuse "native mapping: the index law's operation has a different type";
        (match presentation_of theory "option" (result_type operation) with
         | Native_datatype_package.Option {none; some} -> Some none, Some some
         | Boolean _ | List _ | Tuple _ -> assert false)
    | None -> None, None in
  let entry = Native_array_package.make ~control signature ~name ~source_type ~wrap ~evidence:declared.cases
      ~nil ~cons ~none ~some ~laws ~targets ~origin in
  Native_array_package.admit ~control ~bound signature entry;
  entry

let begins_branching laws = match laws with
  | (role, _, _) :: _ -> role = Native_recursion_package.Settle
  | [] -> false

let declare ?control ?world theory (spec : Native_mapping_spec.t) ~origin =
  match spec with
  | Array spec ->
      Native_array_package.pack (array ?control ?world theory ~name:spec.name ~source_type:spec.source_type
          ~wrap:spec.wrap ~laws:spec.laws ~targets:spec.targets ~origin)
  | Recursion spec when begins_branching spec.laws ->
      Native_recursion_package.pack_branching (branching ?control ?world theory ~name:spec.name
          ~source_type:spec.source_type ~relation:spec.relation ~laws:spec.laws ~origin)
  | Recursion spec ->
      Native_recursion_package.pack (recursion ?control ?world theory ~name:spec.name ~source_type:spec.source_type
          ~relation:spec.relation ~laws:spec.laws ~origin)
  | Natural spec ->
      Native_natural_package.pack (natural ?control ?world theory ~name:spec.name ~source_type:spec.source_type
          ~laws:spec.laws ~targets:spec.targets ~origin)
  | Datatype spec ->
      Native_datatype_package.pack (datatype ?control ?world theory ~name:spec.name ~source_type:spec.source_type
          ~presentation:spec.presentation ~operations:spec.laws ~targets:spec.targets ~origin)
  | Unsigned spec ->
  match spec.width, spec.dictionaries with
  | Bits width, [] ->
      Native_unsigned_package.pack (unsigned ?control ?world theory ~name:spec.name ~source_type:spec.source_type
          ~width ~encode:spec.encode ~decode:spec.decode ~model:spec.model ?evaluation:(Option.map fst spec.evaluation)
          ~certificate:spec.certificate ~requests:spec.requests ~origin)
  | Term width, dictionaries ->
      Native_unsigned_package.pack_family (family ?control ?world theory ~name:spec.name ~source_type:spec.source_type
          ~dictionaries ~width ~encode:spec.encode ~decode:spec.decode ~model:spec.model
          ?evaluation:(Option.map fst spec.evaluation) ~certificate:spec.certificate ~requests:spec.requests ~origin)
  | Bits _, _ :: _ -> Refusal.refuse "native mapping: a view family states its width as a term over its class context"

(* A proposed width: the value of a successor, unary-one or binary numeral.
   Only the kernel proof of the width equality makes it evidence. *)
let numeral_value term =
  let limit = 1 lsl 20 in
  let bounded value = if value > limit then None else Some value in
  (* Numerals are spotted by name; every other head is no numeral. *)
  let[@warning "-4"] rec binary term = match strip_applications term with
    | Constant ({name = "Prelude.Num.One"; _}, _), [] -> Some 1
    | Constant ({name = "Prelude.Num.Bit0"; _}, _), [rest] -> Option.bind (binary rest) (fun value -> bounded (2 * value))
    | Constant ({name = "Prelude.Num.Bit1"; _}, _), [rest] -> Option.bind (binary rest) (fun value -> bounded (2 * value + 1))
    | _ -> None in
  let[@warning "-4"] rec value term =
    if term_equal term zero_term then Some 0 else
    match strip_applications term with
    | Constant ({name = "Prelude.Operations.numeral"; _}, _), [_; _; digits] -> binary digits
    | Constant ({name = "Prelude.Operations.one"; _}, _), [_] -> Some 1
    | successor, [rest] when term_equal successor (fst (strip_applications (make_successor zero_term))) ->
        Option.bind (value rest) (fun value -> bounded (value + 1))
    | _ -> None in
  value term

type refusal = Not_instance | Dictionary of string | Width of string | Storage of string | Evidence of string

let instantiate ?control ?(world = World.intuitionistic) theory family source_type =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let signature = Theory.signature theory in
  let ( let* ) = Result.bind in
  let* classes = match Native_mapping_registry.instance family ~source_type with
    | Some (_, classes) -> Ok classes
    | None -> Error Not_instance in
  let* dictionaries = List.fold_right (fun ty found ->
      let* found = found in
      match Dictionary.resolve (Theory.syntax theory) ~scope:[] ty with
      | Ok dictionary -> Ok (dictionary :: found)
      | Error reason -> Error (Dictionary reason)) classes (Ok []) in
  let* instance_width = try Ok (Native_mapping_registry.instance_width family ~source_type ~dictionaries)
    with Refusal.Refused {reason = message; _} -> Error (Evidence message) in
  (* The width is evaluated by the declaring theory's simplifier and only
     trusted once the kernel has proved it equal to that numeral. *)
  let simplifier = Simp.with_control (Simp.with_bound (Theory.environment theory).simplifier (world)) control in
  let evaluated = try right_side (conclusion (Simp.simp_conversion simplifier instance_width))
    with Refusal.Refused _ -> instance_width in
  let* width = match numeral_value evaluated with
    | Some width when width >= 1 && width <= 4096 -> Ok width
    | Some width -> Error (Width (Printf.sprintf "the width %d lies outside 1 to 4096" width))
    | None -> Error (Width "the width does not evaluate to a closed numeral") in
  let* width_equality = try Ok (width_equality ~control ~world theory instance_width width)
    with Refusal.Refused {reason = message; _} -> Error (Width message) in
  let* () = match List.find_opt (fun (request : Native_mapping_registry.request) ->
      List.for_all (fun bits -> bits < width) request.containers) (Native_mapping_registry.family_requests family) with
    | Some request -> Error (Storage (Printf.sprintf "the logical width %d exceeds every container requested for backend %s"
        width request.backend))
    | None -> Ok () in
  try
    let entry = Native_mapping_registry.instantiate ~control signature family ~source_type ~dictionaries ~width ~width_equality in
    Native_mapping_registry.admit ~control ~bound:(world) signature entry;
    Ok entry
  with Refusal.Refused {reason = message; _} -> Error (Evidence message)
