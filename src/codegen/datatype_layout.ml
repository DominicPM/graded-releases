[@@@warning "+4"]

open Graded
open Kernel
module Types = Map.Make (struct type t = simple_type let compare = type_compare end)
module Terms = Map.Make (struct type t = term let compare = term_compare end)
module Symbols = Map.Make (struct type t = type_constructor symbol let compare = symbol_compare end)
module Names = Set.Make (String)
type group = {ty : simple_type; binding : Functional_native.datatype_binding;
              constructors : (Functional_ir.constructor * string * Doc_ir.t option) list;
              instances : Functional_ir.datatype list}
type t = {groups : group Types.t; actual : simple_type Types.t; schemes : simple_type Symbols.t}
exception Refused of Problem.t
let refuse code message = raise (Refused (Problem.make code message))
let same_document a b = match a, b with
  | None, None -> true
  | Some (a : Doc_ir.t), Some (b : Doc_ir.t) -> String.equal a.original b.original && a.blocks = b.blocks
  | _ -> false
let same_representation (a : Functional_native.datatype_representation option)
    (* Representations of different kinds differ. *)
    (b : Functional_native.datatype_representation option) = match[@warning "-4"] a, b with
  | None, None | Some Functional_native.Variant, Some Variant
  | Some Tuple, Some Tuple -> true
  | Some (Record a), Some (Record b) ->
      List.length a = List.length b && List.for_all2 (fun (a : Functional_native.datatype_field) (b : Functional_native.datatype_field) ->
          a.name = b.name && a.visibility = b.visibility && match a.projection, b.projection with
          | None, None -> true
          | Some a, Some b -> (match (Source_normalisation.entry a).constant, (Source_normalisation.entry b).constant with
              | Constant (a, _), Constant (b, _) -> symbol_equal a b
              | _ -> false)
          | _ -> false) a b
  | Some (Native_boolean a), Some (Native_boolean b) ->
      term_equal a.false_constructor b.false_constructor && term_equal a.true_constructor b.true_constructor
  | Some (Native_option a), Some (Native_option b) ->
      term_equal a.none_constructor b.none_constructor && term_equal a.some_constructor b.some_constructor
  | Some (Native_list a), Some (Native_list b) ->
      term_equal a.nil_constructor b.nil_constructor && term_equal a.cons_constructor b.cons_constructor
  | Some (Native_array a), Some (Native_array b) -> term_equal a.constructor b.constructor
  | _ -> false
let build ?control (input : Functional_native.input) =
  let control = Search_control.resolve control in
  let projections = lazy (Source_normalisation.create ~control ~world:input.source.world
      ~contexts:input.source.contexts input.source.theory) in
  Search_control.observe control @@ fun () -> try
    let source = List.fold_left (fun found (datatype : Functional_ir.datatype) ->
        Search_control.step control; Types.add datatype.ty datatype found) Types.empty input.source.datatypes in
    let actual = ref Types.empty and groups = ref Types.empty and schemes = ref Symbols.empty and modes = ref Symbols.empty in
    List.iter (fun (binding : Functional_native.datatype_binding) ->
        Search_control.step control;
        let refuse code message = raise (Refused (Problem.make ?primary:binding.layout_source code message)) in
        if Types.mem binding.source !actual then refuse Problem.FunctionalLayout "a datatype instance has multiple placements";
        let datatype = match Types.find_opt binding.source source with Some datatype -> datatype
          | None -> refuse Problem.FunctionalLayout "datatype placement does not name a used instance" in
        (match Functional_native.documentation_valid binding with Ok () -> () | Error problems -> raise (Refused (List.hd problems)));
        let generic = Option.is_some binding.scheme in
        let ty, constructors = match binding.scheme with
          | None -> datatype.ty, datatype.constructors
          | Some scheme ->
              if not (type_equal scheme datatype.declaration.ty) then
                refuse Problem.FunctionalRepresentation "generic placement does not name the original admitted datatype declaration";
              scheme, datatype.declaration.constructors in
        (match ty with
         | Type_variable _ -> refuse Problem.FunctionalRepresentation "a datatype representation needs a nominal declaration"
         | Type_application (symbol, _, _) ->
             (match Symbols.find_opt symbol !modes with
              | Some previous when previous <> generic -> refuse Problem.FunctionalRepresentation
                  "generic and instance representations of one datatype cannot be mixed"
              | _ -> modes := Symbols.add symbol generic !modes);
             if generic then schemes := Symbols.add symbol ty !schemes);
        if List.length binding.constructors <> List.length datatype.constructors then
          refuse Problem.FunctionalConstructor "constructor names must cover the actual datatype exactly";
        let selected = ref Terms.empty and names = ref Names.empty in
        List.iter (fun (constant, name) ->
            Search_control.step control;
            if Terms.mem constant !selected then
              refuse Problem.FunctionalConstructor "constructor placement repeats a source symbol";
            if Names.mem name !names then
              refuse Problem.FunctionalName "constructor placement repeats a target name";
            selected := Terms.add constant name !selected; names := Names.add name !names) binding.constructors;
        let constructors = List.map2 (fun (constructor : Functional_ir.constructor) (actual : Functional_ir.constructor) ->
            Search_control.step control;
            let name = match Terms.find_opt actual.constant !selected with Some name -> name
              | None -> refuse Problem.FunctionalConstructor "constructor placement is missing at its actual type instance" in
            let doc = Option.map snd (List.find_opt (fun (constant, _) -> term_equal constant actual.constant) (Functional_native.constructor_documents binding)) in
            constructor, name, doc) constructors datatype.constructors in
        let representation = Option.map (function
            | Functional_native.Variant -> Functional_native.Variant
            | (Record fields as representation) ->
                (match datatype.constructors with
                 | [constructor] when List.length fields = List.length constructor.fields -> ()
                 | _ -> refuse Problem.FunctionalRepresentation "a record needs one actual constructor and exactly one name for every field");
                let names = List.map (fun (field : Functional_native.datatype_field) -> field.name) fields in
                if List.length (List.sort_uniq String.compare names) <> List.length names then
                  refuse Problem.FunctionalName "record field names must be distinct";
                let constructor = List.hd datatype.constructors in
                List.iteri (fun index (field : Functional_native.datatype_field) ->
                    Search_control.step control;
                    Option.iter (fun receipt ->
                        let entry = Source_normalisation.entry receipt in
                        (match Source_normalisation.validate (Lazy.force projections) ~constant:entry.constant receipt with
                         | Ok () -> () | Error problems ->
                             let problem = List.hd problems in
                             raise (Refused {problem with primary = (match problem.primary with None -> binding.layout_source | some -> some)}));
                        let correct = match entry.equations with
                          | [equation] ->
                              let _, equation = Logic.specialise_all_variables [] equation in
                              let _, arguments = Syntax.strip_applications (Syntax.left_side (conclusion equation)) in
                              (match arguments with
                               | [argument] -> let head, slots = Syntax.strip_applications argument in
                                   term_equal head constructor.constant && List.length slots = List.length constructor.fields
                                   && term_equal (List.nth slots index) (Syntax.right_side (conclusion equation))
                               | _ -> false)
                          | _ -> false in
                        if not correct then refuse Problem.FunctionalProjection
                            "the checked source projection does not return this exact constructor field") field.projection) fields;
                representation
            | Tuple ->
                if List.length datatype.constructors <> 1 then
                  refuse Problem.FunctionalRepresentation "a tuple needs exactly one actual constructor";
                Tuple
            | Native_boolean {false_constructor; true_constructor} ->
                if term_equal false_constructor true_constructor then
                  refuse Problem.FunctionalRepresentation "native Boolean polarity must name two distinct actual constructors";
                let select constant = match List.find_opt (fun ((actual : Functional_ir.constructor), _) ->
                    term_equal constant actual.constant) (List.combine datatype.constructors constructors) with
                  | Some (actual, (declaration, _, _)) when actual.fields = [] -> declaration.Functional_ir.constant
                  | _ -> refuse Problem.FunctionalRepresentation "native Boolean polarity must name actual nullary constructors at the selected type" in
                if List.length datatype.constructors <> 2 then
                  refuse Problem.FunctionalRepresentation "a native Boolean needs exactly two actual nullary constructors";
                Native_boolean {false_constructor = select false_constructor; true_constructor = select true_constructor}
            | Native_option {none_constructor; some_constructor} ->
                if term_equal none_constructor some_constructor then
                  refuse Problem.FunctionalRepresentation "a native option must name two distinct actual constructors";
                let select arity constant = match List.find_opt (fun ((actual : Functional_ir.constructor), _) ->
                    term_equal constant actual.constant) (List.combine datatype.constructors constructors) with
                  | Some (actual, (declaration, _, _)) when List.length actual.fields = arity -> declaration.Functional_ir.constant
                  | _ -> refuse Problem.FunctionalRepresentation
                      "a native option must name an actual nullary absent constructor and an actual unary present constructor at the selected type" in
                if List.length datatype.constructors <> 2 then
                  refuse Problem.FunctionalRepresentation "a native option needs exactly two actual constructors";
                Native_option {none_constructor = select 0 none_constructor; some_constructor = select 1 some_constructor}
            | Native_list {nil_constructor; cons_constructor} ->
                let select arity constant = match List.find_opt (fun ((actual : Functional_ir.constructor), _) ->
                    term_equal constant actual.constant) (List.combine datatype.constructors constructors) with
                  | Some (actual, (declaration, _, _)) when List.length actual.fields = arity -> declaration.Functional_ir.constant
                  | _ -> refuse Problem.FunctionalRepresentation "native list constructors do not match the actual datatype" in
                if List.length datatype.constructors <> 2 then
                  refuse Problem.FunctionalRepresentation "a native list needs exactly two actual constructors";
                (* Any other shape is not a native list cons. *)
                (match[@warning "-4"] datatype.ty, List.find_opt (fun (constructor : Functional_ir.constructor) ->
                    term_equal constructor.constant cons_constructor) datatype.constructors with
                 | Type_application (_, [element], _), Some {fields = [head; tail]; _}
                   when type_equal element head && type_equal datatype.ty tail -> ()
                 | _ -> refuse Problem.FunctionalRepresentation
                     "a native list cons must contain the element type and the same recursive list type");
                Native_list {nil_constructor = select 0 nil_constructor; cons_constructor = select 2 cons_constructor}
            | Native_array {constructor} ->
                (match datatype.constructors, constructors with
                 | [actual], [(declaration, _, _)] when term_equal actual.constant constructor ->
                     (* Any other shape is not a native array. *)
                     (match[@warning "-4"] actual.fields with
                      | [Type_application (_, [_], _)] -> ()
                      | _ -> refuse Problem.FunctionalRepresentation "a native array constructor must wrap one list of its entries");
                     Native_array {constructor = declaration.Functional_ir.constant}
                 | _ -> refuse Problem.FunctionalRepresentation
                     "a native array needs exactly one actual constructor, its wrapping constructor")) binding.representation in
        let binding = {binding with representation} in
        let group = match Types.find_opt ty !groups with
          | None -> {ty; binding; constructors; instances = [datatype]}
          | Some previous ->
              if not generic || previous.binding.destination <> binding.destination
                 || not (same_representation previous.binding.representation binding.representation)
                 || not (same_document previous.binding.documentation binding.documentation)
                 || List.length previous.constructors <> List.length constructors
                 || not (List.for_all2 (fun (a, an, ad) (b, bn, bd) ->
                     term_equal a.Functional_ir.constant b.Functional_ir.constant && an = bn && same_document ad bd
                     && List.length a.fields = List.length b.fields && List.for_all2 type_equal a.fields b.fields)
                   previous.constructors constructors) then
                refuse Problem.FunctionalRepresentation "shared datatype instances disagree on their declaration or requested presentation";
              {previous with instances = datatype :: previous.instances} in
        actual := Types.add datatype.ty ty !actual; groups := Types.add ty group !groups) input.datatypes;
    if Types.cardinal !actual <> Types.cardinal source then
      refuse Problem.FunctionalLayout "every used datatype instance needs exactly one representation placement";
    Ok {groups = !groups; actual = !actual; schemes = !schemes}
  with Refused problem -> Error [problem]
let groups layout = List.map snd (Types.bindings layout.groups)
let find layout ty =
  let key = match Types.find_opt ty layout.actual with
    | Some key -> Some key
    | None -> (match ty with Type_application (symbol, _, _) -> Symbols.find_opt symbol layout.schemes | Type_variable _ -> None) in
  Option.bind key (fun key -> Types.find_opt key layout.groups)
