open Typedtree

module Strings = Set.Make (String)

type origin = { scope : string; target : string }

let internal target = { scope = "internal"; target }
let append o field = { o with target = o.target ^ "." ^ field }

let escaped s =
  String.concat "" (List.map (function
    | '\t' -> "\\t" | '\r' -> "\\r" | '\n' -> "\\n" | '\\' -> "\\\\"
    | c -> String.make 1 c) (List.of_seq (String.to_seq s)))

let collect units info digest =
  let unit_name = info.Cmt_format.cmt_modname in
  let rows = ref Strings.empty and aliases = ref Ident.Map.empty in
  let consumer = ref unit_name in
  let rec path = function
    | Path.Pident id ->
        let name = Ident.name id in
        if Ident.is_predef id then {scope = "predefined"; target = name}
        else if Ident.persistent id then
          {scope = (if Strings.mem name units then "internal" else "external"); target = name}
        else Option.value (Ident.Map.find_opt id !aliases) ~default:(internal name)
    | Pdot (p, field) -> append (path p) field
    | Papply (f, x) ->
        let origin = path f in
        {origin with target = origin.target ^ "(" ^ (path x).target ^ ")"}
    | Pextra_ty (p, _) -> path p
  in
  let add ?(primitive = "") loc kind spelling origin =
    let p = loc.Location.loc_start in
    let obligation = match origin.scope, kind, primitive with
      | ("external" | "parameter"), "value", "" -> "value:" ^ origin.target
      | _, ("value" | "primitive-declaration" | "primitive-coercion"), prim when prim <> "" -> "primitive:" ^ prim
      | ("external" | "parameter"), "functor-application", _ -> "functor:" ^ origin.target
      | ("external" | "parameter"), "module", _ -> "module:" ^ origin.target
      | _ -> "" in
    let fields = [unit_name; Digest.BLAKE128.to_hex digest; !consumer; p.pos_fname;
      string_of_int p.pos_lnum; string_of_int (p.pos_cnum - p.pos_bol); kind;
      origin.scope; origin.target; spelling; primitive; obligation] in
    rows := Strings.add (String.concat "\t" (List.map escaped fields)) !rows
  in
  let use ?primitive loc kind p = add ?primitive loc kind (Path.name p) (path p) in
  let rec module_origin m = match m.mod_desc with
    | Tmod_ident (p, _) -> Some (path p)
    | Tmod_constraint (m, _, _, _) -> module_origin m
    | Tmod_apply (f, _, _) -> module_origin f
    | Tmod_apply_unit f -> module_origin f
    | _ -> None
  in
  let applied m f =
    Option.iter (fun o -> add m.mod_loc "functor-application" o.target o) (module_origin f)
  in
  let record_value loc p desc =
    let prim = match desc.Types.val_kind with Val_prim prim -> prim.prim_name | _ -> "" in
    match p with
    | Path.Pident id when not (Ident.persistent id || Ident.is_predef id) && prim = "" -> ()
    | _ -> use ~primitive:prim loc "value" p
  in
  let constructor loc desc =
    match desc.Data_types.cstr_tag with
    | Cstr_extension (p, _) -> use loc "extension" p
    | _ ->
        let owner = path (Data_types.cstr_res_type_path desc) in
        if owner.scope <> "internal" then
          add loc "constructor" desc.cstr_name (append owner desc.cstr_name)
  in
  let field loc desc =
    let owner = path (Data_types.lbl_res_type_path desc) in
    if owner.scope <> "internal" then add loc "field" desc.lbl_name (append owner desc.lbl_name)
  in
  let base = Tast_iterator.default_iterator in
  let with_consumer locname f =
    let before = !consumer in
    consumer := before ^ "." ^ locname;
    Fun.protect ~finally:(fun () -> consumer := before) f
  in
  let iterator = {base with
    value_binding = (fun self b -> match b.vb_pat.pat_desc with
      | Tpat_var (_, name, _) -> with_consumer name.txt (fun () -> base.value_binding self b)
      | _ -> base.value_binding self b);
    module_binding = (fun self b ->
      let name = Option.value b.mb_name.txt ~default:"_" in
      Option.iter (fun id ->
        let origin = Option.value (module_origin b.mb_expr) ~default:(internal (!consumer ^ "." ^ name)) in
        aliases := Ident.Map.add id origin !aliases) b.mb_id;
      with_consumer name (fun () -> base.module_binding self b));
    module_expr = (fun self m ->
      begin match m.mod_desc with
      | Tmod_ident (p, _) -> use m.mod_loc "module" p
      | Tmod_apply (f, _, _) | Tmod_apply_unit f -> applied m f
      | Tmod_functor (Named (Some id, _, _), _) ->
          aliases := Ident.Map.add id {scope = "parameter"; target = !consumer ^ "." ^ Ident.name id} !aliases
      | _ -> ()
      end;
      base.module_expr self m);
    module_type = (fun self m ->
      begin match m.mty_desc with
      | Tmty_ident (p, _) -> use m.mty_loc "module-type" p
      | Tmty_alias (p, _) -> use m.mty_loc "module" p
      | _ -> ()
      end;
      base.module_type self m);
    expr = (fun self e ->
      begin match e.exp_desc with
      | Texp_ident (p, _, desc) -> record_value e.exp_loc p desc
      | Texp_construct (_, desc, _) -> constructor e.exp_loc desc
      | Texp_extension_constructor (_, p) -> use e.exp_loc "extension" p
      | Texp_field (_, name, desc) | Texp_setfield (_, name, desc, _) -> field name.Location.loc desc
      | Texp_record {fields; _} -> Array.iter (fun (desc, entry) -> match entry with
          | Overridden (name, _) -> field name.Location.loc desc | Kept _ -> ()) fields
      | Texp_new (p, _, _) -> use e.exp_loc "class" p
      | _ -> ()
      end;
      base.expr self e);
    pat = (fun (type k) self (p : k general_pattern) ->
      begin match p.pat_desc with
      | Tpat_construct (_, desc, _, _) -> constructor p.pat_loc desc
      | Tpat_record (fields, _) -> List.iter (fun (name, desc, _) -> field name.Location.loc desc) fields
      | _ -> ()
      end;
      base.pat self p);
    typ = (fun self t ->
      begin match t.ctyp_desc with
      | Ttyp_constr (p, _, _) | Ttyp_class (p, _, _) -> use t.ctyp_loc "type" p
      | _ -> ()
      end;
      base.typ self t);
    module_coercion = (fun self c ->
      begin match c with
      | Tcoerce_primitive pc ->
          add ~primitive:pc.pc_desc.prim_name pc.pc_loc "primitive-coercion" pc.pc_desc.prim_name
            {scope = "external"; target = pc.pc_desc.prim_name}
      | _ -> ()
      end;
      base.module_coercion self c);
    binding_op = (fun self op ->
      record_value op.bop_loc op.bop_op_path op.bop_op_val;
      base.binding_op self op);
    extension_constructor = (fun self c ->
      begin match c.ext_kind with Text_rebind (p, name) -> use name.loc "extension" p | _ -> () end;
      base.extension_constructor self c);
    open_description = (fun self d ->
      use d.open_loc "module" (fst d.open_expr);
      base.open_description self d);
    package_type = (fun self t ->
      use t.tpt_txt.loc "module-type" t.tpt_path;
      base.package_type self t);
    value_description = (fun self v ->
      begin match v.val_val.val_kind with
      | Val_prim prim ->
          add ~primitive:prim.prim_name v.val_loc "primitive-declaration" v.val_name.txt
            {scope = "external"; target = prim.prim_name}
      | _ -> ()
      end;
      base.value_description self v)
  } in
  begin match info.cmt_annots with
  | Implementation s -> iterator.structure iterator s
  | Interface s -> iterator.signature iterator s
  | _ -> failwith ("expected a full annotation of " ^ unit_name)
  end;
  !rows

let print inputs =
  let units = List.fold_left (fun acc (info, _) ->
    Strings.add info.Cmt_format.cmt_modname acc) Strings.empty inputs in
  let rows = List.fold_left (fun acc (info, digest) ->
    Strings.union acc (collect units info digest)) Strings.empty inputs in
  print_endline "unit\tsource_blake128\tconsumer\tfile\tline\tcolumn\tkind\tscope\toperation\tresolved_use\tprimitive\tobligation";
  Strings.iter print_endline rows
