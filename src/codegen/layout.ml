[@@@warning "+4"]

open Graded
open Kernel
module Terms = Map.Make (struct type t = term let compare = term_compare end)
type visibility = Public | Private | Crate
type destination = {file : string; modules : string list; name : string; visibility : visibility}
type rule = {constant : term; name : string option; file : string option; modules : string list option;
             visibility : visibility option; source : Source.range option}
type policy = {default_name : term -> string; constant_name : term -> string; identifier : string -> bool; module_identifier : string -> bool;
               module_name : string -> string; file : string -> bool; reserved : string list; crate_visibility : bool}
type binding = {constant : term; destination : destination}
let visibility_name = function Public -> "public" | Private -> "private" | Crate -> "crate"
let portable_path path =
  not (String.equal path "") && Filename.is_relative path
  && String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '-' | '.' | '/' -> true | _ -> false) path
  && List.for_all (fun part ->
      let base = Internal_error.head (String.split_on_char '.' (String.uppercase_ascii part)) in
      part <> "" && part <> "." && part <> ".." && not (String.ends_with ~suffix:"." part)
      && not (List.mem base ["CON"; "PRN"; "AUX"; "NUL"; "COM1"; "COM2"; "COM3"; "COM4"; "COM5";
        "COM6"; "COM7"; "COM8"; "COM9"; "LPT1"; "LPT2"; "LPT3"; "LPT4"; "LPT5"; "LPT6"; "LPT7"; "LPT8"; "LPT9"]))
      (String.split_on_char '/' path)
(* A subscript or superscript digit, as in [f₁] or [x²], is the digit itself. *)
let script_digit code =
  if code >= 0x2080 && code <= 0x2089 then Some (code - 0x2080)
  else if code = 0x2070 then Some 0
  else if code = 0xB9 then Some 1
  else if code = 0xB2 || code = 0xB3 then Some (code - 0xB0)
  else if code >= 0x2074 && code <= 0x2079 then Some (code - 0x2070)
  else None
(* Any other character outside the name alphabet becomes one separating
   underscore, and separators never double, so that a name is snake case for
   both target compilers. A capital starts a word only after a lower-case
   letter or a digit of the source, so a run of capitals such as [EQ] stays
   one word. *)
let snake_case text =
  let buffer = Buffer.create (String.length text) in
  let previous () = let length = Buffer.length buffer in
    if length = 0 then None else Some (Buffer.nth buffer (length - 1)) in
  let separate () = if previous () <> Some '_' then Buffer.add_char buffer '_' in
  let rec go index after_lower =
    if index < String.length text then begin
      let decoded = String.get_utf_8_uchar text index in
      let code = Uchar.to_int (Uchar.utf_decode_uchar decoded) in
      let after_lower = match Char.unsafe_chr (if code < 128 then code else 0) with
        | 'A' .. 'Z' as c ->
            if after_lower then Buffer.add_char buffer '_';
            Buffer.add_char buffer (Char.lowercase_ascii c); false
        | 'a' .. 'z' | '0' .. '9' as c -> Buffer.add_char buffer c; true
        | '_' -> separate (); false
        | _ -> match script_digit code with
          | Some digit -> Buffer.add_char buffer (Char.chr (Char.code '0' + digit)); true
          | None -> separate (); false in
      go (index + Uchar.utf_decode_length decoded) after_lower
    end in
  go 0 false;
  let text = Buffer.contents buffer in
  (* A name written wholly outside the alphabet, such as [∅], keeps no
     letter or digit, and a lone separator is no identifier. *)
  if String.for_all (Char.equal '_') text then "value" else
  match text.[0] with '0' .. '9' -> "value_" ^ text | _ -> text
let numbered name index =
  let upper_camel = name <> "" && Char.uppercase_ascii name.[0] = name.[0] && Char.lowercase_ascii name.[0] <> name.[0]
    && not (String.contains name '_') in
  if index = 0 then name
  else if upper_camel || String.ends_with ~suffix:"_" name then name ^ string_of_int index
  else name ^ "_" ^ string_of_int index
let qualified ~separator (destination : destination) = String.concat separator (destination.modules @ [destination.name])
(* A declaration is a constant, or a constant specialised at closed leading
   arguments such as a dictionary prefix, which is named after its constant. *)
let declaration term =
  let head, fixed = Syntax.strip_applications term in
  Syntax.is_constant head && List.for_all (fun argument -> free_variables argument = []) fixed
let basename term = match fst (Syntax.strip_applications term) with
  | Constant (symbol, _) when declaration term -> Internal_error.head (List.rev (String.split_on_char '.' symbol.name))
  | Variable _ | Constant _ | Application _ | Abstraction _ -> invalid_arg "layout requires a constant declaration"
let destinations bindings =
  let index = List.fold_left (fun index binding ->
      if Terms.mem binding.constant index then index else Terms.add binding.constant binding.destination index)
      Terms.empty bindings in
  fun constant -> Terms.find_opt constant index
let allocate ?control ~policy ~default_file ~rules constants =
  let control = Search_control.resolve control in
  let errors = ref [] in
  let error ?primary message = errors := Problem.make ?primary Problem.Layout message :: !errors in
  (* The type instances of one declaration are named after its most general
     one, so that a generic item shared by its instances keeps the plain
     name: instantiation never shrinks a type, and one that identifies type
     variables keeps fewer of them. *)
  let constants =
    let rec measure (size, variables) = function
      | Type_variable _ as variable -> size + 1, Syntax.destruct_type_variable variable :: variables
      | Type_application (_, arguments, _) -> List.fold_left measure (size + 1, variables) arguments in
    let generality constant =
      let size, variables = measure (0, []) (type_of constant) in
      size, - List.length (List.sort_uniq String.compare variables) in
    let sorted = List.sort_uniq term_compare constants in
    let name constant = match fst (Syntax.strip_applications constant) with
      | Constant (symbol, _) -> symbol.name | Variable _ | Application _ | Abstraction _ -> "" in
    let groups = Hashtbl.create 64 in
    List.iter (fun constant -> Hashtbl.replace groups (name constant)
        (constant :: Option.value ~default:[] (Hashtbl.find_opt groups (name constant)))) sorted;
    List.concat_map (fun constant -> match Hashtbl.find_opt groups (name constant) with
        | None -> []
        | Some members ->
            Hashtbl.remove groups (name constant);
            List.stable_sort (fun first last -> compare (generality first) (generality last)) (List.rev members)) sorted in
  let members = List.fold_left (fun known constant -> Terms.add constant () known) Terms.empty constants in
  let rules = List.sort (fun (a : rule) b -> term_compare a.constant b.constant) rules in
  let previous = ref None in
  List.iter (fun (rule : rule) ->
      Search_control.step control;
      if Option.fold ~none:false ~some:(term_equal rule.constant) !previous then
        error ?primary:rule.source "more than one layout rule addresses the same typed declaration";
      previous := Some rule.constant;
      if not (Terms.mem rule.constant members) then
        error ?primary:rule.source "layout rule addresses a declaration outside this generated API") rules;
  let rules = List.fold_left (fun known (rule : rule) -> Terms.add rule.constant rule known) Terms.empty rules in
  let occupied = Hashtbl.create 64 in
  let reserved name = List.mem name policy.reserved in
  let location (destination : destination) = destination.file, destination.modules, destination.name in
  let proposals = List.map (fun constant ->
      Search_control.step control;
      let rule = Terms.find_opt constant rules in
      if not (declaration constant) then error "layout requires a constant declaration";
      let get project fallback = Option.value (Option.bind rule project) ~default:fallback in
      let default_name = if declaration constant then policy.default_name constant else "value" in
      let name = get (fun rule -> rule.name) default_name in
      let explicit = Option.is_some (Option.bind rule (fun rule -> rule.name)) in
      let name = if explicit || not (reserved name) then name else name ^ "_" in
      let destination = {name; file = get (fun rule -> rule.file) default_file;
        modules = get (fun rule -> rule.modules) []; visibility = get (fun rule -> rule.visibility) Public} in
      let primary = Option.bind rule (fun rule -> rule.source) in
      if String.length name > 200 || List.length destination.modules > 64
         || String.length destination.file > 1024 then
        error ?primary "target name, module nesting or source path exceeds the layout limit";
      if not (policy.identifier name) || reserved name then error ?primary ("invalid or reserved target value name " ^ name);
      List.iter (fun name -> if not (policy.module_identifier name) || reserved name then
          error ?primary ("invalid or reserved target module name " ^ name)) destination.modules;
      if not (portable_path destination.file && policy.file destination.file) then
        error ?primary ("invalid target source path " ^ destination.file);
      if destination.visibility = Crate && not policy.crate_visibility then
        error ?primary "this backend does not support crate visibility";
      if explicit then begin
        if Hashtbl.mem occupied (location destination) then error ?primary ("duplicate explicit target name " ^ name);
        Hashtbl.replace occupied (location destination) ()
      end;
      constant, destination, explicit) constants in
  let bindings = List.map (fun (constant, (destination : destination), explicit) ->
      let destination = if explicit then destination else
        let rec free suffix =
          Search_control.step control;
          let candidate = if suffix = 0 then destination else {destination with name = numbered destination.name suffix} in
          if reserved candidate.name || Hashtbl.mem occupied (location candidate) then free (suffix + 1) else candidate in
        free 0 in
      Hashtbl.replace occupied (location destination) ();
      {constant; destination}) proposals in
  (* A module and a value cannot accidentally acquire the same spelling in
     one scope, even for a backend with separate native namespaces. *)
  List.iter (fun binding ->
      let rec parents prefix = function
        | [] -> ()
        | name :: rest ->
            Search_control.step control;
            if Hashtbl.mem occupied (binding.destination.file, prefix, name) then
              error ("target module conflicts with a generated value: " ^ name);
            parents (prefix @ [name]) rest in
      parents [] binding.destination.modules) bindings;
  if List.is_empty !errors then Ok bindings else Error (List.rev !errors)
