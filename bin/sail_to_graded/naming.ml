(* The reserved words of the Graded surface language, as listed by
   src/language/keywords.ml. The translator is built apart from Graded, so
   the list is copied, and tests/sail/test_sail_tables.ml checks the copy
   against the prover's. *)
let keywords =
  [ "lemma"; "theorem"; "proposition"; "corollary"; "example"; "lemmas"; "notepad"; "bundle"; "include";
    "data"; "codata"; "native_mapping"; "structure"; "type"; "def"; "fun"; "cofun";
    "pattern"; "alias"; "inductive"; "coinductive"; "notation"; "syntax"; "declare"; "specification";
    "quotient"; "hide"; "derivation"; "deriving"; "class"; "instance"; "locale"; "context";
    "interpretation"; "sublocale"; "section"; "subsection"; "subsubsection"; "import"; "open";
    "namespace"; "end"; "ML"; "method"; "let"; "fix"; "assume"; "presume"; "have"; "show"; "apply";
    "qed"; "note"; "from"; "then"; "with"; "hence"; "thus"; "obtain"; "consider"; "define"; "case";
    "next"; "also"; "finally"; "moreover"; "ultimately"; "theory"; "where"; "by"; "at"; "grade";
    "fixes"; "assumes"; "shows"; "obtains"; "and"; "if"; "for"; "proof"; "using"; "via";
    "satisfying"; "termination"; "productivity"; "else"; "of"; "in" ]

let reserved word = List.mem word keywords

(* The names of the generated definitions, accessors and lenses, which no
   local variable may take, so that none is hidden where it is used. *)
let globals : (string, unit) Hashtbl.t = Hashtbl.create 4096
let occupied = Hashtbl.create 4096

let fresh_generated base =
  let rec allocate index =
    let name = if index = 0 then base else base ^ "_" ^ string_of_int index in
    if Hashtbl.mem occupied name then allocate (index + 1)
    else (Hashtbl.add occupied name (); name) in
  allocate 0

let declare_global name = Hashtbl.replace globals name ()

(* The names of the library's declarations that a generated theory sees,
   which no generated definition may take, so that none hides them. *)
let library_terms : (string, unit) Hashtbl.t = Hashtbl.create 128

let global name = Hashtbl.mem globals name

(* Curated names, from the built-in entries below and from tables given on
   the command line. A later entry for the same Sail name replaces an
   earlier one. *)
let table : (string, string) Hashtbl.t = Hashtbl.create 4096

(* Multi-word ASL names written without separators, and names whose words
   would read badly, as approved for the readability sample. *)
let built_in =
  [ ("setflags", "set_flags"); ("sub_op", "subtract"); ("datasize", "data_size");
    ("ThisInstrAddr", "this_instruction_address"); ("ThisInstr", "this_instruction");
    ("exception", "error") ]

let () = List.iter (fun (sail, graded) -> Hashtbl.replace table sail graded) built_in

(* The names planned over the whole model, so that a slice of it is named
   as the whole is: the Sail names that keep their [AArch64_] prefix, since
   another name has the rest; the Sail names that share a Graded name with
   another of the same kind, types and terms apart; and the constructors whose names
   another constructor has, which their type's name precedes, by type. *)
let keeps_prefix : (string, unit) Hashtbl.t = Hashtbl.create 64

let shared_types : (string, string) Hashtbl.t = Hashtbl.create 64

let shared_terms : (string, string) Hashtbl.t = Hashtbl.create 64

let qualified : (string, string) Hashtbl.t = Hashtbl.create 256

(* The functions [undefined_R] that Sail generates for the records [R],
   with their records. *)
let record_unknowns : (string, string) Hashtbl.t = Hashtbl.create 256

(* The accessors assigned by the model-wide name plan, keyed [Record.Field]. *)
let planned_fields : (string, string) Hashtbl.t = Hashtbl.create 1024

exception Unnamed of string

let unnamed fmt = Printf.ksprintf (fun reason -> raise (Unnamed reason)) fmt

let refuse_shared sail graded =
  unnamed "the Sail names %s share the Graded name %s: add a curated entry" sail graded

(* Keep this ASCII identifier syntax in step with Graded's lexer. *)
let simple_identifier name =
  let start = function 'a'..'z' | 'A'..'Z' | '_' -> true | _ -> false in
  let rest = function '0'..'9' | '\'' -> true | c -> start c in
  name <> "" && start name.[0] && String.for_all rest name && not (reserved name)

let load_table path =
  let channel = open_in path in
  Fun.protect ~finally:(fun () -> close_in channel) (fun () ->
    let rec read line_number =
      match input_line channel with
      | line ->
          (match String.split_on_char '\t' line with
           | sail :: graded :: _ when sail <> "" && sail.[0] <> '#' && graded <> "" ->
               if not (simple_identifier graded) then
                 failwith (Printf.sprintf "%s:%d: %s is not a simple Graded identifier" path line_number graded);
               Hashtbl.replace table sail graded
           | _ -> ());
          read (line_number + 1)
      | exception End_of_file -> () in
    read 1)

(* The expansions of the abbreviations in the names of Arm's encodings
   and instruction classes ([imm] is [immediate], [add_sub] is
   [add_subtract]), and the class words that an encoding's name repeats
   ([addsub]), which expand to nothing. *)
let expansions : (string, string list) Hashtbl.t = Hashtbl.create 256

let load_words path =
  let channel = open_in path in
  Fun.protect ~finally:(fun () -> close_in channel) (fun () ->
    let rec read () =
      match input_line channel with
      | line ->
          (match String.split_on_char '\t' line with
           | abbreviation :: rest when abbreviation <> "" && abbreviation.[0] <> '#' ->
               let expansion = match rest with words :: _ -> words | [] -> "" in
               Hashtbl.replace expansions abbreviation (List.filter (( <> ) "") (String.split_on_char '_' expansion))
           | _ -> ());
          read ()
      | exception End_of_file -> () in
    read ())

(* The units of an encoding's or class's name: its words, with the longest
   run that the table abbreviates as one unit ([add_sub]). *)
let units name =
  let words = List.filter (( <> ) "") (String.split_on_char '_' (String.lowercase_ascii name)) in
  let rec go = function
    | [] -> []
    | words ->
        let rec longest n =
          if n = 0 then None
          else
            let run = String.concat "_" (List.filteri (fun i _ -> i < n) words) in
            if n > 1 && Hashtbl.mem expansions run then Some (run, n) else longest (n - 1) in
        (match longest (List.length words) with
         | Some (run, n) -> run :: go (List.filteri (fun i _ -> i >= n) words)
         | None -> List.hd words :: go (List.tl words)) in
  go words

let expand unit = match Hashtbl.find_opt expansions unit with Some words -> words | None -> [unit]

(* The functions of Arm's AArch64 instructions: a decoder
   [decode_ENC_aarch64_instrs_CLASS] of the encoding [ENC], and the
   execution [execute_aarch64_instrs_CLASS] of the instruction class
   [CLASS] that its decoders share. *)
let instruction_marker = "_aarch64_instrs_"

let decoder name =
  let prefix = "decode_" in
  if not (String.starts_with ~prefix name) then None
  else
    let rest = String.sub name (String.length prefix) (String.length name - String.length prefix) in
    let n = String.length instruction_marker in
    let rec find i =
      if i + n > String.length rest then None
      else if String.sub rest i n = instruction_marker then
        Some (String.sub rest 0 i, String.sub rest (i + n) (String.length rest - i - n))
      else find (i + 1) in
    find 0

let execution name =
  let prefix = "execute" ^ instruction_marker in
  if String.starts_with ~prefix name then Some (String.sub name (String.length prefix) (String.length name - String.length prefix))
  else None

let rec last n list = if List.length list <= n then list else last n (List.tl list)

(* The names the instruction functions are given, planned over the whole
   model. *)
let instruction_names : (string, (string, string) result) Hashtbl.t = Hashtbl.create 8192

(* An execution is named after the shortest end of its class's name that
   no other class's name ends with ([integer_ins_ext_insert_movewide] is
   [execute_move_wide]). A decoder is named after its encoding's mnemonic
   and the expansions of the encoding's other words ([add_addsub_imm] is
   [decode_add_immediate], [movk] is [decode_movk]); decoders that this
   names alike are told apart by the shortest end of their classes' names
   that differs ([decode_ldr_immediate_post_index]). *)
let plan_instructions terms =
  Hashtbl.reset instruction_names;
  let distinct ends name_units =
    let shared k units = List.exists (fun other -> other != units && last k other = last k units) ends in
    let rec shortest k = if k > List.length name_units then None else if shared k name_units then shortest (k + 1) else Some (last k name_units) in
    shortest 1 in
  let executions = List.filter_map (fun sail -> Option.map (fun c -> (sail, units c)) (execution sail)) terms in
  let classes = List.map snd executions in
  List.iter (fun (sail, units) ->
    match distinct classes units with
    | Some ending -> Hashtbl.replace instruction_names sail (Ok (String.concat "_" ("execute" :: List.concat_map expand ending)))
    | None -> Hashtbl.replace instruction_names sail (Error "its class's name ends another's")) executions;
  let decoders =
    List.filter_map (fun sail ->
      Option.map (fun (encoding, cls) ->
        let mnemonic, others = match String.split_on_char '_' (String.lowercase_ascii encoding) with m :: rest -> (m, rest) | [] -> ("", []) in
        (sail, String.concat "_" ("decode" :: mnemonic :: List.concat_map expand (units (String.concat "_" others))), units cls))
        (decoder sail)) terms in
  let by_base = Hashtbl.create 4096 in
  List.iter (fun (_, base, units) -> Hashtbl.replace by_base base (units :: Option.value ~default:[] (Hashtbl.find_opt by_base base))) decoders;
  List.iter (fun (sail, base, units) ->
    match Hashtbl.find by_base base with
    | [_] -> Hashtbl.replace instruction_names sail (Ok base)
    | group ->
        (match distinct group units with
         | Some ending -> Hashtbl.replace instruction_names sail (Ok (String.concat "_" (base :: List.concat_map expand ending)))
         | None -> Hashtbl.replace instruction_names sail (Error ("another decoder of the class is named " ^ base)))) decoders

type character = Upper | Lower | Digit | Other

let classify c =
  if c >= 'A' && c <= 'Z' then Upper
  else if c >= 'a' && c <= 'z' then Lower
  else if c >= '0' && c <= '9' then Digit
  else Other

(* Names that Arm writes in mixed case but that are one word, so that the
   case changes inside them are not word breaks. *)
let acronyms = ["AArch64"; "AArch32"; "SError"]

let starts_with_at name i prefix =
  let n = String.length prefix in
  i + n <= String.length name && String.sub name i n = prefix

(* Words break at underscores, before an upper-case letter that follows a
   lower-case letter or digit, and before the last upper-case letter of a
   run that a lower-case letter follows: [CP15RTTrap] is [CP15], [RT],
   [Trap]. Digits stay with the letters before them, and an acronym is a
   word of its own: [ELUsingAArch32] is [EL], [Using], [AArch32]. A [v]
   between a letter and a digit starts a version: [PMUv3p5] is [PMU],
   [v3p5]. *)
let words name =
  let length = String.length name in
  let current = Buffer.create 16 in
  let found = ref [] in
  let flush () =
    if Buffer.length current > 0 then begin
      found := String.lowercase_ascii (Buffer.contents current) :: !found;
      Buffer.clear current
    end in
  (* A version [vN] after an upper-case letter, or [vNpM] after any
     letter: [GICv3], [Debugv8p9], but not [rev16]. *)
  let version j =
    let digit k = k < length && classify name.[k] = Digit in
    let rec point k = if digit k then point (k + 1) else k < length && name.[k] = 'p' && digit (k + 1) in
    j > 0 && j < length && name.[j] = 'v' && digit (j + 1)
    && (classify name.[j - 1] = Upper || (classify name.[j - 1] = Lower && point (j + 1))) in
  let rec scan i =
    if i < length then
      match List.find_opt (starts_with_at name i) acronyms with
      | Some acronym when i = 0 || classify name.[i - 1] <> Upper || Buffer.length current = 0 ->
          flush ();
          Buffer.add_string current acronym;
          flush ();
          scan (i + String.length acronym)
      | _ ->
          let c = name.[i] in
          let before = if i > 0 then classify name.[i - 1] else Other in
          let after = if i + 1 < length && not (version (i + 1)) then classify name.[i + 1] else Other in
          (match classify c with
           | Other -> flush ()
           | Lower when version i -> flush (); Buffer.add_char current c
           | Upper when before = Lower -> flush (); Buffer.add_char current c
           | Upper when before = Digit && after = Lower -> flush (); Buffer.add_char current c
           | Upper when before = Upper && after = Lower -> flush (); Buffer.add_char current c
           | _ -> Buffer.add_char current c);
          scan (i + 1) in
  scan 0;
  flush ();
  List.rev !found

let drop_prefix prefix name =
  let n = String.length prefix in
  if String.length name > n && String.sub name 0 n = prefix then String.sub name n (String.length name - n)
  else name

let snake name = String.concat "_" (words name)

let checked name =
  if reserved name then unnamed "the name %s is a Graded keyword: add a curated entry for it" name;
  name

let curated name default =
  match Hashtbl.find_opt table name with Some graded -> graded | None -> checked (default name)

let width_instance_names = Hashtbl.create 32

let name_width_instances families =
  List.iter (fun (original, instances) ->
    let recursion_prefix = "#rec#" in
    let stem, prefix =
      if String.starts_with ~prefix:recursion_prefix original then
        String.sub original (String.length recursion_prefix)
          (String.length original - String.length recursion_prefix), "rec_"
      else original, "" in
    match Hashtbl.find_opt table stem with
    | None -> ()
    | Some name ->
        List.iter (fun instance ->
          let suffix = String.sub instance (String.length original)
            (String.length instance - String.length original) in
          Hashtbl.replace width_instance_names instance (prefix ^ name ^ suffix)) instances) families

(* The architecture features, by Arm name without [FEAT_], with their
   Graded names, as the configuration theories name them. A feature's
   register and constructor are named from this table alone, so that they
   always agree with the configuration. *)
let features : (string, string) Hashtbl.t = Hashtbl.create 512

let load_features path =
  let channel = open_in path in
  Fun.protect ~finally:(fun () -> close_in channel) (fun () ->
    let rec read () =
      match input_line channel with
      | line ->
          (match String.split_on_char '\t' line with
           | arm :: graded :: _ when arm <> "" && graded <> "" -> Hashtbl.replace features (drop_prefix "FEAT_" arm) graded
           | _ -> ());
          read ()
      | exception End_of_file -> () in
    read ())

let features_loaded () = Hashtbl.length features > 0

let is_feature arm = features_loaded () && Hashtbl.mem features (drop_prefix "FEAT_" arm)

let feature arm =
  match Hashtbl.find_opt features (drop_prefix "FEAT_" arm) with
  | Some graded -> graded
  | None -> unnamed "the feature %s is not in the feature table" arm

let ends_with suffix name =
  let n = String.length suffix and m = String.length name in
  m > n && String.sub name (m - n) n = suffix

(* A feature's register [FEAT_X_IMPLEMENTED] holds whether the feature is
   implemented. *)
let feature_register name =
  if features_loaded () && String.starts_with ~prefix:"FEAT_" name && ends_with "_IMPLEMENTED" name then
    let n = String.length name in
    Some ("implements_" ^ feature (String.sub name 0 (n - String.length "_IMPLEMENTED")))
  else None

(* The variants [F__1], [F__2] of a function [F] that Sail makes of ASL's
   overloads, with the suffix each adds to [F]'s name, or why it has none. *)
let overload_suffixes : (string, (string, string) result) Hashtbl.t = Hashtbl.create 256

let overload_base name =
  match String.rindex_opt name '_' with
  | Some i when i >= 2 && name.[i - 1] = '_' && i + 1 < String.length name
                && String.for_all (fun c -> c >= '0' && c <= '9') (String.sub name (i + 1) (String.length name - i - 1)) ->
      Some (String.sub name 0 (i - 1))
  | _ -> None

type signature = { parameters : (string * string) list; result : string }

(* A parameter's name, without the [_in] of a parameter that the body
   copies into a variable of the plain name. *)
let parameter_word name =
  let name = if String.ends_with ~suffix:"_in" name && String.length name > 3 then String.sub name 0 (String.length name - 3) else name in
  snake name

let plan_overloads signatures =
  Hashtbl.reset overload_suffixes;
  (* The first signature of each name. *)
  let signatures_by_name = Hashtbl.create 4096 in
  List.iter (fun (sail, s) ->
    if not (Hashtbl.mem signatures_by_name sail) then Hashtbl.add signatures_by_name sail s) signatures;
  let signature = Hashtbl.find_opt signatures_by_name in
  let families = Hashtbl.create 64 in
  List.iter (fun (sail, _) ->
    match overload_base sail with
    | Some base -> Hashtbl.replace families base (sail :: Option.value ~default:[] (Hashtbl.find_opt families base))
    | None -> ()) signatures;
  Hashtbl.iter (fun base variants ->
    let variants = List.sort compare variants in
    match (signature base, variants) with
    | None, [only] -> Hashtbl.replace overload_suffixes only (Ok "")
    | reference, _ ->
        let reference, others =
          match reference with
          | Some signature -> (signature, variants)
          | None -> (Option.get (signature (List.hd variants)), List.tl variants) in
        (* A variant with a curated name is named by it alone. *)
        let others = List.filter (fun sail -> not (Hashtbl.mem table sail)) others in
        (match signature base with None -> Hashtbl.replace overload_suffixes (List.hd variants) (Ok "") | Some _ -> ());
        let names s = List.map (fun (name, _) -> parameter_word name) s.parameters in
        let own sail =
          let s = Option.get (signature sail) in
          let extra = List.filter (fun n -> not (List.mem n (names reference))) (names s)
          and missing = List.filter (fun n -> not (List.mem n (names s))) (names reference) in
          match (extra, missing) with
          | _ :: _, [] -> "_with_" ^ String.concat "_and_" extra
          | [], _ :: _ -> "_without_" ^ String.concat "_and_" missing
          | _ ->
              let types = List.filter_map (fun (name, typ) -> if List.mem (parameter_word name) extra then Some typ else None) s.parameters in
              "_" ^ String.concat "_" (if types = [] then [s.result] else types) in
        let first = List.map (fun sail -> (sail, own sail)) others in
        let clash suffix = suffix = "" || List.length (List.filter (fun (_, x) -> x = suffix) first) > 1 in
        (* Variants that the rule names alike are told apart by their
           results' types when those differ from the reference's. *)
        let second =
          List.map (fun (sail, suffix) ->
            let s = Option.get (signature sail) in
            if clash suffix && s.result <> reference.result then (sail, "_" ^ s.result) else (sail, suffix)) first in
        List.iter (fun (sail, suffix) ->
          let alike = List.filter (fun (other, x) -> x = suffix && other <> sail) second in
          Hashtbl.replace overload_suffixes sail
            (if alike = [] then Ok suffix
             else Error ("its overload " ^ String.concat " and " (List.map fst alike) ^ " would have the same name"))) second)
    families

let type_name name =
  let graded = curated name snake in
  match Hashtbl.find_opt shared_types name with
  | Some sharing -> refuse_shared sharing graded
  | None -> graded

let rec definition name =
  let graded = match feature_register name with
  | Some graded -> graded
  | None ->
  match (overload_base name, Hashtbl.find_opt overload_suffixes name) with
  | Some base, Some (Ok suffix) when not (Hashtbl.mem table name) -> definition base ^ suffix
  | _, Some (Error reason) when not (Hashtbl.mem table name) -> unnamed "the overload %s has no name of its own: %s" name reason
  | _ ->
      curated name (fun name ->
        let mechanical () =
          match Hashtbl.find_opt width_instance_names name with
          | Some graded -> graded
          | None ->
          match Hashtbl.find_opt instruction_names name with
          | Some (Ok graded) -> graded
          | Some (Error reason) -> unnamed "the instruction function %s has no name of its own: %s" name reason
          | None ->
              match Hashtbl.find_opt record_unknowns name with
              | Some record -> "undefined_" ^ type_name record
              | None -> snake (if Hashtbl.mem keeps_prefix name then name else drop_prefix "AArch64_" name) in
        mechanical ()) in
  (match Hashtbl.find_opt shared_terms name with
   | Some sharing -> refuse_shared sharing graded
   | None -> ());
  if Hashtbl.mem library_terms graded then
    unnamed "the name %s is the library's, which a generated theory sees: add a curated entry for %s" graded name;
  graded

(* A register's name: its entry keyed [register Name], which names the
   register alone and not a field, local or function of the same Sail name,
   and otherwise as for definitions. *)
let register name =
  match Hashtbl.find_opt table ("register " ^ name) with
  | Some graded -> graded
  | None -> definition name

(* A variable's own name: a single letter in lower case, [matched] for the
   [?] that a pattern may use for the matched value, and otherwise its words. *)
let plain name =
  if name = "?" then "matched" else if String.length name = 1 then String.lowercase_ascii name else snake name

let variable name = curated name plain

(* The library's lower-case names that a pattern reads as constructors,
   which {!plan} records. *)
let reserved_locals : (string, unit) Hashtbl.t = Hashtbl.create 8

let local name =
  match Hashtbl.find_opt table name with
  | Some graded -> graded
  | None ->
      let graded = plain name in
      if reserved graded || Hashtbl.mem reserved_locals graded then graded ^ "_value" else graded

(* A field's own name: its curated entry, keyed [Record.Field] or by the
   field's name alone, or its words. *)
let own_field ~record name =
  match Hashtbl.find_opt table (record ^ "." ^ name) with
  | Some graded -> graded
  | None ->
      (match Hashtbl.find_opt table name with
       | Some graded -> graded
       | None -> if String.length name = 1 then String.lowercase_ascii name else snake name)

let field ~record name =
  match Hashtbl.find_opt planned_fields (record ^ "." ^ name) with
  | Some graded -> graded
  | None ->
      let own = own_field ~record name in
      if reserved own then type_name record ^ "_" ^ own else own

(* UpperCamelCase from the words of a name: each word capitalised, so
   that Arm's capitals read as words ([IRQ] is [Irq], [PCAlignment] is
   [PcAlignment], [NV2DataAbort] is [Nv2DataAbort]), except that a
   mixed-case acronym keeps its spelling ([SError], [AArch64]). *)
let camel name =
  let word w =
    match List.find_opt (fun acronym -> String.lowercase_ascii acronym = w) acronyms with
    | Some acronym -> acronym
    | None -> String.capitalize_ascii w in
  String.concat "" (List.map word (words name))

(* The longest prefix, ending in an underscore, that every sibling has and
   that leaves each of them something after it. *)
let shared_prefix siblings =
  match siblings with
  | [] | [_] -> ""
  | first :: _ ->
      let common = List.fold_left (fun prefix sibling ->
        let n = min (String.length prefix) (String.length sibling) in
        let rec agree i = if i < n && prefix.[i] = sibling.[i] then agree (i + 1) else i in
        String.sub prefix 0 (agree 0)) first siblings in
      (match String.rindex_opt common '_' with
       | Some i when List.for_all (fun sibling -> String.length sibling > i + 1) siblings -> String.sub common 0 (i + 1)
       | _ -> "")

(* The constructors named so far, so that a constructor used in a function
   body gets the name its type declaration gave it. *)
let constructors : (string, string) Hashtbl.t = Hashtbl.create 4096

(* The constructor of a feature or architecture version: its Graded
   name's words, each capitalised, so [pmu_v3p5] gives [PmuV3p5]. *)
let feature_constructor graded =
  String.concat "" (List.map String.capitalize_ascii (String.split_on_char '_' graded))

(* The Graded names of the constructors, so that a comparison with one can
   be recognised in a translated term. *)
let constructor_names : (string, unit) Hashtbl.t = Hashtbl.create 4096

let reset_model () =
  Hashtbl.reset width_instance_names;
  Hashtbl.reset globals;
  Hashtbl.reset occupied;
  Hashtbl.reset constructors;
  Hashtbl.reset constructor_names

let is_constructor graded = Hashtbl.mem constructor_names graded

let is_feature_constructor name =
  features_loaded () && (String.starts_with ~prefix:"FEAT_" name || (name.[0] = 'v' && Hashtbl.mem features name))

(* The data type of each constructor of the model's enumerations and
   unions, which carry their type's stem. *)
let enumerations : (string, string) Hashtbl.t = Hashtbl.create 4096

(* The stem of a data type's constructors: the words of its Graded
   name without a final [type] or [op] ([MoveWideOp] gives [MoveWide],
   [ExtendType] gives [Extend]). *)
let stem owner =
  let graded = match type_name owner with graded -> graded | exception Unnamed _ -> snake owner in
  let words = String.split_on_char '_' graded in
  let words = match List.rev words with ("type" | "op") :: (_ :: _ as rest) -> List.rev rest | _ -> words in
  camel (String.concat "_" words)

(* A constructor's name before collisions are considered: a curated or
   mechanical name for what it stands for, after its siblings' shared
   prefix, preceded by its type's stem ([MoveWideOp_N] is [MoveWideN])
   unless it begins with it. *)
let constructor_base ~siblings name =
  let own () =
    match Hashtbl.find_opt table name with
    | Some graded -> graded
    | None -> camel (drop_prefix (shared_prefix siblings) name) in
  if is_feature_constructor name && not (Hashtbl.mem table name) then feature_constructor (feature name)
  else
    match Hashtbl.find_opt enumerations name with
    | Some owner ->
        let stem = stem owner and own = own () in
        if String.starts_with ~prefix:stem own then own else stem ^ own
    | None -> own ()

(* The constructors with stems that would share a name, which are
   refused. *)
let shared_constructors : (string, string) Hashtbl.t = Hashtbl.create 64

let planned_constructor ~siblings name =
  let base = constructor_base ~siblings name in
  (* The type's Graded name, so that two types that Sail names alike but
     for case precede their constructors differently. *)
  let owner_words owner = camel (match type_name owner with graded -> graded | exception Unnamed _ -> owner) in
  (match Hashtbl.find_opt shared_constructors name with
   | Some sharing -> unnamed "the constructors %s share the Graded name %s" sharing base
   | None -> ());
  match Hashtbl.find_opt qualified name with Some owner -> owner_words owner ^ base | None -> base

let constructor ~siblings name =
  let graded = planned_constructor ~siblings name in
  Hashtbl.replace constructors name graded;
  Hashtbl.replace constructor_names graded ();
  graded

let constructor_of name =
  match Hashtbl.find_opt constructors name with
  | Some graded -> graded
  | None -> constructor ~siblings:[] name

(* The Sail names among [names] that the same Graded name would be given,
   grouped by that name. *)
let collisions name_of names =
  let groups = Hashtbl.create 1024 in
  List.iter (fun sail ->
    match name_of sail with
    | graded -> Hashtbl.replace groups graded (sail :: Option.value ~default:[] (Hashtbl.find_opt groups graded))
    | exception Unnamed _ -> ()) (List.sort_uniq compare names);
  Hashtbl.fold (fun graded sails found -> if List.length sails > 1 then (graded, List.sort compare sails) :: found else found)
    groups []
  |> List.sort compare

let plan ~types ~terms ~registers ~layouts ~signatures ~data ~stemmed ~records ~reserved_constructors ~reserved_names
    ~reserved_locals:locals ~library_names =
  Hashtbl.reset reserved_locals;
  List.iter (fun name -> Hashtbl.replace reserved_locals name ()) locals;
  (* A register is named as {!register} names it, and every other term as
     {!definition} does, in each collision and use below. *)
  let register_set = Hashtbl.create 1024 in
  List.iter (fun name -> Hashtbl.replace register_set name ()) registers;
  let term sail = if Hashtbl.mem register_set sail then register sail else definition sail in
  (* The accessor of a field of a register layout [T_Type] is [t_field], a
     definition of the theory of the types. *)
  let accessors =
    List.concat_map (fun (owner, fields) ->
      match type_name owner with
      | exception Unnamed _ -> []
      | graded ->
          let suffix = "_type" in
          let n = String.length graded - String.length suffix in
          let stem = if n > 0 && String.sub graded n (String.length suffix) = suffix then String.sub graded 0 n else graded in
          List.map (fun field -> ("the accessor of " ^ owner ^ "." ^ field, stem ^ "_" ^ String.concat "_" (words field))) fields)
      layouts in
  let named sail = match List.assoc_opt sail accessors with Some graded -> graded | None -> term sail in
  let named_terms = List.map fst accessors @ terms in
  Hashtbl.reset library_terms;
  List.iter (fun name -> Hashtbl.replace library_terms name ()) library_names;
  plan_instructions (List.sort_uniq compare terms);
  plan_overloads signatures;
  Hashtbl.reset enumerations;
  Hashtbl.reset shared_constructors;
  List.iter (fun (owner, members) -> List.iter (fun member -> Hashtbl.replace enumerations member owner) members)
    (List.filter (fun (owner, _) -> List.mem owner stemmed) data);
  Hashtbl.reset keeps_prefix;
  Hashtbl.reset planned_fields;
  Hashtbl.reset shared_types;
  Hashtbl.reset shared_terms;
  Hashtbl.reset qualified;
  Hashtbl.reset record_unknowns;
  List.iter (fun (record, _) -> Hashtbl.replace record_unknowns ("undefined_" ^ record) record) records;
  let share table groups = List.iter (fun (_, sails) ->
    List.iter (fun sail -> Hashtbl.replace table sail (String.concat " and " sails)) sails) groups in
  share shared_types (collisions type_name types);
  (* A name that only an [AArch64_] prefix tells apart from another keeps
     the prefix. *)
  List.iter (fun (_, sails) ->
    List.iter (fun sail -> if String.starts_with ~prefix:"AArch64_" sail then Hashtbl.replace keeps_prefix sail ()) sails)
    (collisions named named_terms);
  share shared_terms (collisions named named_terms);
  let bases =
    List.concat_map (fun (owner, members) ->
      List.filter_map (fun member ->
        if is_feature_constructor member || (Hashtbl.mem table member && not (Hashtbl.mem enumerations member)) then None
        else Some (owner, member, constructor_base ~siblings:members member)) members) data in
  (* A curated constructor keeps its name, and one that another
     constructor would have makes that one's type preceded. *)
  let curated_constructors =
    List.concat_map (fun (_, members) ->
      List.filter_map (fun member -> if Hashtbl.mem enumerations member then None else Hashtbl.find_opt table member) members) data in
  let count = Hashtbl.create 4096 in
  List.iter (fun base -> Hashtbl.replace count base (1 + Option.value ~default:0 (Hashtbl.find_opt count base)))
    (curated_constructors @ List.map (fun (_, _, base) -> base) bases);
  (* A type with one such constructor has all its constructors so named,
     so that they read alike. *)
  let clashes base =
    Hashtbl.find count base > 1 || List.mem base reserved_constructors || (base <> "" && base.[0] >= '0' && base.[0] <= '9') in
  (* Constructors that carry their type's stem and still clash are
     refused. *)
  List.iter (fun (_, member, base) ->
    if Hashtbl.mem enumerations member && clashes base then
      Hashtbl.replace shared_constructors member
        (String.concat " and " (List.sort compare (List.filter_map (fun (_, m, b) -> if b = base then Some m else None) bases))))
    bases;
  let clashing =
    List.sort_uniq compare (List.filter_map (fun (owner, member, base) ->
      if (not (Hashtbl.mem enumerations member)) && clashes base then Some owner else None) bases) in
  List.iter (fun (owner, member, _) -> if List.mem owner clashing then Hashtbl.replace qualified member owner) bases;
  (* Curated names also need to be unique after all qualification decisions.
     In particular two event constructors can otherwise become the same
     signal, changing the meaning of the translated model. *)
  let final_names = Hashtbl.create 256 in
  List.iter (fun (_, members) -> List.iter (fun member ->
    match planned_constructor ~siblings:members member with
    | exception Unnamed _ -> () (* Already refused by the earlier planner. *)
    | graded ->
        if List.mem graded reserved_constructors then
          failwith (Printf.sprintf "the constructor %s has the reserved Graded name %s" member graded);
        match Hashtbl.find_opt final_names graded with
        | Some other when other <> member ->
            failwith (Printf.sprintf "the constructors %s and %s share the Graded name %s" other member graded)
        | _ -> Hashtbl.replace final_names graded member) members) data;
  List.iter (fun sail ->
    match term sail with
    | exception Unnamed _ -> () (* A separately refused term cannot be emitted. *)
    | graded ->
        (match Hashtbl.find_opt final_names graded with
         | Some constructor when constructor <> sail ->
             failwith (Printf.sprintf "the term %s and constructor %s share the Graded name %s" sail constructor graded)
         | _ -> ())) (List.sort_uniq compare terms);
  (* Reserve both accessors before assigning any qualified name. Prefixing
     a field can still collide with a type or with another field's accessor. *)
  Hashtbl.reset occupied;
  let reserve name = Hashtbl.replace occupied name () in
  let reserve_as naming sail = match naming sail with
    | name -> reserve name
    | exception Unnamed _ -> () in
  List.iter reserve (reserved_names @ reserved_constructors);
  Hashtbl.iter (fun name _ -> reserve name) final_names;
  List.iter (fun (_, name) -> reserve name) accessors;
  List.iter (reserve_as term) terms;
  List.iter (reserve_as type_name) types;
  List.iter (fun (record, _) -> reserve_as (fun r -> "mk_" ^ type_name r) record) records;
  let fields =
    List.concat_map (fun (record, fields) ->
      List.map (fun field -> (record, field, own_field ~record field)) fields) records
    |> List.sort_uniq compare in
  List.iter (fun (record, field, name) ->
    let key = record ^ "." ^ field in
    if Hashtbl.mem table key then
      List.iter (fun spelling -> match Hashtbl.find_opt final_names spelling with
        | Some constructor ->
            failwith (Printf.sprintf "the field %s and constructor %s share the Graded name %s" key constructor spelling)
        | None -> ()) [name; "with_" ^ name]) fields;
  let names = Hashtbl.create 1024 in
  let count name = Option.value ~default:0 (Hashtbl.find_opt names name) in
  let add name = Hashtbl.replace names name (count name + 1) in
  List.iter (fun (_, _, name) -> add name; add ("with_" ^ name)) fields;
  let available name =
    not (reserved name || Hashtbl.mem occupied name || Hashtbl.mem occupied ("with_" ^ name)) in
  let assign record field name =
    reserve name;
    reserve ("with_" ^ name);
    Hashtbl.replace planned_fields (record ^ "." ^ field) name in
  let plain, qualify = List.partition (fun (_, _, name) ->
    count name = 1 && count ("with_" ^ name) = 1 && available name) fields in
  List.iter (fun (record, field, name) -> assign record field name) plain;
  let rec fresh stem index =
    let name = match index with
      | 0 -> stem
      | 1 -> stem ^ "_field"
      | n -> stem ^ "_field_" ^ string_of_int n in
    if available name then name else fresh stem (index + 1) in
  List.iter (fun (record, field, name) ->
    match type_name record with
    | owner -> assign record field (fresh (owner ^ "_" ^ name) 0)
    | exception Unnamed _ -> ()) qualify
