let read path = In_channel.with_open_bin path In_channel.input_all
let write path text = Out_channel.with_open_bin path (fun out -> output_string out text)

let contains text fragment =
  let n = String.length fragment in
  let rec seek i = i + n <= String.length text && (String.sub text i n = fragment || seek (i + 1)) in
  seek 0

let position text fragment =
  let n = String.length fragment in
  let rec seek i =
    if i + n > String.length text then None
    else if String.sub text i n = fragment then Some i
    else seek (i + 1) in
  seek 0

let rec remove path =
  if Sys.is_directory path then begin
    Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path);
    Sys.rmdir path
  end else Sys.remove path

let () =
  if Array.length Sys.argv <> 4 then failwith "expected the plugin, binding table and prelude";
  let absolute path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
  let plugin = absolute Sys.argv.(1) and library = absolute Sys.argv.(2) and prelude = absolute Sys.argv.(3) in
  let dir = Filename.temp_dir "graded-intrinsic-override" "" in
  Fun.protect ~finally:(fun () -> remove dir) (fun () ->
    let file name = Filename.concat dir name in
    let source = file "model.sail" and support = file "prelude.sail" and output = file "output" and log = file "sail.log" in
    let features = file "features.tsv" in
    write features "FEAT_RAS\tras\tarmv8p0\tboth\n";
    let lines = String.split_on_char '\n' (read prelude) in
    write support (String.concat "\n" (List.filter (fun line ->
      line <> "$include <reverse_endianness.sail>" && not (String.starts_with ~prefix:"val UInt =" line) && not (String.starts_with ~prefix:"val Zeros =" line)) lines));
    let run ?slice ?(options = []) ?(library = library) text =
      write source text;
      let args = ["--no-memo-z3"; "--plugin"; plugin; "--graded"; "--graded-allow-partial"; "--graded-library"; library;
                  "--graded-output-dir"; output; "--graded-theory-prefix"; "Test.Specification"; "--graded-features"; features] in
      let args = args @ options @ (match slice with None -> [] | Some root -> ["--graded-slice"; root]) @ [support; source] in
      let command = Filename.quote_command "sail" ~stdout:log ~stderr:log args in
      if Sys.command command <> 0 then failwith ("Sail translation failed: " ^ read log);
      read (Filename.concat output "Functions.grd") in
    let platform =
      "val sys_enable_experimental_extensions = pure \"sys_enable_experimental_extensions\" : unit -> bool\n\
       function Test() -> bool = sys_enable_experimental_extensions()\n" in
    List.iter (fun (setting, expected) ->
      let functions = run ~options:["--graded-experimental-extensions"; setting] platform in
      if not (contains functions ("experimental extensions = " ^ setting))
         || not (contains functions ("test = " ^ expected)) then
        failwith "the selected platform setting was not generated";
      remove output) ["true", "True"; "false", "False"];
    let functions = run platform in
    if contains functions "def test" || not (contains (read log) "Test left out") then
      failwith "the platform setting was selected implicitly";
    remove output;
    let functions = run
      "register Counter : int\nval reverse_endianness : bits(8) -> bits(8)\nfunction reverse_endianness x = { Counter = 1; 0b00000000 }\nval Test : bits(8) -> bits(8)\nfunction Test x = reverse_endianness(x)\nval UInt : bits(8) -> int\nfunction UInt x = -1\nval ReadNumber : bits(8) -> int\nfunction ReadNumber x = UInt(x) + 1\n" in
    if not (contains functions "test = reverse_endianness") then failwith "the model-defined call was replaced";
    if contains functions "reverse_bytes x" then failwith "the library primitive was substituted";
    if not (contains functions "read_number x = u_int x + 1") then failwith "the model-defined numeric call was replaced";
    remove output;
    let functions = run
      "val missing = pure \"missing\" : bits(8) -> bits(8)\nval reverse_endianness : bits(8) -> bits(8)\nfunction reverse_endianness x = missing(x)\nval Test : bits(8) -> bits(8)\nfunction Test x = reverse_endianness(x)\n" in
    if contains functions "def test" || contains functions "reverse_bytes x" then
      failwith "a caller of the refused model-defined function was emitted";
    let diagnostic = read log in
    if not (contains diagnostic "reverse_endianness left out") || not (contains diagnostic "Test left out") then
      failwith "the refused function and caller were not diagnosed";
    remove output;
    let functions = run
      "val Zeros : int -> bits(8)\nfunction Zeros n = 0b11111111\nval Test : unit -> bits(8)\nfunction Test () = Zeros(8)\n" in
    if not (contains functions "def zeros") || not (contains functions "zeros 8") then
      failwith "a model-defined inline name was replaced with a primitive";
    remove output;
    let functions = run
      "val Slice_int : forall 'w, 'w >= 0. (int, int, int('w)) -> bits('w)\nfunction Slice_int(i, l, n) = not_vec(get_slice_int(n, i, l))\nval Test : int -> bits(8)\nfunction Test i = Slice_int(i, 0, 8)\nval Negative : int -> bits(8)\nfunction Negative i = Slice_int(i, -1, 8)\n" in
    if not (contains functions "test i = NOT (of_int i : word 8)") then
      failwith ("the specialized caller did not preserve the model-defined slice body: " ^ functions ^ "\n" ^ read log);
    if contains functions "def negative" then failwith "a negative slice offset was accepted";
    if not (contains (read log) "Slice_int left out") || not (contains (read log) "Negative left out") then
      failwith "the unsupported generic slice and negative caller were not diagnosed";
    remove output;
    let functions = run ~slice:"Test"
      "val append_str = pure {lem: \"stringAppend\", _: \"concat_str\"} : (string, string) -> string\nval Test : (string, string) -> string\nfunction Test (x, y) = append_str(x, y)\n" in
    if not (contains functions "x ++ y") || not (contains functions "open import Data.List.Basic") then
      failwith "the reviewed string append did not retain its list notation and import";
    remove output;
    let functions = run ~slice:"Test"
      "val Test : (string, string) -> string\nfunction Test (x, y) = concat_str(x, y)\n" in
    if not (contains functions "x ++ y") then failwith "the standard Sail string append was not translated";
    remove output;
    let functions = run ~slice:"Test"
      "val append_str = pure {lem: \"stringAppend\", _: \"concat_str\"} : (string, string) -> string\nregister Left : string\nregister Right : string\nval ReadLeft : unit -> string\nfunction ReadLeft () = Left\nval ReadRight : unit -> string\nfunction ReadRight () = Right\nval Test : unit -> string\nfunction Test () = append_str(ReadLeft(), ReadRight())\n" in
    if (match position functions "let left ← read_left in", position functions "let right ← read_right in" with
        | Some left, Some right -> left >= right
        | _ -> true) || not (contains functions "pure (left ++ right)") then
      failwith "string append did not retain both effectful arguments";
    remove output;
    let functions = run ~slice:"Test"
      "val append_str = pure {lem: \"vendorAppend\", _: \"concat_str\"} : (string, string) -> string\nval Test : (string, string) -> string\nfunction Test (x, y) = append_str(x, y)\n" in
    if contains functions "def test" then failwith "an unreviewed string binding was accepted";
    if not (contains (read log) "Test left out") then failwith "the unreviewed string binding was not diagnosed";
    remove output;
    let functions = run ~slice:"Test"
      "val append_str = pure {lem: \"stringAppend\", _: \"concat_str\"} : (string, string) -> bool\nval Test : (string, string) -> bool\nfunction Test (x, y) = append_str(x, y)\n" in
    if contains functions "def test" then failwith "an incompatible string signature was accepted";
    if not (contains (read log) "Test left out") then failwith "the incompatible string signature was not diagnosed";
    remove output;
    let functions = run ~slice:"Test"
      "val append_str : (string, string) -> string\nfunction append_str (x, y) = x\nval Test : (string, string) -> string\nfunction Test (x, y) = append_str(x, y)\n" in
    if not (contains functions "test = append_str") || contains functions "x ++ y" then
      failwith "the source-defined append_str was replaced by a primitive";
    remove output;
    let functions = run ~slice:"Test"
      "val UInt = pure \"vendor_uint\" : bits(8) -> int\nval Helper : bits(8) -> int\nfunction Helper x = UInt(x)\nval Test : bits(8) -> int\nfunction Test x = Helper(x)\n" in
    if contains functions "def test" || contains functions "unsigned" then
      failwith "a sliced source helper accepted an unapproved external";
    if not (contains (read log) "Test left out") then failwith "the sliced unapproved external was not diagnosed";
    remove output;
    let overridden_slice =
      "function subrange_bits(x, hi, lo) = sail_zeros(hi - lo + 1)\nbitfield CustomType : bits(8) = { piece : (7 .. 6 @ 3 .. 0) }\nval ReadCustom : CustomType -> bits(6)\nfunction ReadCustom(x) = x[piece]\n" in
    List.iter (fun slice ->
      ignore (run ?slice overridden_slice);
      if contains (read (Filename.concat output "Types.grd")) "alias custom_type" then
        failwith "a layout was reconstructed through a model-defined bit extractor";
      if not (contains (read log) "CustomType left out: bitfield reconstruction depends on model-owned subrange_bits") then
        failwith "the overridden bit extractor was not diagnosed";
      remove output) [None; Some "ReadCustom"];
    let overridden_update =
      "function update_subrange_bits(x, hi, lo, v) = x\nbitfield CustomType : bits(8) = { piece : (7 .. 6 @ 3 .. 0) }\nval WriteCustom : (CustomType, bits(6)) -> CustomType\nfunction WriteCustom(x, v) = _update_CustomType_piece(x, v)\n" in
    List.iter (fun slice ->
      let functions = run ?slice overridden_update in
      if contains (read (Filename.concat output "Types.grd")) "alias custom_type" || contains functions "def write_custom" then
        failwith "a layout or updater was reconstructed through a model-defined bit update";
      if not (contains (read log) "CustomType left out: bitfield reconstruction depends on model-owned update_subrange_bits") then
        failwith "the overridden bit update was not diagnosed";
      remove output) [None; Some "WriteCustom"];
    (* A singleton result type does not justify erasing a model-defined
       arithmetic operation, which can have effects even at fixed bounds. *)
    let functions = run
      "register Counter : int\nfunction sub_atom(x, y) = { Counter = 1; sizeof('n - 'm) }\ntype register_width : Int = 64\nbitfield WideStatus : bits(register_width) = { top : register_width - 1 .. register_width - 2 }\nfunction ReadTop(value : WideStatus) -> bits(2) = value[top]\n" in
    if contains (read (Filename.concat output "Types.grd")) "alias wide_status" || contains functions "def read_top" then
      failwith "a bitfield erased model-defined arithmetic in its bounds";
    if not (contains (read log) "bitfield reconstruction depends on model-owned sub_atom") then
      failwith "the overridden bitfield arithmetic was not diagnosed";
    remove output;
    let functions = run
      "enum Feature = {FEAT_RAS}\nval IsFeatureImplemented : Feature -> bool\nfunction IsFeatureImplemented feat = false\nval HasArchVersion : Feature -> bool\nfunction HasArchVersion feat = true\nval Test : unit -> bool\nfunction Test () = IsFeatureImplemented(FEAT_RAS)\nval VersionTest : unit -> bool\nfunction VersionTest () = HasArchVersion(FEAT_RAS)\n" in
    if contains functions "implements_ras" then failwith "a model-defined feature function was replaced";
    if not (contains functions "is_feature_implemented Ras") || not (contains functions "has_arch_version Ras") then
      failwith "model-defined feature calls were not preserved";
    remove output;
    let functions = run
      "val IsFeatureImplemented : bool -> bool\nfunction IsFeatureImplemented feat = false\nval HasArchVersion : bool -> bool\nfunction HasArchVersion version = true\nval Test : bool -> bool\nfunction Test b = IsFeatureImplemented(b) | HasArchVersion(b)\n" in
    if not (contains functions "is_feature_implemented b") || not (contains functions "has_arch_version b") then
      failwith "model-defined feature functions were not called as ordinary functions";
    remove output;
    let functions = run
      "enum Colour = {Red, Blue}\nlet colour_code : int = num_of_Colour(Blue)\n" in
    if not (contains functions "num_of_colour = colour.index") ||
       not (contains functions "colour_code = of_nat (num_of_colour ColourBlue)") then
      failwith "an enum conversion referenced only by a constant was not preserved";
    remove output;
    let functions = run ~slice:"Test"
      "enum Colour = {Red, Blue}\nval Test : Colour -> int\nfunction Test c = num_of_Colour(c)\nval Unused : bool -> bool\nfunction Unused x = x\n" in
    if not (contains functions "num_of_colour = colour.index") ||
       not (contains functions "num_of_colour c") || contains functions "def unused" then
      failwith "a sliced enum conversion or its caller was not preserved";
    remove output;
    let functions = run
      "$[no_enum_number_conversions]\nenum Colour = {Red, Blue}\nval num_of_Colour : Colour -> int\nfunction num_of_Colour colour = -1\nval Test : unit -> int\nfunction Test () = num_of_Colour(Blue)\n" in
    if not (contains functions "num_of_colour colour = - 1") || not (contains functions "num_of_colour ColourBlue") then
      failwith "a user-defined enum conversion was replaced";
    remove output;
    ignore (run "type FeatureVector = vector(3, bool)\nregister Aliased : FeatureVector\nregister vector_lengths : bool\nregister s : bool\nregister Samples : vector(2, bool)\nregister Empty : vector(0, bool)\nregister W : bits(8)\n");
    let state = read (Filename.concat output "State.grd") in
    if not (contains state "def vector_lengths_1 : state → prop") ||
       not (contains state "length (aliased s_1) = 3") || not (contains state "length (samples s_1) = 2") || not (contains state "length (empty s_1) = 0") ||
       contains state "length (w s_1)" then failwith "the fixed vector length conditions are incorrect";
    remove output;
    let functions = run
      "$include <result.sail>\nstruct Mem_read_request('n : Int, 'vasize : Int, 'pa : Type, 'ts : Type, 'ak : Type) = {dummy : bool}\noutcome sail_mem_read : Mem_read_request(1, 64, bits(56), bool, bool) -> result((bits(8), option(bool)), bool) = { impl emulator(_) = Ok((0xFF, None())) }\ninstantiation sail_mem_read\nval FakeRead : Mem_read_request(1, 64, bits(56), bool, bool) -> result((bits(8), option(bool)), bool)\nfunction FakeRead r = sail_mem_read(r)\n" in
    if contains functions "def fake_read" || contains functions "read_memory" then
      failwith "a model-defined outcome with the memory signature was accepted";
    if not (contains (read log) "FakeRead left out") then
      failwith "the model-defined memory outcome was not diagnosed";
    remove output;
    let functions = run
      "val reverse_endianness = pure \"vendor_override\" : bits(8) -> bits(8)\nval Test : bits(8) -> bits(8)\nfunction Test x = reverse_endianness(x)\n" in
    if contains functions "def test" || contains functions "reverse_bytes" then
      failwith "an unapproved external was treated as an intrinsic";
    if not (contains (read log) "Test left out") then failwith "the unapproved external was not diagnosed";
    remove output;
    let functions = run
      "val UInt = pure \"vendor_uint\" : bits(8) -> int\nval Test : bits(8) -> int\nfunction Test x = UInt(x) + 1\n" in
    if contains functions "def test" then failwith "an external with a mismatched binding was accepted";
    if not (contains (read log) "Test left out") then failwith "the mismatched external was not diagnosed";
    remove output;
    let functions = run
      "val UInt = pure \"uint\" : bool -> int\nval Test : bool -> int\nfunction Test x = UInt(x) + 1\n" in
    if contains functions "def test" then failwith "an external with a mismatched signature was accepted";
    if not (contains (read log) "Test left out") then failwith "the mismatched signature was not diagnosed";
    remove output;
    let functions = run
      "val UInt = pure {lean: \"BitVec.toNat\", _: \"uint\"} : forall 'n. bits('n) -> {'m, 0 <= 'm < 2 ^ 'n. int('m)}\nval Test : bits(8) -> int\nfunction Test x = UInt(x) + 1\n" in
    if not (contains functions "unsigned x") then failwith "the explicitly approved external was not translated";
    remove output;
    (* A slice keeps model-defined functions ahead of primitives too. *)
    let functions = run ~slice:"Test"
      "val UInt : bits(8) -> int\nfunction UInt x = -1\nval Test : bits(8) -> int\nfunction Test x = UInt(x) + 1\n" in
    if not (contains functions "u_int x + 1") || contains functions "unsigned x" then
      failwith "a slice replaced a model-defined function with an intrinsic";
    remove output;
    (* Recursive source functions must not become primitives when omitted. *)
    let functions = run ~slice:"Test"
      "val UInt : bits(8) -> int\nval Other : bits(8) -> int\nfunction UInt x = Other(x)\nfunction Other x = UInt(x)\nval Test : bits(8) -> int\nfunction Test x = UInt(x) + 1\n" in
    if contains functions "def test" || contains functions "unsigned x" then
      failwith "a slice replaced a recursive model function with an intrinsic";
    if not (contains (read log) "Test left out") then failwith "the sliced recursive function was not diagnosed";
    remove output;
    (* A slice must retain the whole model's external classification: its
       call graph may omit the declaration of a retained primitive name. *)
    let functions = run ~slice:"Test"
      "val UInt = pure \"vendor_uint\" : bits(8) -> int\nval Test : bits(8) -> int\nfunction Test x = UInt(x) + 1\n" in
    if contains functions "def test" || contains functions "unsigned x" then
      failwith "a slice accepted an unapproved external as an intrinsic";
    if not (contains (read log) "Test left out") then failwith "the sliced unapproved external was not diagnosed";
    remove output;
    let functions = run ~slice:"Test"
      "val UInt = pure \"uint\" : bool -> int\nval Test : bool -> int\nfunction Test x = UInt(x) + 1\n" in
    if contains functions "def test" then failwith "a slice accepted a mismatched external signature";
    if not (contains (read log) "Test left out") then failwith "the sliced mismatched external was not diagnosed";
    remove output;
    let functions = run ~slice:"Test"
      "val UInt = pure {lean: \"BitVec.toNat\", _: \"uint\"} : forall 'n. bits('n) -> {'m, 0 <= 'm < 2 ^ 'n. int('m)}\nval Test : bits(8) -> int\nfunction Test x = UInt(x) + 1\n" in
    if not (contains functions "unsigned x") then failwith "a slice refused the approved external";
    remove output;
    (* The integer divisions of Sail's own library, bound to Lem or defined
       in Sail, are translated only under the binding table's review. *)
    let divisions = ["fdiv_int"; "fmod_int"; "ediv_int"; "emod_int"] in
    let unreviewed = file "unreviewed-library.tsv" in
    write unreviewed (String.concat "\n" (List.filter (fun line ->
      not (List.exists (fun name ->
        String.starts_with ~prefix:("sail external " ^ name ^ "\t") line
        || String.starts_with ~prefix:("sail external signature " ^ name ^ "\t") line) divisions))
      (String.split_on_char '\n' (read library))));
    List.iter (fun name ->
      let source = "val Test : (int, int) -> int\nfunction Test (x, y) = " ^ name ^ "(x, 4) + y\n" in
      let functions = run ~slice:"Test" source in
      if not (contains functions "def test") then failwith ("the reviewed " ^ name ^ " was not translated");
      remove output;
      let functions = run ~library:unreviewed ~slice:"Test" source in
      if contains functions "def test" then failwith ("the unreviewed " ^ name ^ " was translated");
      if not (contains (read log) ("Test left out: the Sail library's " ^ name ^ ", which the binding table does not review")) then
        failwith ("the unreviewed " ^ name ^ " was not diagnosed");
      remove output) divisions;
    (* Sail Arm uses the Lem integer division names for the same checked
       nonnegative signatures that fixtures bind to quotient and modulus. *)
    write support (String.concat "\n" (List.filter (fun line ->
      not (String.starts_with ~prefix:"val ediv_nat =" line) &&
      not (String.starts_with ~prefix:"val emod_nat =" line)) (String.split_on_char '\n' (read support))));
    let functions = run ~slice:"Test"
      "val ediv_nat = pure {lem: \"integerDiv\", _: \"quotient\"} : forall 'n 'm, 'n >= 0 & 'm > 0. (int('n), int('m)) -> int(div('n, 'm))\nval emod_nat = pure {lem: \"integerMod\", _: \"modulus\"} : forall 'n 'm, 'n >= 0 & 'm > 0. (int('n), int('m)) -> int(mod('n, 'm))\nval Test : nat -> nat\nfunction Test x = ediv_nat(x, 3) + emod_nat(x, 3)\n" in
    if not (contains functions " div 3") || not (contains functions " mod 3") then
      failwith "reviewed integer division alternatives were not translated";
    remove output;
    let functions = run ~slice:"Test"
      "val ediv_nat = pure \"quotient\" : forall 'n 'm, 'n >= 0 & 'm > 0. (int('n), int('m)) -> int(div('n, 'm))\nval emod_nat = pure \"modulus\" : forall 'n 'm, 'n >= 0 & 'm > 0. (int('n), int('m)) -> int(mod('n, 'm))\nval Test : nat -> nat\nfunction Test x = ediv_nat(x, 3) + emod_nat(x, 3)\n" in
    if not (contains functions " div 3") || not (contains functions " mod 3") then
      failwith "the original integer division bindings were not retained";
    remove output;
    let functions = run ~slice:"Test"
      "val emod_nat = pure {lem: \"vendorMod\", _: \"modulus\"} : forall 'n 'm, 'n >= 0 & 'm > 0. (int('n), int('m)) -> int(mod('n, 'm))\nval Test : nat -> nat\nfunction Test x = emod_nat(x, 3)\n" in
    if contains functions "def test" then failwith "an unreviewed remainder alternative was accepted";
    if not (contains (read log) "Test left out") then failwith "the unreviewed remainder was not diagnosed";
    remove output;
    let functions = run ~slice:"Test"
      "val emod_nat = pure {lem: \"integerMod\", _: \"modulus\"} : (int, int) -> int\nval Test : int -> int\nfunction Test x = emod_nat(x, 3)\n" in
    if contains functions "def test" then failwith "a remainder without its reviewed bounds was accepted";
    if not (contains (read log) "Test left out") then failwith "the unbounded remainder was not diagnosed";
    remove output;
    let functions = run ~slice:"Test"
      "val UInt0 = pure \"uint\" : forall 'n. bits('n) -> {'m, 0 <= 'm < 2 ^ 'n. int('m)}\nval SInt0 = pure \"sint\" : forall 'n, 'n > 0. bits('n) -> {'m, - (2 ^ ('n - 1)) <= 'm < 2 ^ ('n - 1). int('m)}\nval Test : bits(8) -> int\nfunction Test x = UInt0(x) + SInt0(x)\n" in
    if not (contains functions "unsigned x") || not (contains functions "signed x") then
      failwith "the reviewed UInt0 and SInt0 externals were not translated";
    remove output;
    let functions = run ~slice:"Test"
      "val UInt0 = pure \"vendor_uint\" : forall 'n. bits('n) -> {'m, 0 <= 'm < 2 ^ 'n. int('m)}\nval Test : bits(8) -> int\nfunction Test x = UInt0(x)\n" in
    if contains functions "def test" then failwith "an unreviewed UInt0 external was accepted";
    if not (contains (read log) "Test left out") then failwith "the unreviewed UInt0 was not diagnosed";
    remove output;
    let functions = run ~slice:"Test"
      "val SignExtend0 = pure \"sign_extend\" : forall 'n 'm, 'n > 0 & 'm >= 'n. (bits('n), int('m)) -> bits('m)\nval Test : bits(8) -> bits(16)\nfunction Test x = SignExtend0(x, 16)\n" in
    if not (contains functions "test = signed_resize") then failwith "the reviewed SignExtend0 external was not translated";
    remove output;
    let functions = run ~slice:"Test"
      "val ZeroExtend0 = pure {lean: \"Sail.BitVec.zeroExtend\", _: \"zero_extend\"} : forall 'n 'm, 'n >= 0 & 'm >= 'n. (bits('n), int('m)) -> bits('m)\nval Test : bits(8) -> bits(16)\nfunction Test x = ZeroExtend0(x, 16)\n" in
    if not (contains functions "test = resize") then failwith "the reviewed ZeroExtend0 external was not translated";
    remove output;
    let functions = run ~slice:"Test"
      "val ZeroExtend0 = pure \"vendor_extend\" : forall 'n 'm, 'n >= 0 & 'm >= 'n. (bits('n), int('m)) -> bits('m)\nval Test : bits(8) -> bits(16)\nfunction Test x = ZeroExtend0(x, 16)\n" in
    if contains functions "def test" then failwith "an unreviewed ZeroExtend0 external was accepted";
    if not (contains (read log) "Test left out") then failwith "the unreviewed ZeroExtend0 was not diagnosed";
    remove output;
    write support (String.concat "\n" (List.filter (fun line ->
      not (String.starts_with ~prefix:"val neq_any =" line) &&
      not (String.starts_with ~prefix:"overload operator !=" line)) (String.split_on_char '\n' (read support))));
    let functions = run ~slice:"Test"
      "val neq_any : forall ('a : Type). ('a, 'a) -> bool\nfunction neq_any (x, y) = true\nval Test : (bits(8), bits(8)) -> bool\nfunction Test (x, y) = neq_any(x, y)\n" in
    if not (contains functions "test = neq_any") || not (contains functions "neq_any x y = True") then
      failwith "a user-defined polymorphic neq_any body was replaced by intrinsic inequality";
    remove output;
    let functions = run ~slice:"Test"
      "val sub_bits_int = pure \"sub_vec_int\" : forall 'n, 'n > 0. (bits('n), int) -> bits('n)\nval Test : (bits(8), int) -> bits(8)\nfunction Test (x, i) = sub_bits_int(x, i)\n" in
    if not (contains functions "x - of_int i") then
      failwith "the reviewed word-minus-integer external was not translated";
    remove output;
    let functions = run ~slice:"Test"
      "val sub_bits_int = pure \"vendor_sub\" : forall 'n, 'n > 0. (bits('n), int) -> bits('n)\nval Test : (bits(8), int) -> bits(8)\nfunction Test (x, i) = sub_bits_int(x, i)\n" in
    if contains functions "def test" || not (contains (read log) "Test left out") then
      failwith "an unreviewed word-minus-integer binding was accepted";
    remove output;
    let functions = run ~slice:"Test"
      "val sub_bits_int = pure \"sub_vec_int\" : (bits(8), bool) -> bits(8)\nval Test : (bits(8), bool) -> bits(8)\nfunction Test (x, b) = sub_bits_int(x, b)\n" in
    if contains functions "def test" || not (contains (read log) "Test left out") then
      failwith "a mismatched word-minus-integer signature was accepted";
    remove output;
    let functions = run ~slice:"Test"
      "val sub_bits_int : (bits(8), int) -> bits(8)\nfunction sub_bits_int (x, i) = 0xFF\nval Test : (bits(8), int) -> bits(8)\nfunction Test (x, i) = sub_bits_int(x, i)\n" in
    if not (contains functions "test = sub_bits_int") || contains functions "x - of_int i" then
      failwith "a model-defined word-minus-integer body was replaced";
    remove output;
    List.iter (fun source ->
      let functions = run ~slice:"Test" source in
      if contains functions "def test" || not (contains (read log) "Test left out") then
        failwith "an unreviewed RISC-V arithmetic external was accepted";
      remove output) [
      "val sub_vec = pure \"vendor_sub\" : forall 'n. (bits('n), bits('n)) -> bits('n)\nfunction Test(x : bits(8), y : bits(8)) -> bits(8) = sub_vec(x, y)\n";
      "val sub_vec = pure \"sub_vec\" : (bits(8), bool) -> bits(8)\nfunction Test(x : bits(8), y : bool) -> bits(8) = sub_vec(x, y)\n";
      "val quot_positive_round_zero = pure \"vendor_quot\" : forall 'n 'm, 'n >= 0 & 'm > 0. (int('n), int('m)) -> int(div('n, 'm))\nfunction Test(n : nat) -> nat = quot_positive_round_zero(n, 3)\n";
      "val quot_positive_round_zero = pure \"hardware_quot\" : (int, int) -> int\nfunction Test(n : int) -> int = quot_positive_round_zero(n, 3)\n"
    ];
    let functions = run ~slice:"Test"
      "val sub_vec : forall 'n. (bits('n), bits('n)) -> bits('n)\nfunction sub_vec(x, y) = x\nfunction Test(x : bits(8), y : bits(8)) -> bits(8) = sub_vec(x, y)\n" in
    if not (contains functions "test = sub_vec") || contains functions "x - y" then
      failwith "a model-defined sub_vec body was replaced";
    remove output;
    write support (String.concat "\n" (List.filter (fun line ->
      not (String.starts_with ~prefix:"val integer_subrange =" line) &&
      not (String.starts_with ~prefix:"overload vector_subrange =" line)) (String.split_on_char '\n' (read support))));
    let functions = run
      "val integer_subrange = pure \"integer_subrange\" : bool -> bits(8)\nval Test : bool -> bits(8)\nfunction Test x = integer_subrange(x)\n" in
    if contains functions "def test" then failwith "a mismatched integer subrange signature was accepted";
    if not (contains (read log) "Test left out") then failwith "the mismatched integer subrange was not diagnosed")
