(** Actual OCaml clients preserve fixed-width unsigned storage bits. *)
open Graded_codegen
open Check
module Word = Ocaml_word
module Natural = Graded.Big_natural
module Integer = Graded.Big_integer
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let storage logical physical narrowing = chosen (Word.storage
    ~logical_bits:logical ~storage_bits:physical ~narrowing)
let execute program arguments =
  let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
      ~description:"OCaml unsigned storage client" ~program ~arguments () in
  if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output)
let references logical modulus =
  let reduce n = snd (Natural.divmod n modulus) in
  let bitwise operation a b =
    let a = Array.of_list (Natural.bits a) and b = Array.of_list (Natural.bits b) in
    let bit bits i = i < Array.length bits && bits.(i) in
    Natural.of_bits (List.init logical (fun i -> operation (bit a i) (bit b i))) in
  let shift operation a b = if Natural.compare b (Natural.of_int logical) >= 0 then Natural.zero else
      operation a (Natural.pow (Natural.of_int 2) (Option.get (Natural.to_int b))) in
  Word.[Add_modulo, (fun a b -> reduce (Natural.add a b));
    Subtract_modulo, (fun a b -> Integer.residue (Integer.sub (Integer.of_natural a) (Integer.of_natural b)) modulus);
    Multiply_modulo, (fun a b -> reduce (Natural.mul a b));
    Bit_and, bitwise (&&); Bit_or, bitwise (||); Bit_xor, bitwise (<>);
    Divide_zero_is_zero, (fun a b -> if Natural.is_zero b then Natural.zero else fst (Natural.divmod a b));
    Remainder_zero_is_dividend, (fun a b -> if Natural.is_zero b then a else snd (Natural.divmod a b));
    Shift_left_zero_if_large, shift (fun a power -> reduce (Natural.mul a power));
    Shift_right_zero_if_large, shift (fun a power -> fst (Natural.divmod a power))]
let native () =
  let directory = Filename.temp_file "graded-ocaml-word-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () -> Array.iter (fun name -> Sys.remove (Filename.concat directory name))
      (Sys.readdir directory); Unix.rmdir directory) (fun () ->
    let body = Buffer.create 4096 in
    Buffer.add_string body "let () =\n";
    List.iter (fun (logical, physical) ->
        let selected = storage logical physical (if logical = physical then Word.Exact else Word.Mask) in
        let modulus = Natural.pow (Natural.of_int 2) logical in
        let module_name = match physical with 32 -> "Stdlib.Int32" | 63 -> "Stdlib.Int" | _ -> "Stdlib.Int64" in
        let of_string = if physical = 63 then "int_of_string" else module_name ^ ".of_string" in
        List.iter (fun decimal ->
            let expected = Natural.divmod (Natural.of_string decimal) modulus |> snd |> Natural.to_string in
            let actual = chosen (Word.literal selected ~decimal) |> Word.render in
            Buffer.add_string body (Printf.sprintf "assert (%s = %s %S);\n" actual of_string ("0u" ^ expected)))
          ["0"; "1"; "4294967296"; "18446744073709551616"; "340282366920938463463374607431768211455"];
        let raw = chosen (Word.input selected ~name:"raw") |> Word.render in
        let expected = Natural.sub modulus Natural.one |> Natural.to_string in
        Buffer.add_string body (Printf.sprintf "let raw = %s.minus_one in assert (%s = %s %S);\n"
            module_name raw of_string ("0u" ^ expected));
        let left = chosen (Word.input selected ~name:"left")
        and right = chosen (Word.input selected ~name:"right") in
        let operations = references logical modulus in
        let words = List.map (fun (op, _) -> chosen (Word.binary op left right) |> Word.render) operations @
          List.map (fun op -> chosen (Word.unary op left) |> Word.render) Word.[Complement; Negate_modulo] in
        let nested = chosen (Word.binary Divide_zero_is_zero left right) in
        let nested = chosen (Word.binary Remainder_zero_is_dividend nested left) |> Word.render in
        let predicates = List.map (fun op -> chosen (Word.compare op left right) |> Word.render_predicate)
            Word.[Equal; Less; Less_equal] in
        Buffer.add_string body ("let check_words left right expected predicates = assert ([" ^
            String.concat "; " (List.map (fun word -> "(" ^ word ^ ")") (words @ [nested])) ^ "] = expected); assert ([" ^
            String.concat "; " (List.map (fun predicate -> "(" ^ predicate ^ ")") predicates) ^ "] = predicates) in\n");
        let physical_modulus = Natural.pow (Natural.of_int 2) physical in
        let values = List.map (fun n -> snd (Natural.divmod (Natural.of_string n) physical_modulus))
            ["0";"1";"2";"31";"32";"63";"64";"65";"4294967295";"4294967296";"18446744073709551615"] in
        let native n = of_string ^ " " ^ Printf.sprintf "%S" ("0u" ^ Natural.to_string n) in
        List.iter (fun raw_left -> List.iter (fun raw_right ->
            let a = snd (Natural.divmod raw_left modulus) and b = snd (Natural.divmod raw_right modulus) in
            let results = List.map (fun (_, reference) -> reference a b) operations @
              [Natural.sub (Natural.sub modulus Natural.one) a;
               Integer.residue (Integer.neg (Integer.of_natural a)) modulus] in
            let quotient = if Natural.is_zero b then Natural.zero else fst (Natural.divmod a b) in
            let nested = if Natural.is_zero a then quotient else snd (Natural.divmod quotient a) in
            let order = Natural.compare a b in
            Buffer.add_string body (Printf.sprintf "check_words (%s) (%s) [%s] [%b;%b;%b];\n"
                (native raw_left) (native raw_right) (String.concat ";" (List.map (fun n -> "(" ^ native n ^ ")") (results @ [nested])))
                (order = 0) (order < 0) (order <= 0))) values) values)
      [1,32;5,32;19,32;32,32;1,63;5,63;12,63;32,63;62,63;5,64;32,64;63,64;64,64];
    Buffer.add_string body "()\n";
    let source = Filename.concat directory "word.ml" in
    Out_channel.with_open_bin source (fun out -> output_string out (Buffer.contents body));
    List.iter (fun compiler ->
        let executable = Filename.concat directory (Filename.basename compiler ^ "-client") in
        execute compiler ["-o"; executable; source]; execute executable [])
      [Native_compiler.ocaml (); Native_compiler.ocaml_native ()])
let () =
  run "OCaml unsigned storage rejects unsupported widths and malformed locals" (fun () ->
      List.iter (fun (logical, physical, narrowing) -> check "unsupported request refused"
          (Result.is_error (Word.storage ~logical_bits:logical ~storage_bits:physical ~narrowing)))
        [0,32,Exact;65,64,Mask;32,16,Exact;5,32,Exact;32,32,Mask;5,8,Mask;63,63,Exact;63,63,Mask;40,63,Exact];
      check "immediate storage uses int and ordinary operators"
        (let small = storage 5 63 Mask in
         let left = chosen (Word.input small ~name:"left") and right = chosen (Word.input small ~name:"right") in
         Word.ocaml_type small = "int" && Word.capabilities small = ["ocaml.unsigned.int"; "ocaml.unsigned.mask"]
         && Word.render (chosen (Word.binary Add_modulo left right)) = "((left land 0x1f) + (right land 0x1f)) land 0x1f"
         && Word.render_predicate (chosen (Word.compare Less left right)) = "(left land 0x1f) < (right land 0x1f)"
         && Word.render (chosen (Word.binary Shift_left_zero_if_large left right))
            = "let __graded_word_count0 = right land 0x1f in if __graded_word_count0 >= 5 then 0 else ((left land 0x1f) lsl __graded_word_count0) land 0x1f");
      let small = storage 5 32 Mask in
      List.iter (fun name -> check "invalid local refused" (Result.is_error (Word.input small ~name)))
        ["let";"Foo";"x.y";"x()";"__graded_word_value";"_"];
      List.iter (fun decimal -> check "invalid literal refused" (Result.is_error (Word.literal small ~decimal)))
        ["";"-1";"+1";"0xff";String.make 4097 '9'];
      check "full-width literal preserves all bits"
        (Word.render (chosen (Word.literal (storage 64 64 Exact) ~decimal:"18446744073709551615")) = "0xffffffffffffffffL"));
  run "OCaml unsigned operations reject incompatible operands and excessive expression trees" (fun () ->
      let input width physical = chosen (Word.input (storage width physical Mask) ~name:"raw") in
      let small = input 5 32 in
      List.iter (fun other ->
          check "mixed word operand refused" (Result.is_error (Word.binary Add_modulo small other));
          check "mixed predicate operand refused" (Result.is_error (Word.compare Equal small other)))
        [input 6 32; input 5 64];
      let rec nest n value = if n = 0 then value else nest (n - 1) (chosen (Word.unary Complement value)) in
      check "depth bounded" (Result.is_error (Word.unary Complement (nest 63 small)));
      check "predicate root contributes to depth" (Result.is_error (Word.compare Equal (nest 63 small) small));
      let rec duplicate n value = if n = 0 then value else duplicate (n - 1) (chosen (Word.binary Add_modulo value value)) in
      check "expanded nodes bounded" (Result.is_error (Word.binary Add_modulo (duplicate 9 small) small));
      check "predicate root contributes to expanded size"
        (Result.is_error (Word.compare Equal (duplicate 9 small) small)));
  run "OCaml unsigned operations compile and execute in bytecode and native clients" native;
  finish ()
