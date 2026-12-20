(** Backend-only unsigned storage normalizes raw inputs and large literals. *)
open Graded_codegen
open Check
module Word = Rust_word
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let storage logical physical narrowing = chosen (Word.storage
    ~logical_bits:logical ~storage_bits:physical ~narrowing)
let input storage = chosen (Word.input storage ~name:"raw") |> Word.render
let literal storage decimal = chosen (Word.literal storage ~decimal) |> Word.render
let operations = Word.[Add_modulo, "(a + b) & mask"; Subtract_modulo, "a.wrapping_sub(b) & mask";
  Multiply_modulo, "(a * b) & mask"; Bit_and, "a & b"; Bit_or, "a | b"; Bit_xor, "a ^ b";
  Divide_zero_is_zero, "if b == 0 { 0 } else { a / b }";
  Remainder_zero_is_dividend, "if b == 0 { a } else { a % b }";
  Shift_left_zero_if_large, "if b >= width { 0 } else { (a << b) & mask }";
  Shift_right_zero_if_large, "if b >= width { 0 } else { a >> b }"]
let execute program arguments =
  let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
      ~description:"Rust unsigned backend storage check" ~program ~arguments () in
  if result.status <> Unix.WEXITED 0 then failwith (program ^ ": " ^ result.output)
let native () =
  let directory = Filename.temp_file "graded-rust-word-" "" in
  Sys.remove directory; Unix.mkdir directory 0o700;
  Fun.protect ~finally:(fun () -> Array.iter (fun name ->
      Sys.remove (Filename.concat directory name)) (Sys.readdir directory); Unix.rmdir directory) (fun () ->
    let body = Buffer.create 4096 in
    Buffer.add_string body "#![allow(non_camel_case_types, dead_code)]\ntype u32 = bool;\ntype u64 = bool;\nfn main() {\n";
    List.iter (fun (logical, physical) ->
        let selected = storage logical physical (if logical = physical then Word.Exact else Word.Mask) in
        let kind = Word.rust_type selected in
        Buffer.add_string body (Printf.sprintf
            "{ let mask = (1u128 << %d) - 1;\nfor wide in [0u128, 1, 31, 32, 255, 256, 4294967295, 4294967296, 18446744073709551615] {\nlet raw = wide as %s;\nassert_eq!((%s) as u128, (raw as u128) & mask);\n}\n"
            logical kind (input selected));
        List.iter (fun decimal -> Buffer.add_string body (Printf.sprintf
            "assert_eq!((%s) as u128, %su128 & mask);\n" (literal selected decimal) decimal))
          ["0"; "1"; "4294967296"; "18446744073709551616"; "340282366920938463463374607431768211455"];
        Buffer.add_string body "}\n";
        let left = chosen (Word.input selected ~name:"left")
        and right = chosen (Word.input selected ~name:"right") in
        Buffer.add_string body (Printf.sprintf
            "{ let width = %du128; let mask = (1u128 << width) - 1;\nfor x in [0u128, 1, 2, 31, 32, 63, 64, 65, 4294967295, 4294967296, 18446744073709551615] {\nfor y in [0u128, 1, 2, 31, 32, 63, 64, 65, 4294967295, 4294967296, 18446744073709551615] {\nlet left = x as %s; let right = y as %s;\nlet a = (left as u128) & mask; let b = (right as u128) & mask;\n"
            logical kind kind);
        List.iter (fun (operation, expected) ->
            let actual = chosen (Word.binary operation left right) |> Word.render in
            Buffer.add_string body (Printf.sprintf "assert_eq!((%s) as u128, %s);\n" actual expected)) operations;
        List.iter (fun (operation, expected) ->
            let actual = chosen (Word.unary operation left) |> Word.render in
            Buffer.add_string body (Printf.sprintf "assert_eq!((%s) as u128, %s);\n" actual expected))
          Word.[Complement, "(!a) & mask"; Negate_modulo, "a.wrapping_neg() & mask"];
        List.iter (fun (operation, expected) ->
            let actual = chosen (Word.compare operation left right) |> Word.render_predicate in
            Buffer.add_string body (Printf.sprintf "assert_eq!(%s, %s);\n" actual expected))
          Word.[Equal, "a == b"; Less, "a < b"; Less_equal, "a <= b"];
        let nested = chosen (Word.binary Divide_zero_is_zero left right) in
        let nested = chosen (Word.binary Remainder_zero_is_dividend nested left) |> Word.render in
        Buffer.add_string body (Printf.sprintf "assert_eq!((%s) as u128, if a == 0 { 0 } else { (if b == 0 { 0 } else { a / b }) %% a });\n" nested);
        Buffer.add_string body "}}}\n") [1,8; 5,8; 8,8; 12,16; 16,16; 1,32; 5,32; 19,32; 32,32; 5,64; 32,64; 63,64; 64,64];
    Buffer.add_string body "}\n";
    let source = Filename.concat directory "word.rs" in
    Out_channel.with_open_bin source (fun out -> output_string out (Buffer.contents body));
    List.iter (fun optimization ->
        let executable = Filename.concat directory ("word-" ^ optimization) in
        execute (Native_compiler.rust ()) ["--edition=2024"; "-C"; "opt-level=" ^ optimization;
          "-C"; "overflow-checks=yes"; source; "-o"; executable];
        execute executable []) ["0"; "3"])
let () =
  run "Rust unsigned storage rejects unsupported or ambiguous width requests" (fun () ->
      List.iter (fun (logical, physical, narrowing) ->
          check "unsupported request rejected" (Result.is_error (Word.storage
              ~logical_bits:logical ~storage_bits:physical ~narrowing)))
        [0,32,Exact; -1,32,Mask; 33,32,Mask; 32,16,Exact; 64,128,Mask; 4,12,Mask; 9,8,Mask;
         5,32,Exact; 32,32,Mask; 8,8,Mask; 5,8,Exact]);
      check "byte storage selects u8" (Word.rust_type (storage 5 8 Mask) = "::core::primitive::u8"
                                         && Word.rust_type (storage 12 16 Mask) = "::core::primitive::u16");
  run "Rust unsigned inputs and literals normalize at the boundary" (fun () ->
      let small = storage 5 32 Mask and full = storage 64 64 Exact in
      check "raw high bits masked" (input small = "raw & 31u32");
      let left = chosen (Word.input small ~name:"left") and right = chosen (Word.input small ~name:"right") in
      check "operators carry only the parentheses precedence and readability need"
        (Word.render (chosen (Word.binary Add_modulo left right)) = "(left & 31u32).wrapping_add(right & 31u32) & 31u32"
         && Word.render (chosen (Word.binary Bit_xor left right)) = "(left & 31u32) ^ (right & 31u32)"
         && Word.render_predicate (chosen (Word.compare Less left right)) = "(left & 31u32) < (right & 31u32)"
         && Word.render (chosen (Word.binary Divide_zero_is_zero left right))
            = "(left & 31u32).checked_div(right & 31u32).unwrap_or(0u32)");
      check "full width retained" (input full = "raw");
      check "logical width retained" (Word.logical_bits small = 5 && Word.storage_bits small = 32);
      check "backend capability request retained"
        (Word.rust_type (Word.expression_storage (chosen (Word.input small ~name:"raw"))) = "::core::primitive::u32" &&
         Word.narrowing small = Mask && Word.capabilities small = ["rust.unsigned.u32"; "rust.unsigned.mask"]);
      check "literal wraps without host integer overflow"
        (literal full "18446744073709551615" = "18446744073709551615u64" &&
         literal full "18446744073709551616" = "0u64" && literal small "18446744073709551647" = "31u32");
      check "largest accepted decimal input reduces without host overflow"
        (literal full ("1" ^ String.make 4095 '0') = "0u64");
      check "large decimal parsing bounded" (Result.is_error (Word.literal small ~decimal:(String.make 4097 '9')));
      List.iter (fun decimal -> check "malformed decimal rejected"
          (Result.is_error (Word.literal small ~decimal))) [""; "-1"; "+1"; "0xff"; "1_0"; " 1"];
      List.iter (fun name -> check "nonlocal or reserved identifier rejected"
          (Result.is_error (Word.input small ~name))) ["self"; "type"; "a.b"; "x()"; "__graded_word_left"]);
  run "Rust unsigned operations reject mixed widths and bound expanded target trees" (fun () ->
      let value bits physical = chosen (Word.input (storage bits physical Mask) ~name:"raw") in
      let small = value 5 32 in
      List.iter (fun other ->
          check "mixed operand storage refused" (Result.is_error (Word.binary Add_modulo small other));
          check "mixed comparison storage refused" (Result.is_error (Word.compare Equal small other)))
        [value 6 32; value 5 64];
      let rec nest count value = if count = 0 then value else
          nest (count - 1) (chosen (Word.unary Complement value)) in
      check "depth bound enforced" (Result.is_error (Word.unary Complement (nest 63 small)));
      check "predicate root contributes to depth" (Result.is_error (Word.compare Equal (nest 63 small) small));
      let rec duplicate count value = if count = 0 then value else
          duplicate (count - 1) (chosen (Word.binary Add_modulo value value)) in
      check "expanded tree bound enforced"
        (Result.is_error (Word.binary Add_modulo (duplicate 9 small) small));
      check "predicate root contributes to expanded size"
        (Result.is_error (Word.compare Equal (duplicate 9 small) small)));
  run "Rust unsigned operations compile and execute in checked and optimized builds" native;
  finish ()
