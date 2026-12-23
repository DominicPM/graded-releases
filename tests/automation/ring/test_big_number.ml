(* The arbitrary-precision numbers the ring method computes coefficients
   with: agreement with machine integers where those suffice, the algebraic
   identities of the operations at sizes beyond them, and decimal reading and
   writing of numbers of any length. *)

open Graded
open Check

module Gmp = Z
module N = Big_natural
module Z = Big_integer

(* A fixed pseudo-random sequence of non-negative integers, from a linear
   congruential generator, so that a failure reproduces. *)
let samples =
  let state = ref 12345 in
  let next () =
    state := (!state * 1103515245 + 12345) land 0x3FFFFFFF;
    !state in
  List.init 40 (fun i -> (next () lsl (i mod 20)) land max_int)

let natural_string n = N.to_string n

let () =
  run "bounded coefficient operations preserve exact arithmetic and restore scopes" (fun () ->
      let x = N.sub (N.pow (N.of_int 2) 127) N.one in
      let y = N.add (N.pow (N.of_int 2) 65) (N.of_int 19) in
      let expected = N.divmod (N.mul x y) x in
      let ticks = ref 0 in
      let actual = N.with_limits ~max_bits:256 ~step:(fun () -> incr ticks) (fun () ->
          let product = N.mul x y in
          check "bounded decimal conversion remains exact" (N.equal (N.of_string (N.to_string product)) product);
          N.divmod product x) in
      check "bounded long division returns the same canonical quotient and remainder" (actual = expected);
      check "the actual arithmetic invokes its work callback" (!ticks > 0);
      let before = !ticks in
      ignore (N.mul x y);
      check "a completed scope retains no callback" (!ticks = before);
      List.iter (fun error ->
          let caught = match N.with_limits ~max_bits:256 ~step:(fun () -> raise error)
              (fun () -> N.mul x y) with
            | _ -> false | exception actual -> actual == error in
          check "callback exceptions preserve their identity" caught;
          check "callback faults restore unbounded arithmetic" (N.equal (N.mul x y) (N.mul y x)))
        [Out_of_memory; Stack_overflow; Exit; Failure "coefficient callback"]);
  run "coefficient limits refuse growing operands and results before large allocation" (fun () ->
      let limited action = match N.with_limits ~max_bits:64 ~step:ignore action with
        | _ -> false | exception N.Limit_exceeded -> true in
      let wide = N.pow (N.of_int 2) 127 in
      let edge = N.sub (N.pow (N.of_int 2) 64) N.one in
      check "an already oversized operand is refused even for a zero result" (limited (fun () -> N.mul wide N.zero));
      check "a carry beyond the exact bit bound is refused" (limited (fun () -> N.add edge N.one));
      check "multiplication checks prospective scratch size" (limited (fun () -> N.mul edge edge));
      check "repeated squaring cannot outrun the bit cap" (limited (fun () -> N.pow (N.of_int 2) max_int));
      check "oversized binary input is refused before allocating its limb array"
        (limited (fun () -> N.of_bits (List.init 65 (fun _ -> false))));
      check "the largest permitted coefficient remains usable"
        (N.with_limits ~max_bits:64 ~step:ignore (fun () -> N.equal (N.add edge N.zero) edge));
      invalid_with "nonpositive coefficient allowance" "Big_natural.with_limits: nonpositive bit limit"
        (fun () -> N.with_limits ~max_bits:0 ~step:ignore (fun () -> ())));
  run "nested coefficient scopes cannot relax their caller's allowance" (fun () ->
      let outer = ref 0 and inner = ref 0 in
      N.with_limits ~max_bits:8 ~step:(fun () -> incr outer) (fun () ->
          let limited = match N.with_limits ~max_bits:256 ~step:(fun () -> incr inner)
              (fun () -> N.of_int 256) with
            | _ -> false | exception N.Limit_exceeded -> true in
          check "the tighter outer bit cap survives a nested scope" limited;
          check "both enclosing and nested callbacks run" (!outer > 0 && !inner > 0);
          let saved = !inner in
          ignore (N.of_int 127);
          check "the inner callback is removed on refusal" (!inner = saved)));
  run "long coefficient loops poll during arithmetic rather than only at entry" (fun () ->
      let wide = N.sub (N.pow (N.of_int 2) 4096) N.one in
      let ticks = ref 0 in
      let stopped = match N.with_limits ~max_bits:8192
          ~step:(fun () -> incr ticks; if !ticks = 12 then raise Exit)
          (fun () -> N.mul wide wide) with
        | _ -> false | exception Exit -> true in
      check "schoolbook multiplication is interrupted within its limb loops" (stopped && !ticks = 12));
  run "coefficient callbacks can format diagnostics without recursive polling" (fun () ->
      let ticks = ref 0 in
      let callback () = incr ticks; check "diagnostic formatting remains exact" (N.to_string N.one = "1") in
      let result = N.with_limits ~max_bits:64 ~step:callback (fun () -> N.add N.one N.one) in
      check "the original arithmetic still completes" (N.to_int result = Some 2 && !ticks > 0));
  run "naturals agree with machine integers" (fun () ->
      List.iter (fun a ->
          check (Printf.sprintf "of_int and to_int %d" a) (N.to_int (N.of_int a) = Some a);
          check (Printf.sprintf "decimal %d" a) (natural_string (N.of_int a) = string_of_int a))
        samples;
      let small = List.map (fun a -> a land 0xFFFFFFF) samples in
      List.iter (fun a ->
          List.iter (fun b ->
              let x = N.of_int a and y = N.of_int b in
              let pair = Printf.sprintf " of %d and %d" a b in
              check ("sum" ^ pair) (N.to_int (N.add x y) = Some (a + b));
              check ("product" ^ pair) (N.to_int (N.mul x y) = Some (a * b));
              check ("comparison" ^ pair) (N.compare x y = Int.compare a b);
              if b > 0 then begin
                let q, r = N.divmod x y in
                check ("quotient" ^ pair) (N.to_int q = Some (a / b));
                check ("remainder" ^ pair) (N.to_int r = Some (a mod b))
              end;
              if a >= b then check ("difference" ^ pair) (N.to_int (N.sub x y) = Some (a - b)))
            (List.filteri (fun i _ -> i < 12) small))
        (List.filteri (fun i _ -> i < 12) small));
  run "the normal form has no leading zero" (fun () ->
      check "zero has no digits" (List.is_empty (N.bits N.zero) && List.is_empty (N.bits (N.of_int 0)));
      check "sub normalises" (N.sub (N.of_int 5) (N.of_int 5) = N.zero);
      check "divmod normalises" (fst (N.divmod (N.of_int 3) (N.of_int 7)) = N.zero);
      check "a difference of wide numbers is structurally small"
        (N.sub (N.pow (N.of_int 2) 200) (N.sub (N.pow (N.of_int 2) 200) N.one) = N.one);
      check "half of one" (N.half N.one = N.zero);
      check "half of six" (N.half (N.of_int 6) = N.of_int 3);
      check "evenness" (N.is_even N.zero && N.is_even (N.of_int 6) && not (N.is_even (N.of_int 7))));
  run "numbers beyond machine integers" (fun () ->
      let two_64 = N.pow (N.of_int 2) 64 in
      let two_128 = N.pow (N.of_int 2) 128 in
      check_eq "two to the 64" ~show:Fun.id "18446744073709551616" (natural_string two_64);
      check_eq "two to the 128" ~show:Fun.id "340282366920938463463374607431768211456" (natural_string two_128);
      check "square" (N.equal (N.mul two_64 two_64) two_128);
      check "no machine integer" (N.to_int two_64 = None && N.to_int (N.of_int max_int) = Some max_int);
      let all_ones = N.sub two_128 N.one in
      check_eq "all ones" ~show:Fun.id "340282366920938463463374607431768211455" (natural_string all_ones);
      check "all ones plus one" (N.equal (N.add all_ones N.one) two_128);
      let q, r = N.divmod (N.mul all_ones all_ones) two_128 in
      check "quotient of a square by the modulus" (N.equal q (N.sub two_128 (N.of_int 2)));
      check "remainder of a square by the modulus" (N.equal r N.one);
      check "gcd" (N.equal (N.gcd two_128 (N.mul two_64 (N.of_int 3))) two_64);
      check "decimal round trip"
        (N.equal (N.of_string "123456789012345678901234567890123456789") (N.of_string (natural_string (N.of_string "123456789012345678901234567890123456789"))));
      check_eq "decimal reading" ~show:Fun.id "123456789012345678901234567890123456789"
        (natural_string (N.of_string "00123456789012345678901234567890123456789"));
      check_eq "zero prints" ~show:Fun.id "0" (natural_string N.zero));
  run "binary digits" (fun () ->
      check "six" (N.bits (N.of_int 6) = [ false; true; true ]);
      check "trailing zeros are dropped" (N.equal (N.of_bits [ true; false; false ]) N.one);
      check "lengths" (N.bit_length N.zero = 0 && N.bit_length (N.pow (N.of_int 2) 64) = 65);
      List.iter (fun a ->
          let n = N.mul (N.of_int a) (N.pow (N.of_int 3) 40) in
          check (Printf.sprintf "round trip through the digits of %d times 3^40" a) (N.equal (N.of_bits (N.bits n)) n);
          check (Printf.sprintf "length of the digits of %d times 3^40" a) (List.length (N.bits n) = N.bit_length n))
        samples);
  run "long division agrees with multiplication" (fun () ->
      (* Wide dividends and divisors of several limbs, among them divisors
         whose top limb is barely set and limbs at the base's edge, where the
         estimated quotient digit is too large and is corrected. *)
      let wide a k = N.add (N.mul (N.of_int a) (N.pow (N.of_int 2) k)) (N.of_int (a lxor 0x2AAAAAAA)) in
      let edge = N.sub (N.pow (N.of_int 2) 90) N.one in
      let divisors = edge :: N.add (N.pow (N.of_int 2) 60) N.one :: N.pow (N.of_int 2) 31
                     :: List.map (fun a -> wide (a lor 1) 37) (List.filteri (fun i _ -> i < 10) samples) in
      let dividends = N.mul edge edge :: N.pow (N.of_int 3) 120
                      :: List.map (fun a -> N.mul (wide a 70) (wide (a + 7) 53)) (List.filteri (fun i _ -> i < 10) samples) in
      List.iter (fun a ->
          List.iter (fun b ->
              let q, r = N.divmod a b in
              let pair = Printf.sprintf " for %s divided by %s" (N.to_string a) (N.to_string b) in
              check ("a = q b + r" ^ pair) (N.equal a (N.add (N.mul q b) r));
              check ("r < b" ^ pair) (N.compare r b < 0))
            divisors)
        dividends);
  run "integers divide toward the floor and the ceiling" (fun () ->
      let cases = [ (7, 2, 3, 4); (-7, 2, -4, -3); (6, 3, 2, 2); (-6, 3, -2, -2); (0, 5, 0, 0); (-1, 5, -1, 0) ] in
      List.iter (fun (a, b, floor, ceiling) ->
          check (Printf.sprintf "floor %d / %d" a b) (Z.to_int (Z.floor_div (Z.of_int a) (Z.of_int b)) = Some floor);
          check (Printf.sprintf "ceiling %d / %d" a b) (Z.to_int (Z.ceil_div (Z.of_int a) (Z.of_int b)) = Some ceiling))
        cases;
      let two_100 = Z.of_natural (N.pow (N.of_int 2) 100) in
      check "wide floor" (Z.equal (Z.floor_div (Z.neg (Z.add two_100 Z.one)) two_100) (Z.of_int (-2)));
      check "wide ceiling" (Z.equal (Z.ceil_div (Z.add two_100 Z.one) two_100) (Z.of_int 2));
      check "gcd of signs" (Z.equal (Z.gcd (Z.of_int (-12)) (Z.of_int 18)) (Z.of_int 6));
      invalid_with "a divisor that is not positive" "Big_integer.floor_div: the divisor is not positive"
        (fun () -> Z.floor_div Z.one Z.zero));
  run "equal numbers hash alike, and high digits count" (fun () ->
      let two_200 = N.pow (N.of_int 2) 200 in
      check "naturals" (N.hash (N.add two_200 N.one) = N.hash (N.add N.one two_200));
      check "high digits" (N.hash two_200 <> N.hash (N.pow (N.of_int 2) 230));
      check "integers" (Z.hash (Z.of_natural two_200) = Z.hash (Z.add (Z.of_natural two_200) Z.zero)));
  run "malformed operations are refused" (fun () ->
      invalid_with "negative" "Big_natural.of_int: negative" (fun () -> N.of_int (-1));
      invalid_with "subtraction below zero" "Big_natural.sub" (fun () -> N.sub N.one (N.of_int 2));
      check "division by zero" (match N.divmod N.one N.zero with _ -> false | exception Division_by_zero -> true);
      fails_with "decimal digits" "Big_natural.of_string: not a decimal digit" (fun () -> N.of_string "12x");
      fails_with "no digits" "Big_natural.of_string: no digits" (fun () -> N.of_string ""));
  run "integers agree with machine integers" (fun () ->
      let signed = List.concat_map (fun a -> let a = a land 0xFFFFFFF in [ a; - a ]) (List.filteri (fun i _ -> i < 10) samples) in
      List.iter (fun a ->
          check (Printf.sprintf "round trip of %d" a) (Z.to_int (Z.of_int a) = Some a);
          check (Printf.sprintf "decimal of %d" a) (Z.to_string (Z.of_int a) = string_of_int a);
          check (Printf.sprintf "sign of %d" a) (Z.sign (Z.of_int a) = Int.compare a 0);
          List.iter (fun b ->
              let x = Z.of_int a and y = Z.of_int b in
              let pair = Printf.sprintf " of %d and %d" a b in
              check ("sum" ^ pair) (Z.to_int (Z.add x y) = Some (a + b));
              check ("difference" ^ pair) (Z.to_int (Z.sub x y) = Some (a - b));
              check ("product" ^ pair) (Z.to_int (Z.mul x y) = Some (a * b));
              check ("comparison" ^ pair) (Z.compare x y = Int.compare a b);
              check ("exact quotient" ^ pair)
                (match Z.quotient_exact x y with
                 | Some q -> b <> 0 && a mod b = 0 && Z.to_int q = Some (a / b)
                 | None -> b = 0 || a mod b <> 0))
            signed)
        signed;
      check "min_int" (Z.to_int (Z.of_int min_int) = Some min_int));
  run "products around the machine fast path's bound are exact" (fun () ->
      let edge = (1 lsl 31) - 1 in
      List.iter (fun (a, b, expected) ->
          let product = Z.mul (Z.of_int a) (Z.of_int b) in
          check (Printf.sprintf "%d times %d" a b) (Z.to_string product = expected);
          check (Printf.sprintf "%d times %d is the product's equal" a b)
            (Z.equal product (Z.mul (Z.of_int b) (Z.of_int a))))
        [edge, edge, string_of_int (edge * edge);
         edge, - edge, string_of_int (- (edge * edge));
         1 lsl 30, 1 lsl 30, string_of_int (1 lsl 60);
         1 lsl 31, 1 lsl 30, string_of_int (1 lsl 61);
         1 lsl 31, 1 lsl 31, "4611686018427387904";
         - (1 lsl 31), 1 lsl 31, "-4611686018427387904";
         1 lsl 31, 1 lsl 32, "9223372036854775808"];
      check "equal compares by value across the small and large forms"
        (Z.equal (Z.mul (Z.of_int (1 lsl 31)) (Z.of_int (1 lsl 31))) (Z.add (Z.of_int max_int) Z.one)
         && not (Z.equal (Z.of_int max_int) (Z.add (Z.of_int max_int) Z.one))
         && not (Z.equal (Z.of_int 1) (Z.of_int (-1)))
         && not (Z.is_zero (Z.add (Z.of_int max_int) Z.one))));
  run "integers have one form" (fun () ->
      check "negative zero" (Z.equal (Z.neg Z.zero) Z.zero && Z.equal (Z.of_int 0) (Z.sub Z.one Z.one));
      check "cancelling" (Z.equal (Z.add (Z.of_int (-7)) (Z.of_int 7)) Z.zero);
      check "abs" (Z.equal (Z.abs (Z.of_int (-9))) (Z.of_int 9));
      check "flags" (Z.is_negative (Z.of_int (-1)) && not (Z.is_negative Z.zero) && Z.is_one Z.one && not (Z.is_one (Z.of_int (-1)))));
  run "conversions to and from Zarith keep the value and charge each limb" (fun () ->
      let values = [ Z.zero; Z.one; Z.neg Z.one; Z.of_int max_int; Z.of_int min_int; Z.of_int (min_int + 1);
                     Z.of_natural (N.pow (N.of_int 2) 62); Z.neg (Z.of_natural (N.pow (N.of_int 2) 62));
                     Z.of_natural (N.sub (N.pow (N.of_int 2) 300) N.one); Z.neg (Z.of_natural (N.pow (N.of_int 3) 200)) ]
                   @ List.map Z.of_int samples in
      List.iter (fun value ->
          let decimal = Z.to_string value in
          let charges = ref 0 in
          let converted = Z.to_z ~step:(fun () -> incr charges) value in
          check ("to Zarith keeps " ^ decimal) (Gmp.to_string converted = decimal);
          (* A machine integer is one charge; any other, one per limb. *)
          let expected = match Z.to_int value with
            | Some n when n <> min_int -> 1
            | Some _ | None -> (N.bit_length (Z.magnitude value) + 29) / 30 in
          check ("to Zarith charges each limb of " ^ decimal) (!charges = expected);
          let back = Z.of_z ~step:ignore converted in
          check ("from Zarith restores " ^ decimal) (Z.equal back value && back = value)) values;
      (* A limb starts at any of four offsets within a byte. *)
      for bits = 1 to 250 do
        List.iter (fun value ->
            let natural = N.of_z ~step:ignore value in
            check (Printf.sprintf "%d bits survive the conversion both ways" bits)
              (N.to_string natural = Gmp.to_string value && Gmp.equal (N.to_z ~step:ignore natural) value))
          [Gmp.pred (Gmp.shift_left Gmp.one bits); Gmp.shift_left Gmp.one (bits - 1);
           Gmp.div (Gmp.shift_left Gmp.one bits) (Gmp.of_int 3)]
      done;
      invalid_with "a negative Zarith number is no natural"
        "Big_natural.of_z: negative"
        (fun () -> N.of_z ~step:ignore (Gmp.of_int (-1)));
      check "a Zarith number beyond the coefficient allowance is refused before its limbs are made"
        (match N.with_limits ~max_bits:64 ~step:ignore (fun () -> N.of_z ~step:ignore (Gmp.shift_left Gmp.one 200)) with
         | _ -> false | exception N.Limit_exceeded -> true));
  run "residues wrap negative values" (fun () ->
      let m = N.of_int 256 in
      let residue a = N.to_int (Z.residue (Z.of_int a) m) in
      check "positive" (residue 1000 = Some 232);
      check "multiple" (residue 512 = Some 0);
      check "negative" (residue (-1) = Some 255);
      check "negative multiple" (residue (-256) = Some 0);
      check "negative beyond" (residue (-257) = Some 255);
      let two_128 = N.pow (N.of_int 2) 128 in
      check "wide" (N.equal (Z.residue (Z.neg Z.one) two_128) (N.sub two_128 N.one));
      let big = Z.mul (Z.of_natural two_128) (Z.of_natural two_128) in
      check "wide multiple" (N.is_zero (Z.residue big two_128)));
  finish ()
