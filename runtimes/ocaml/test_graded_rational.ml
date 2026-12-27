open Graded_rational
let natural n = Option.get (natural_of_integer (Z.of_int n))
let fraction n d = Option.get (make (Z.of_int n) (natural d))
let () =
  let big_natural = Option.get (natural_of_decimal "10000000000000000000000000000000000000000000000000000") in
  assert (natural_of_decimal "-1" = None && natural_of_decimal "" = None);
  assert (equal_natural (Option.get (natural_of_decimal "008")) (natural 8));
  assert (equal_natural (natural_literal "008") (natural 8));
  (* Decimals are canonical when written and read in any spelling with a
     positive denominator; anything else is refused. *)
  assert (natural_decimal big_natural = "10000000000000000000000000000000000000000000000000000");
  assert (integer_decimal (Z.of_int (-12)) = "-12" && Z.equal (integer_of_decimal "-012") (Z.of_int (-12)));
  assert (rational_decimal (fraction (-6) 8) = "-3/4" && rational_decimal (fraction 4 2) = "2");
  assert (equal (rational_of_decimal "-4/6") (fraction (-2) 3) && equal (rational_of_decimal "-7") (fraction (-7) 1));
  List.iter (fun text ->
      match rational_of_decimal text with
      | _ -> failwith ("accepted the decimal " ^ text)
      | exception Invalid_argument _ -> ()) [""; "-"; "1/0"; "1/-2"; "1/"; "/2"; "+1"; "1.5"; "--1"];
  (match integer_of_decimal "1/2" with
   | _ -> failwith "accepted a fraction as an integer"
   | exception Invalid_argument _ -> ());
  assert (equal_natural (natural_of_small max_int) (natural_literal (string_of_int max_int)));
  assert (natural_low_bits (natural 300) = 300L);
  assert (natural_low_bits (natural_literal "18446744073709551615") = -1L);
  assert (natural_low_bits (natural_literal "18446744073709551616") = 0L);
  assert (natural_index (natural 300) = Some 300);
  assert (natural_index (natural_literal "18446744073709551616") = None);
  assert (equal_natural (natural_of_index 7) (natural 7));
  assert (equal_natural (subtract_natural (natural 2) (natural 3)) zero_natural);
  assert (equal_natural (predecessor_natural zero_natural) zero_natural);
  assert (Z.equal (integer_of_natural (subtract_natural big_natural (natural 1))) (Z.pred (integer_of_natural big_natural)));
  assert (Z.equal (integer_of_natural (multiply_natural big_natural (natural 3))) (Z.mul (integer_of_natural big_natural) (Z.of_int 3)));
  let q, r = divide_remainder_natural big_natural zero_natural in
  assert (equal_natural q zero_natural && equal_natural r big_natural);
  let q, r = divide_remainder_natural (natural 13) (natural 5) in
  assert (equal_natural q (natural 2) && equal_natural r (natural 3));
  assert (less_equal_natural big_natural (successor_natural big_natural));
  assert (equal_natural (add_natural (natural 1) (natural 1)) (natural 2));
  assert (natural_of_integer Z.minus_one = None);
  assert (make Z.one (natural 0) = None);
  assert (equal (fraction (-6) 9) (fraction (-2) 3));
  assert (Z.equal (integer_of_natural (denominator (fraction 0 17))) Z.one);
  assert (equal (from_representative (Z.of_int (-2)) (natural 2)) (fraction (-2) 3));
  assert (equal (add (fraction (-2) 3) (fraction 5 7)) (fraction 1 21));
  assert (equal (multiply (fraction (-2) 3) (fraction 5 7)) (fraction (-10) 21));
  assert (equal (subtract (fraction 12 11) (fraction 13 9)) (fraction (-35) 99));
  assert (equal (divide (fraction 1 2) (fraction (-3) 5)) (fraction (-5) 6));
  assert (equal (divide (fraction 1 2) (fraction 0 1)) (fraction 0 1));
  assert (equal (reciprocal (fraction 0 1)) (fraction 0 1));
  assert (less (fraction (-1) 3) (fraction (-1) 4));
  let big = Z.of_string "10000000000000000000000000000000000000000000000000000" in
  assert (less_equal_integer (Z.neg big) Z.zero);
  assert (less_equal_integer big big);
  assert (not (less_equal_integer big (Z.neg big)));
  assert (Z.equal zero_integer Z.zero && Z.equal one_integer Z.one);
  assert (equal_integer big big && not (equal_integer big (Z.neg big)));
  assert (Z.equal (integer_of_natural (magnitude_integer (Z.neg big))) big);
  assert (Z.equal (integer_of_natural (natural_part_integer big)) big);
  assert (Z.equal (integer_of_natural (natural_part_integer (Z.neg big))) Z.zero);
  let seven_halves = from_representative (Z.of_int 14) (natural_of_small 3) in
  assert (Z.equal (floor seven_halves) (Z.of_int 3));
  assert (Z.equal (floor (negate seven_halves)) (Z.of_int (-4)));
  let top, code = lowest_code seven_halves in
  assert (Z.equal top (Z.of_int 7) && Z.equal (integer_of_natural code) Z.one);
  assert (equal (in_lowest_terms seven_halves) seven_halves);
  List.iter (fun a -> List.iter (fun b ->
      let a = Z.of_int a and b = Z.of_int b in
      let eq = euclidean_quotient_integer a b
      and er = euclidean_remainder_integer a b
      and fq = floored_quotient_integer a b
      and fr = floored_remainder_integer a b in
      assert (Z.equal a (Z.add (Z.mul b eq) er));
      assert (Z.equal a (Z.add (Z.mul b fq) fr));
      if Z.equal b Z.zero then begin
        assert (Z.equal eq Z.zero && Z.equal fq Z.zero);
        assert (Z.equal er a && Z.equal fr a)
      end else begin
        assert (Z.sign er >= 0 && Z.compare er (Z.abs b) < 0);
        if Z.sign b > 0 then assert (Z.sign fr >= 0 && Z.compare fr b < 0)
        else assert (Z.compare b fr < 0 && Z.sign fr <= 0)
      end)
    [-5; -2; -1; 0; 1; 2; 5])
    [-13; -7; -1; 0; 1; 7; 13];
  let result = multiply (from_integer big) (fraction 3 2) in
  assert (Z.equal (numerator result) (Z.mul (Z.div big (Z.of_int 2)) (Z.of_int 3)));
  assert (Z.equal (integer_of_natural (denominator result)) Z.one)

exception Cancelled

let scope ?(bits = 64) ?intermediate ?(step = fun () -> ()) action =
  let intermediate = Option.value ~default:(2 * bits + 1) intermediate in
  with_limits ~max_bits:bits ~max_intermediate_bits:intermediate ~step action

let expect_limit action =
  match action () with
  | _ -> failwith "expected exact arithmetic exhaustion"
  | exception Limit_exceeded -> ()

let as_q value = Q.make (numerator value) (integer_of_natural (denominator value))
let sign value = Stdlib.compare value 0

let () =
  (* Compare the bounded cross-cancellation algorithm with the independent
     unbounded Zarith operations, including signs and the total zero inverse. *)
  scope (fun () ->
      for a = -12 to 12 do
        for b = 1 to 7 do
          for c = -5 to 5 do
            for d = 1 to 5 do
              let x = fraction a b and y = fraction c d in
              let qx = Q.make (Z.of_int a) (Z.of_int b)
              and qy = Q.make (Z.of_int c) (Z.of_int d) in
              assert (Q.equal (as_q (add x y)) (Q.add qx qy));
              assert (Q.equal (as_q (subtract x y)) (Q.sub qx qy));
              assert (Q.equal (as_q (multiply x y)) (Q.mul qx qy));
              assert (Q.equal (as_q (divide x y)) (if c = 0 then Q.zero else Q.div qx qy));
              assert (Q.equal (as_q (negate x)) (Q.neg qx));
              assert (sign (compare x y) = sign (Q.compare qx qy));
              assert (equal x y = Q.equal qx qy)
            done
          done
        done
      done);
  (* Cancellation happens before products: the naive numerators and
     denominators need sixteen bits, while every admitted value needs eight. *)
  let x = fraction 255 254 and y = fraction 254 255 in
  scope ~bits:8 ~intermediate:8 (fun () -> assert (equal (multiply x y) one));
  scope ~bits:8 ~intermediate:8 (fun () ->
      assert (equal (add (fraction 1 128) (fraction 1 128)) (fraction 1 64)));
  expect_limit (fun () -> scope ~bits:8 (fun () -> from_integer (Z.shift_left Z.one 20)));
  expect_limit (fun () -> scope ~bits:8 (fun () -> add_integer (Z.of_int 255) Z.one));
  (* The intermediate estimate is intentionally conservative: 128+1 would
     fit eight bits, but its preallocation addition bound needs nine. *)
  expect_limit (fun () -> scope ~bits:8 ~intermediate:8 (fun () -> add_integer (Z.of_int 128) Z.one));
  expect_limit (fun () -> scope ~bits:8 (fun () -> natural_literal "256"));
  expect_limit (fun () -> scope ~bits:8 ~intermediate:8 (fun () -> compare x y));
  let oversized = from_integer (Z.shift_left Z.one 20) in
  expect_limit (fun () -> scope ~bits:8 (fun () -> numerator oversized));
  scope ~bits:8 (fun () ->
      assert (equal (from_representative (Z.of_int 255) (natural 254)) one);
      assert (make Z.one zero_natural = None);
      assert (natural_of_integer Z.minus_one = None);
      let quotient, remainder = divide_remainder_natural (natural 13) (natural 5) in
      assert (equal_natural quotient (natural 2) && equal_natural remainder (natural 3));
      let quotient, remainder = divide_remainder_natural (natural 13) zero_natural in
      assert (equal_natural quotient zero_natural && equal_natural remainder (natural 13));
      assert (Z.equal (euclidean_quotient_integer (Z.of_int (-13)) (Z.of_int 5)) (Z.of_int (-3)));
      assert (Z.equal (euclidean_remainder_integer (Z.of_int (-13)) (Z.of_int 5)) (Z.of_int 2));
      assert (Z.equal (floored_quotient_integer (Z.of_int 13) (Z.of_int (-5))) (Z.of_int (-3)));
      assert (Z.equal (floored_remainder_integer (Z.of_int 13) (Z.of_int (-5))) (Z.of_int (-2)));
      assert (Z.equal (euclidean_remainder_integer (Z.of_int 13) Z.zero) (Z.of_int 13));
      assert (Z.equal (floored_remainder_integer (Z.of_int 13) Z.zero) (Z.of_int 13)));
  expect_limit (fun () -> scope ~bits:8 (fun () ->
      euclidean_remainder_integer (Z.shift_left Z.one 20) Z.zero));
  scope ~bits:1 (fun () ->
      assert (equal_natural (natural_literal "00001") (natural 1));
      assert (natural_of_decimal "" = None && natural_of_decimal "0x1" = None));
  let calls = ref 0 and inner_calls = ref 0 in
  scope ~bits:64 ~step:(fun () -> incr calls) (fun () ->
      let before = !calls in
      expect_limit (fun () -> scope ~bits:8 ~step:(fun () -> incr inner_calls)
          (fun () -> from_integer (Z.of_int 256)));
      (* A nested scope polls its caller's hook as well as its own. *)
      assert (!inner_calls > 0 && !calls > before);
      assert (Z.equal (numerator (from_integer (Z.of_int 256))) (Z.of_int 256)));
  assert (!calls > 0);
  (* An inner scope's own hook can stop what its caller's allows, with the
     fault's own backtrace, and the caller's scope is in force afterwards. *)
  let inner_fault = Failure "inner hook" in
  scope ~bits:64 ~step:(fun () -> ()) (fun () ->
      (match scope ~bits:8 ~step:(fun () -> raise inner_fault) (fun () -> from_integer (Z.of_int 3)) with
       | _ -> assert false
       | exception actual -> assert (actual == inner_fault));
      assert (Z.equal (numerator (from_integer (Z.of_int 256))) (Z.of_int 256)));
  let outer_fault = Failure "outer hook" in
  (match scope ~bits:64 ~step:(fun () -> raise outer_fault) (fun () ->
       scope ~bits:8 ~step:(fun () -> failwith "an inner hook runs after its caller's")
         (fun () -> from_integer (Z.of_int 3))) with
   | _ -> assert false
   | exception actual -> assert (actual == outer_fault));
  (let marker = Failure "backtrace" in
   let[@inline never] raiser () = raise marker in
   Printexc.record_backtrace true;
   match scope ~step:(fun () -> ()) (fun () -> raiser ()) with
   | _ -> assert false
   | exception actual ->
       assert (actual == marker);
       (* The frame that raised it survives the scope's cleanup. *)
       let trace = Printexc.raw_backtrace_to_string (Printexc.get_raw_backtrace ()) in
       let rec contains from = from + 6 <= String.length trace
                               && (String.sub trace from 6 = "raiser" || contains (from + 1)) in
       assert (contains 0));
  (* Caps are validated before either installing a scope or invoking work. *)
  List.iter (fun (bits, intermediate) ->
      match with_limits ~max_bits:bits ~max_intermediate_bits:intermediate
          ~step:(fun () -> failwith "invalid caps installed work") (fun () -> assert false) with
      | _ -> assert false
      | exception Invalid_argument _ -> ()) [0, 1; -1, 1; 8, 7];
  let foreign = Failure "exact arithmetic callback" in
  List.iter (fun error ->
      (match scope ~step:(fun () -> raise error) (fun () -> multiply x y) with
       | _ -> assert false
       | exception actual -> assert (actual == error));
      (* Both the callback and cap have been restored after failure. *)
      assert (equal_natural (natural_literal "65536") (natural 65536)))
    [Cancelled; Out_of_memory; Stack_overflow; foreign];
  let post = ref 0 in
  (match scope ~step:(fun () -> incr post; if !post = 4 then raise Out_of_memory)
      (fun () -> multiply x y) with
   | _ -> assert false
   | exception Out_of_memory -> ());
  assert (equal (multiply x y) one);
  let independent = scope ~bits:1 (fun () ->
      Domain.join (Domain.spawn (fun () -> natural 65536))) in
  assert (equal_natural independent (natural 65536));
  let weak = Weak.create 1 in
  (* The payload must be a local of a real function. Inlined into this
     module's initialisation, which flambda does to a local function used
     once unless told otherwise, it becomes a static field of the module,
     which the collector never frees. *)
  let[@inline never][@local never] capture () =
    let payload = Bytes.make 65536 'x' in
    Weak.set weak 0 (Some payload);
    match scope ~step:(fun () -> ignore (Sys.opaque_identity payload); raise Cancelled)
        (fun () -> multiply x y) with
    | _ -> assert false
    | exception Cancelled -> () in
  capture ();
  Gc.full_major ();
  assert (Weak.get weak 0 = None);
  (* Unconfigured arithmetic must not add a callback closure per operation. *)
  let qx = Q.make Z.one (Z.of_int 2) and qy = Q.make Z.one (Z.of_int 3) in
  let rx = fraction 1 2 and ry = fraction 1 3 in
  let allocated operation =
    Gc.full_major ();
    let before = Gc.allocated_bytes () in
    for _ = 1 to 20000 do ignore (Sys.opaque_identity (operation ())) done;
    Gc.allocated_bytes () -. before in
  let reference = allocated (fun () -> Q.add qx qy)
  and runtime = allocated (fun () -> add rx ry) in
  assert (runtime <= reference +. 1024.)

let () =
  let calls = ref 0 in
  scope ~step:(fun () ->
      incr calls;
      if !calls > 2 then failwith "exact arithmetic recursively invoked its work hook";
      ignore (from_integer Z.one)) (fun () -> ignore (from_integer Z.one));
  assert (!calls = 2);
  (* A callback can tighten magnitude limits, but cannot install a fresh
     polling guard and recursively restart the same outer work hook. *)
  let nested = ref 0 in
  expect_limit (fun () -> scope ~step:(fun () ->
      incr nested;
      if !nested > 1 then failwith "nested exact scope reset the callback guard";
      scope ~bits:1 ~step:(fun () -> assert false)
        (fun () -> ignore (from_integer (Z.of_int 2))))
      (fun () -> ignore (from_integer Z.one)));
  assert (!nested = 1);
  (* Catching a callback fault inside its still-live scope restores polling
     for the following operation, not merely at eventual scope teardown. *)
  let failed = ref false and resumed = ref 0 in
  scope ~step:(fun () ->
      incr resumed;
      if not !failed then (failed := true; raise Cancelled)) (fun () ->
      (match from_integer Z.one with _ -> assert false | exception Cancelled -> ());
      ignore (from_integer Z.one));
  assert (!resumed = 3)

(* The unlimited natural operations agree with the monitored ones at zero,
   the multiplication bound, the largest [int] and the first values beyond
   it, and ignore an installed limits scope. *)
let () =
  let module U = Unlimited in
  let edges = List.map (fun text -> Option.get (natural_of_decimal text)) ["0"; "1"; "2"; "3"; "7"; "2147483647";
      "2147483648"; "4294967296"; string_of_int (max_int - 1); string_of_int max_int; "4611686018427387904";
      "9223372036854775807"; "18446744073709551616"; "10000000000000000000000000000000000000000000000000000"] in
  let agree name fast monitored = if not (equal_natural fast monitored) then failwith ("Unlimited." ^ name) in
  List.iter (fun n ->
      agree "successor_natural" (U.successor_natural n) (successor_natural n);
      agree "predecessor_natural" (U.predecessor_natural n) (predecessor_natural n);
      agree "natural_literal" (U.natural_literal (Z.to_string (integer_of_natural n))) n;
      assert (U.natural_index n = natural_index n && U.natural_slot n = natural_slot n);
      assert (U.natural_low_bits n = natural_low_bits n);
      List.iter (fun m ->
          agree "add_natural" (U.add_natural n m) (add_natural n m);
          agree "subtract_natural" (U.subtract_natural n m) (subtract_natural n m);
          agree "multiply_natural" (U.multiply_natural n m) (multiply_natural n m);
          let quotient, remainder = U.divide_remainder_natural n m
          and monitored_quotient, monitored_remainder = divide_remainder_natural n m in
          agree "divide_remainder_natural" quotient monitored_quotient;
          agree "divide_remainder_natural" remainder monitored_remainder;
          assert (U.equal_natural n m = equal_natural n m);
          assert (U.less_equal_natural n m = less_equal_natural n m)) edges) edges;
  assert (equal_natural (U.natural_of_index max_int) (natural_of_small max_int));
  assert (equal_natural (U.natural_of_small 0) zero_natural);
  let big = Option.get (natural_of_decimal "10000000000000000000000000000000000000000000000000000") in
  let product = with_limits ~max_bits:8 ~max_intermediate_bits:8 ~step:(fun () -> assert false)
      (fun () -> U.multiply_natural big big) in
  assert (Z.equal (integer_of_natural product) (Z.mul (integer_of_natural big) (integer_of_natural big)))

(* The unlimited integer operations agree with Zarith, and the divisions
   with the monitored ones, at every pair of boundary values: zero, small
   values of both signs, the multiplication bound, the square root of the
   largest [int], the extreme [int]s and their neighbours, the first values
   beyond them, values far beyond, and a fixed pseudorandom spread. *)
let () =
  let module U = Unlimited in
  let power n = Z.shift_left Z.one n in
  let centres = [Z.zero; Z.of_int 7; power 31; Z.of_int 3037000499; power 32; Z.of_int max_int;
                 power 62; power 63; power 64; power 128] in
  let edges = List.concat_map (fun centre ->
      List.concat_map (fun offset ->
          let near = Z.add centre (Z.of_int offset) in [near; Z.neg near]) [-2; -1; 0; 1; 2]) centres in
  let state = ref 0x2545F4914F6CDD1D in
  let random () =
    state := !state lxor (!state lsl 13);
    state := !state lxor (!state lsr 7);
    state := !state lxor (!state lsl 17);
    !state in
  let spread = List.init 48 (fun index ->
      let value = random () in
      Z.of_int (if index mod 3 = 0 then value asr 31 else if index mod 3 = 1 then value asr 1 else value)) in
  let edges = Z.of_int min_int :: edges @ spread in
  let fits value = Z.fits_int value = Obj.is_int (Obj.repr value) in
  let agree name actual expected =
    if not (Z.equal actual expected && fits actual) then
      failwith (Printf.sprintf "Unlimited.%s: %s, expected %s" name (Z.to_string actual) (Z.to_string expected)) in
  List.iter (fun a ->
      agree "negate_integer" (U.negate_integer a) (Z.neg a);
      agree "magnitude_integer" (integer_of_natural (U.magnitude_integer a)) (Z.abs a);
      agree "natural_part_integer" (integer_of_natural (U.natural_part_integer a)) (if Z.sign a < 0 then Z.zero else a);
      List.iter (fun b ->
          agree "add_integer" (U.add_integer a b) (Z.add a b);
          agree "multiply_integer" (U.multiply_integer a b) (Z.mul a b);
          agree "euclidean_quotient_integer" (U.euclidean_quotient_integer a b) (euclidean_quotient_integer a b);
          agree "euclidean_remainder_integer" (U.euclidean_remainder_integer a b) (euclidean_remainder_integer a b);
          agree "floored_quotient_integer" (U.floored_quotient_integer a b) (floored_quotient_integer a b);
          agree "floored_remainder_integer" (U.floored_remainder_integer a b) (floored_remainder_integer a b);
          assert (U.equal_integer a b = Z.equal a b);
          assert (U.less_equal_integer a b = (Z.compare a b <= 0))) edges) edges;
  (* The naturals among the same values, against Zarith's own arithmetic. *)
  let naturals = List.filter_map natural_of_integer edges in
  let z = integer_of_natural in
  let natural name actual expected = agree name (z actual) expected in
  (* A natural is reported small exactly when it fits an [int], and then reads back as that [int]. *)
  List.iter (fun n ->
      if natural_is_small n <> Z.fits_int (z n) || U.natural_is_small n <> natural_is_small n then
        failwith ("natural_is_small: " ^ Z.to_string (z n));
      if natural_is_small n && (natural_to_small n <> Z.to_int (z n) || not (Z.equal (z (U.natural_of_small (natural_to_small n))) (z n))) then
        failwith ("natural_to_small: " ^ Z.to_string (z n))) naturals;
  List.iter (fun n ->
      natural "successor_natural" (U.successor_natural n) (Z.succ (z n));
      natural "predecessor_natural" (U.predecessor_natural n) (if Z.equal (z n) Z.zero then Z.zero else Z.pred (z n));
      List.iter (fun m ->
          natural "add_natural" (U.add_natural n m) (Z.add (z n) (z m));
          natural "subtract_natural" (U.subtract_natural n m)
            (if Z.compare (z n) (z m) <= 0 then Z.zero else Z.sub (z n) (z m));
          natural "multiply_natural" (U.multiply_natural n m) (Z.mul (z n) (z m));
          let quotient, remainder = U.divide_remainder_natural n m in
          let expected_quotient, expected_remainder =
            if Z.equal (z m) Z.zero then Z.zero, z n else Z.ediv_rem (z n) (z m) in
          natural "divide_remainder_natural" quotient expected_quotient;
          natural "divide_remainder_natural" remainder expected_remainder) naturals) naturals

(* The unlimited rational operations agree with Zarith's, in lowest terms and
   with every part that fits in an [int] unboxed, on every pair of fractions
   whose parts range over boundary values: zero, small values of both signs,
   the fast-path bound 2^30 and its neighbours, the extreme [int]s, and
   values far beyond. *)
let () =
  let module U = Unlimited in
  let power n = Z.shift_left Z.one n in
  let parts = List.concat_map (fun centre ->
      List.map (fun offset -> Z.add centre (Z.of_int offset)) [-1; 0; 1])
      [Z.of_int 1; Z.of_int 6; power 30; Z.of_int max_int; power 64] in
  let numerators = Z.zero :: List.concat_map (fun part -> [part; Z.neg part]) parts in
  let denominators = List.filter (fun part -> Z.sign part > 0) parts in
  let rational q = Option.get (make q.Q.num (Option.get (natural_of_integer q.Q.den))) in
  let values = List.concat_map (fun n -> List.map (fun d -> Q.make n d) denominators) numerators in
  let fits value = Z.fits_int value = Obj.is_int (Obj.repr value) in
  let agree name actual expected =
    let numerator = numerator actual and denominator = integer_of_natural (denominator actual) in
    if not (Z.equal numerator expected.Q.num && Z.equal denominator expected.Q.den
            && fits numerator && fits denominator) then
      failwith (Printf.sprintf "Unlimited.%s: %s/%s, expected %s" name (Z.to_string numerator)
                  (Z.to_string denominator) (Q.to_string expected)) in
  let inverse value = if Q.equal value Q.zero then Q.zero else Q.inv value in
  List.iter (fun a ->
      let x = rational a in
      agree "negate" (U.negate x) (Q.neg a);
      agree "reciprocal" (U.reciprocal x) (inverse a);
      if not (Z.equal (U.floor x) (Z.fdiv a.Q.num a.Q.den)) then failwith "Unlimited.floor";
      List.iter (fun b ->
          let y = rational b in
          agree "add" (U.add x y) (Q.add a b);
          agree "subtract" (U.subtract x y) (Q.sub a b);
          agree "multiply" (U.multiply x y) (Q.mul a b);
          agree "divide" (U.divide x y) (Q.mul a (inverse b));
          assert (sign (U.compare x y) = sign (Q.compare a b));
          assert (U.equal x y = Q.equal a b);
          assert (U.less x y = Q.lt a b);
          assert (U.less_equal x y = Q.leq a b)) values) values
