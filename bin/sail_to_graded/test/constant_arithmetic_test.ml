let expect expected actual =
  if actual <> expected then failwith "unexpected natural constant arithmetic"

let () =
  expect (Some "2305843009213693952") (Constant_arithmetic.power_of_two "61");
  expect (Some "4611686018427387904") (Constant_arithmetic.power_of_two "62");
  expect None (Constant_arithmetic.power_of_two "63");
  expect None (Constant_arithmetic.power_of_two "-1");
  expect (Some "4611686018427387904") (Constant_arithmetic.add "4611686018427387903" "1");
  expect (Some "1000000000000000000000000000001")
    (Constant_arithmetic.add "1000000000000000000000000000000" "1");
  expect (Some "0") (Constant_arithmetic.subtract "1" "4611686018427387904");
  expect (Some "4611686018427387903")
    (Constant_arithmetic.subtract "4611686018427387904" "1");
  expect None (Constant_arithmetic.add "-1" "2");
  expect None (Constant_arithmetic.add "not_a_numeral" "2");
  expect (Some max_int) (Constant_arithmetic.nonnegative_int (string_of_int max_int));
  let beyond = Option.get (Constant_arithmetic.add (string_of_int max_int) "1") in
  expect None (Constant_arithmetic.nonnegative_int beyond);
  expect None (Constant_arithmetic.nonnegative_int "-1")
