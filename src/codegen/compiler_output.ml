[@@@warning "+4"]

module J = Graded_wire.Json
let hex bytes =
  let digits = "0123456789abcdef" in
  String.init (2 * String.length bytes) (fun index ->
      let byte = Char.code bytes.[index / 2] in
      digits.[if index mod 2 = 0 then byte lsr 4 else byte land 15])
let fields bytes =
  let valid = String.is_valid_utf_8 bytes in
  ["output", J.String (Graded.Text.repair bytes);
   "outputByteCount", J.integer (String.length bytes);
   "outputUtf8Valid", J.Bool valid;
   "outputBytesHex", if valid then J.Null else J.String (hex bytes)]
let diagnostic bytes =
  if String.is_valid_utf_8 bytes then bytes
  else Graded.Text.repair bytes ^ "\n[original output bytes, hexadecimal: " ^ hex bytes ^ "]"
