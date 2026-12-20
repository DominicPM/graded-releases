[@@@warning "+4"]

type role = Addition | Subtraction | Multiplication | Equality | Comparison | Division | Numeral
let role_keyword = function
  | Addition -> "addition" | Subtraction -> "subtraction" | Multiplication -> "multiplication"
  | Equality -> "equality" | Comparison -> "comparison" | Division -> "division" | Numeral -> "numeral"
let roles = [Addition; Subtraction; Multiplication; Equality; Comparison; Division; Numeral]
