[@@@warning "+4"]

type presentation =
  | Boolean of {falsity : Kernel.term; truth : Kernel.term; reflection : Kernel.term}
  | Option of {none : Kernel.term; some : Kernel.term}
  | List of {nil : Kernel.term; cons : Kernel.term}
  | Tuple of {constructor : Kernel.term}
type target = {backend : string; origin : Source.range option}
type connective = Conjunction | Disjunction
type scan = Exists | For_all
type operation = Connective of connective | Scan of scan | Alternative
let connectives = [Conjunction; Disjunction]
let scans = [Exists; For_all]
let keyword = function
  | Connective Conjunction -> "conjunction" | Connective Disjunction -> "disjunction"
  | Scan Exists -> "exists" | Scan For_all -> "for_all" | Alternative -> "or_else"
let kind = function Boolean _ -> "boolean" | Option _ -> "option" | List _ -> "list" | Tuple _ -> "tuple"
