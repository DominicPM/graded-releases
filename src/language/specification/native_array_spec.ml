[@@@warning "+4"]

type role = Index | Length | Update | Push | Make | Fold
let role_keyword = function
  | Index -> "index" | Length -> "length" | Update -> "update" | Push -> "push" | Make -> "make" | Fold -> "fold"
let roles = [Index; Length; Update; Push; Make; Fold]
