[@@@warning "+4"]

type role = Return | Recur | Calls | Results_nil | Results_cons | Settle | Branch | Bind
let role_keyword = function
  | Return -> "return" | Recur -> "recur" | Calls -> "calls" | Results_nil | Results_cons -> "results"
  | Settle -> "settle" | Branch -> "branch"
  | Bind -> "bind"
