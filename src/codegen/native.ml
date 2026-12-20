[@@@warning "+4"]

type role = Source | Interface | Documentation
type artifact = {path : string; contents : string; role : role}
type clone = {item : string; value : string; kind : string; array : bool}
type candidate = {artifacts : artifact list; notices : string list; assumptions : string list;
                  clones : clone list}
type command = {arguments : string list; description : string}
let role_name = function Source -> "source" | Interface -> "interface" | Documentation -> "documentation"
let clone_json clone = Graded_wire.Json.(Object ["item", String clone.item; "value", String clone.value;
  "kind", String clone.kind; "array", Bool clone.array])
