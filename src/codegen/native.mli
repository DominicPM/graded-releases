(** Shared native artifacts and compiler commands. Candidates are not byte evidence. *)
type role = Source | Interface | Documentation
type artifact = {path : string; contents : string; role : role}

(** A copy of a sequence or structured value that a generated program makes
    because the value is used again after it is moved. *)
type clone = {
  item : string;  (** The target path of the function making the copy. *)
  value : string;  (** The copied local, as the generated code names it. *)
  kind : string;  (** Its representation, such as [array], [list], [record] or [datatype]. *)
  array : bool;  (** Whether the value is or contains a native array. *)
}
type candidate = {artifacts : artifact list; notices : string list; assumptions : string list;
                  clones : clone list}
type command = {arguments : string list; description : string}

val role_name : role -> string
val clone_json : clone -> Graded_wire.Json.t
