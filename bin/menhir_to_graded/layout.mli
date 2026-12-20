(** Laying out long generated lines. *)

(** [items ~first ~indent ~width ~separator ~last parts] is the text [first]
    followed by [parts], each but the last ended by [separator] and the last
    by [last]. Parts are separated by a space, or by a newline and [indent]
    when the next part would pass [width] columns, counted from the last
    line of [first]. The result ends in no newline. *)
val items : first:string -> indent:string -> width:int -> separator:string -> last:string -> string list -> string

(** The number of characters of a UTF-8 text. *)
val length : string -> int
