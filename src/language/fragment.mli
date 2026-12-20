(** Where a fragment of mathematics or facts ends inside the outer syntax:
    the one bracket and term-construct scanner that theory commands, proof
    texts, local statements, fact expressions and declarations share.

    A scan reads spellings by index, from a start, until a stop that is
    outside every bracket and term construct. Parentheses and braces always
    pair; square brackets pair only when asked for, and then only outside
    parentheses and braces, since notation may leave them unpaired, as the
    interval [\]a, b\[] does ({!Keywords.bracket}). A term construct, [if …
    then … else], [case … of] or [let … in], is passed over whole, so a stop
    word inside one, such as its [then], ends nothing; and once [case … of]
    is passed outside brackets the bars that follow are its arms, which the
    stop is told. *)

type ending =
  | Stopped of int
      (** At this index, a stop or (with [unmatched_stops]) a closing
          bracket that nothing opened; or the end of the spellings. *)
  | Unclosed of { opener : int; closing : string; stop : int }
      (** The spellings ended, at [stop], inside the bracket opened at
          [opener], which wanted [closing]. *)
  | Unexpected of int
      (** A closing bracket at this index that closes nothing open. *)

val scan :
  ?squares:bool -> ?constructs:bool -> ?unmatched_stops:bool -> ?visit:(int -> unit) -> ?cancelled:(unit -> bool) ->
  spelling:(int -> string option) -> stop:(arms:bool -> int -> bool) -> int -> ending
(** [scan ~spelling ~stop start]. [spelling i] is [None] past the last
    spelling. [stop ~arms i] is asked only outside brackets and constructs,
    and before the spelling is taken as a bracket, so a closing bracket may
    itself stop a scan. [constructs] (default [true]) passes over term
    constructs; [unmatched_stops] (default [false]) makes a closing bracket
    that nothing opened a stop rather than {!Unexpected}. [visit i] is
    called for each spelling outside brackets that does not stop the scan,
    before it is passed. [cancelled] is checked throughout the scan, including
    while reading a nested construct. *)

