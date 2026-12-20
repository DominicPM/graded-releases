(** Binary tries keyed by positive numbers, and their Graded literals.

    A trie is a binary tree whose nodes may hold a value, numbered as a
    binary heap: the root holds the key 1, and the node holding the key [k]
    has the children holding [2k], on the left, and [2k + 1], on the right.
    The key of a node is so the path to it, most significant digit first:
    after the leading 1, a 0 goes left and a 1 goes right. A subtree that
    holds no value is a leaf. *)

(** A trie with values of type ['a]. *)
type 'a t = Leaf | Node of 'a t * 'a option * 'a t

(** [of_list entries] is the trie holding each [(key, value)] of [entries].
    It fails with [Invalid_argument] on a key below 1 or a repeated key. *)
val of_list : (int * 'a) list -> 'a t

(** [subtrie trie key] is the subtree whose root holds [key]. *)
val subtrie : 'a t -> int -> 'a t

(** [replace trie key replacement] is [trie] with the subtree whose root
    holds [key] replaced by [replacement]. *)
val replace : 'a t -> int -> 'a t -> 'a t

(** The Graded names a literal is written with. *)
type names = {
  leaf : string;  (** The empty tree, as [Leaf]. *)
  node : string;  (** The tree constructor, as [Node]. *)
  just : string;  (** A present value, as [Just]. *)
  nothing : string;  (** An absent value, as [Nothing]. *)
}

(** [literal names ~root ~value ~comment trie] is the Graded term of [trie],
    the subtree whose root holds the key [root] (1 for a whole trie), as
    lines indented relative to the first. [value key v] gives the lines of
    the value [v] held at [key], indented relative to its first line, which
    {!literal} wraps in [Just (…)], parenthesising it unless it is a single
    name or group. [comment key] is the text of a comment put on a line of
    its own before the value held at [key], if any. A node with no comment
    inside it that fits in 64 columns is written on one line; otherwise its
    children and its value are on lines of their own, two columns further
    in. With [cut], a subtree below the root that holds a value and whose
    root's key [cut] names is written as that name instead, as when it is
    defined on its own.
    *)
val literal :
  ?cut:(int -> string option) ->
  names ->
  root:int ->
  value:(int -> 'a -> string list) ->
  comment:(int -> string option) ->
  'a t ->
  string list

(** [indent prefix lines] is [lines], each but the empty ones prefixed by [prefix]. *)
val indent : string -> string list -> string list

(** [parenthesise lines] is [lines] in parentheses: the first line that is
    not a comment begins with [(] and the last line ends with [)]. *)
val parenthesise : string list -> string list
