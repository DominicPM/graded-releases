(** The constraints of Arm's Features.json.

    Features.json lists the parameters of the architecture, each a feature
    ([FEAT_LSE]) or an architecture version ([v8Ap1]), with the constraints
    that every implementation satisfies. A constraint is a Boolean
    expression. The {e feature constraints} mention only features and
    versions: [FEAT_LSE ==> v8Ap0] says that implementing FEAT_LSE requires
    Armv8.0, and [v8Ap1 ==> FEAT_LSE] that Armv8.1 makes it mandatory. The
    other constraints also compare the fields of ID registers with numbers;
    they belong to the implementation, not to the feature set, and are kept
    unparsed here, each with what it implies of features and versions alone:
    [FEAT_A ==> (FEAT_B && ID.f >= 2)] implies [FEAT_A ==> FEAT_B]. *)

(** A feature constraint. *)
type expression =
  | Feature of string  (** A feature or version, by its Arm name. *)
  | Constant of bool
  | Not of expression
  | And of expression * expression
  | Or of expression * expression
  | Implies of expression * expression
  | Equivalent of expression * expression

(** A constraint of a parameter. *)
type constraint_ =
  | Features of expression  (** A constraint on features and versions alone. *)
  | Implementation of { source : Yojson.Safe.t; consequence : expression option }
      (** A constraint that also mentions ID register fields, as written in
          Features.json, with a constraint on features and versions alone
          that follows from it, if it implies one that does not always hold.
          The consequence treats each comparison of fields as an unknown
          truth value, so it follows from the constraint whatever the fields
          are, but need not be the strongest such constraint. *)

(** A parameter with its constraints, in file order. *)
type parameter = { name : string; constraints : constraint_ list }

(** A Features.json file. *)
type file = {
  release : string;  (** The release, such as [2026-09_rel]. *)
  parameters : parameter list;  (** The parameters, in file order. *)
  global : constraint_ list;
      (** The constraints outside any parameter, without the trivial
          [true]. *)
}

(** Read a Features.json file. [known] tells which identifiers name
    features or versions: an expression over them alone is a feature
    constraint. A constraint with a structurally valid field reference is retained as
    an implementation constraint. Unknown feature identifiers, unsupported
    operators and malformed nodes fail with a description of the offending
    node, including when they occur inside an implementation constraint, and
    a file that is not JSON fails with its path and the parser's reason. All
    of these raise [Failure]. *)
val load : known:(string -> bool) -> string -> file
