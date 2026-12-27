(** The well-formedness of the Rust intermediate form, checked before it is
    serialised.

    The form is deliberately loose: a path or a literal is a string, a call or
    a construction takes a list of any length, and the type of an expression is
    not recorded. Lowering and the ownership pass keep the invariants below;
    this pass states them, so that a defect of either is refused with the name
    of the generated item and of its source declaration, rather than published
    as Rust that does not compile.

    The check reads the program and never changes it. It is no type checker: it
    compares only what the form determines, treating anything else, such as the
    result of an external function, as unknown, so that it refuses no program
    for want of information. Compilation of the output remains the test of what
    it leaves open. *)

(** Which invariant a fault breaks. *)
type rule =
  | Scope
      (** A local is read where no binding of it is in scope, where another
          binding has taken its name, or in a closure that does not list it
          among its captures; or a type names a type parameter its item does
          not declare. *)
  | Reference
      (** A path into the generated modules names no generated item, or a
          constant is called as a function. *)
  | Arity
      (** A call, callback, construction, pattern, native operation or generic
          type is given another number of operands than it takes. *)
  | Shape
      (** A value is used as another kind of value than it is: a deque where a
          Boolean is needed, branches of different kinds, a field its record
          does not have, or a recursive field without its link. *)
  | Coverage
      (** A match omits a constructor, or repeats one. *)
  | Move
      (** A value that is certainly not [Copy] is used after it was moved, or
          is moved out of a closure that may be called again. *)
  | Duplicate
      (** Two items of one namespace of a module, two constructors, fields or
          type parameters of a datatype, or two parameters of a function share
          a name. *)
  | Declaration
      (** A datatype's layout does not fit its constructors, it derives [Copy]
          over a field that is not, or a type parameter is used by no field. *)
  | Literal  (** A numeral is not written in digits. *)

(** The generated item a fault is found in. *)
type item = Datatype of Layout.destination | Definition of Layout.destination

type fault = {item : item; rule : rule; message : string}

val faults : control:Graded.Search_control.t -> ?aliases:Layout.destination list ->
  Rust_ir.datatype list -> Rust_ir.definition list -> fault list
(** Every fault of the datatypes and definitions of one program, in the order
    of its items; none when it is well formed. [aliases] are the names it
    declares for callable field types. *)

val problems : control:Graded.Search_control.t -> Rust_ir.program -> (Graded.Kernel.term option * Problem.t) list
(** The faults of a program as refusals of its export, each naming the
    generated item and the source declaration it was generated for, at the
    declaration's documentation or configured layout when it has one. A fault
    of a generated function comes with the constant of that declaration; one
    of a datatype, or of a function generated for no constant, with none. *)
