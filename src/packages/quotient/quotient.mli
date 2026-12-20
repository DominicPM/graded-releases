(** Quotients, derived by conservative extension.

    For a closed relation [R : A → A → prop] proved reflexive, symmetric and
    transitive at grade [ℓ], the quotient type [Q] is the comprehension of
    the classes [{C : A → prop | ∃a. C = R a}], and the projection
    [q : A → Q] is introduced by unique specification from
    [∀a. rep (q a) = R a], exactly as in the paper's proposition on
    quotients.  Nothing is added to the kernel, and the equivalence proof is
    used only where it is needed, so the laws carry exactly the grades the
    proposition states:

    - [eq_iff]: [⊢ ∀a b. (q a = q b) = R a b], at [ℓ ⊔ supp(R)];
    - [represented]: [⊢ ∀z. ∃a. q a = z], at [supp(R)];
    - [cases]: [⊢ ∀z. ∃a. z = q a], at [supp(R)];
    - [induct]: [⊢ ∀P. (∀a. P (q a)) ⇒ ∀z. P z], at [supp(R)];
    - [lift]: [⊢ ∀f. (∀a a'. R a a' ⇒ f a = f a') ⇒ ∃!g. ∀a. g (q a) = f a],
      at [ℓ ⊔ supp(R)].

    [R a b] is written beta-reduced when [R] is an abstraction.  The type
    and the projection both have support [supp(R)].  Nothing chooses a
    representative: [represented] asserts one exists, and a function out of
    the quotient is obtained from a respectful one by unique choice, which
    {!respectful} packages for the [(quotient)] proof method.  The type is
    empty exactly when [A] is. *)

open Kernel

(** A declared quotient and its laws. *)
type t = private {
  name : Ident.t;
  ty : simple_type;  (** The quotient type, applied to its parameters. *)
  rep : term;  (** The representation map, from an element to its class. *)
  projection : term;  (** [q : A → Q]. *)
  relation : term;
  eq_iff : thm;
  represented : thm;
  cases : thm;
  induct : thm;
  lift : thm;
}

val restore :
  name:Ident.t -> ty:simple_type -> rep:term -> projection:term -> relation:term -> eq_iff:thm -> represented:thm ->
  cases:thm -> induct:thm -> lift:thm -> t
(** The quotient with exactly these parts, as a theory image recorded one
    {!define} declared. *)

val define : Environment.t -> Quotient_spec.t -> thm -> t
(** Declare the quotient from its presentation and a closed proof of
    {!Quotient_spec.obligation}.  The representation map is named
    [rep_Q] beside the type.  Failure leaves the environment unchanged. *)

(** {1 Lifting through projections} *)

type laws = { eq_iff : thm; represented : thm }
(** The two laws of one quotient the lifting argument uses, at the generic
    types they were published with. *)

val respectful : ?avoid:term list -> (term -> laws option) -> term -> term * (thm -> thm)
(** [respectful lookup goal] reduces a unique-existence claim
    [∃!f. ∀xs. f t₁ … tₙ = r] to its respectfulness obligation.  Each
    argument [tᵢ] is either a quantified variable or a projection [qᵢ xᵢ] of
    one, the variables distinct, all of them quantified and no other; at
    least one argument must be a projection, recognised by [lookup], which
    receives the projection constant and returns its laws.  The quotients
    may differ between arguments.

    The obligation quantifies, argument by argument, over [xᵢ] and a primed
    copy [xᵢ'] for a projected argument and over [xᵢ] alone otherwise, and
    assumes [Rᵢ xᵢ xᵢ'] for each projected argument in order.  It concludes
    [R' s s'] when the result [r] is itself a projection [q' s] recognised
    by [lookup], and [r = r'] otherwise, where the primes rename every
    projected argument.  The returned function turns a proof of the
    obligation into a proof of the goal, through [represented], [eq_iff]
    and unique choice at [I], so the result costs the obligation's proof
    and the laws' grades and nothing more.  [avoid] lists variables the
    new names must not capture, such as a proof context's.  Fails with a
    message naming what does not fit. *)
