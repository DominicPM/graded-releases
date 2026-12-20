/* An irrefutable alias gives one argument several names; local shadowing
   affects only the shadowed name. */
val Duplicate : int -> int
function Duplicate(x as whole) = x + whole

val Shadow : int -> int
function Shadow(x as whole) = {
    let x = 3;
    x + whole
}

val WordAlias : forall 'n, 'n > 0. bits('n) -> bits('n)
function WordAlias(x as whole) = x | whole

val WildAlias : int -> int
function WildAlias(_ as whole) = whole

val WidthAlias : forall 'n, 'n > 0. (int('n), bits('n)) -> int
function WidthAlias(n as size, x) = n + size + UInt(x)

/* Sail rewrites the refutable first clause to a test; the alias must not
   erase that test. */
val Classify : int -> int
scattered function Classify
function clause Classify(0 as whole) = whole
function clause Classify(x as whole) = x + whole
end Classify
