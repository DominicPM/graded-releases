/* FloorPow2's source loop with the explicitly repaired local measure. */
val FloorPow2 : forall 'x. int('x) -> nat
termination_measure FloorPow2
  while (if x >= pow2(n) then x - pow2(n) + 1 else 0)
function FloorPow2 x = {
    assert(x >= 0);
    n : {'n, 'n > 0. int('n)} = 1;
    if x == 0 then return(0);
    while x >= pow2(n) do { n = n + 1 };
    let 'n = n;
    let r = 2 ^ (n - 1);
    assert(r >= 0);
    return(r)
}
