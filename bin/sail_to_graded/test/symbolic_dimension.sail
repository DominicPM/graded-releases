/* A symbolic width needs the dimension class even without a word operation. */
val WordIdentity : forall 'n, 'n > 0. bits('n) -> bits('n)
function WordIdentity x = x
