let Initial : nat = 3

register First : nat = Initial
register InputRegister : nat

function increment(x : nat) -> nat = x + 1

register Second : nat = increment(First)

bitfield ResetWord : bits(8) = {}
register ResetRegister : ResetWord = Mk_ResetWord(0xCA)
