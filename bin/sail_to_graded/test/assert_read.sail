/* An assertion precedes the following register read in the source. */
register Counter : int

val CheckThenRead : bool -> int
function CheckThenRead ok = {
  assert(ok);
  return(Counter)
}
