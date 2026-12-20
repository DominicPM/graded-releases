[@@@warning "+4"]

type t = {
  datatype : Ident.t;
  mapping : Kernel.term;
  lifting : Kernel.term;
  member : Kernel.term;
  every : Kernel.term;
  invariance : Kernel.thm option;
  equal_by : Kernel.term option;
  compare_by : Kernel.term option;
  total : Kernel.term option;
}
