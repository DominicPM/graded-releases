/* The diagnostic externals that the model uses besides print_endline and
   prerr_bits: print, print_int, prerr_int and the model's own putchar. */
val putchar = pure {
  ocaml: "putchar",
  lem: "putchar",
  interpreter: "putchar",
  c: "sail_putchar",
  coq: "putchar",
  lean: "putchar"
} : int -> unit
register Sample : bits(8)
val Emit : unit -> bits(8)
function Emit () = {
    print("start");
    print_int("sample", 3);
    prerr_int("again", 4);
    putchar(65);
    Sample
}
