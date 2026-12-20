(** A minimal synthetic prelude for tests over a bare foundation. *)
open Graded

let num = {|theory Prelude.Num where

data num = One | Bit0 num | Bit1 num
|}

let operations = {|theory Prelude.Operations where

open import Prelude.Num

class zero α where
  zero_value : α

class one α where
  one_value : α

class plus α where
  add : α → α → α

notation zero_literal : "0" at 1001 = zero_value

notation one_literal : "1" at 1001 = one_value

notation addition : infixl "+" at 8 = add

fun numeral : (one α, plus α) ⇒ num → α where
  numeral One = 1 |
  numeral (Bit0 n) = numeral n + numeral n |
  numeral (Bit1 n) = numeral n + numeral n + 1

notation numerals : n:numeral at 1001 = numeral (binary One Bit0 Bit1 n)

|}

let addition = {|theory Prelude.Addition where

open import Prelude.Operations

instance zero nat where
  def zero_value : nat where
    zero_value = Zero
by truth

instance one nat where
  def one_value : nat where
    one_value = Suc Zero
by truth

instance plus nat where
  fun add : nat → nat → nat where
    add Zero n = n |
    add (Suc m) n = Suc (add m n)
by truth

lemma zero_eq [simp]:
  shows (0 : nat) = Zero
by (simp only: zero_nat.unfoldings)

lemma one_eq [simp]:
  shows (1 : nat) = Suc Zero
by (simp only: one_nat.unfoldings)
|}

let prelude = {|theory Prelude.Prelude where

import Prelude.Addition public
import Prelude.Num public
import Prelude.Operations public
|}

let source name =
  List.assoc_opt name
    [ "Prelude.Addition", addition; "Prelude.Num", num; "Prelude.Operations", operations; "Prelude.Prelude", prelude ]

let read otherwise name =
  let spelled = Theory_name.to_string name in
  match source spelled with
  | Some text -> Ok (Source.make ~uri:("memory:///" ^ spelled ^ ".grd") ~version:0 text)
  | None -> otherwise name

let checker foundation theories =
  let read = read (fun name ->
      let spelled = Theory_name.to_string name in
      match List.assoc_opt spelled theories with
      | Some text -> Ok (Source.make ~uri:("memory:///" ^ spelled ^ ".grd") ~version:0 text)
      | None -> Error ("no synthetic theory " ^ spelled)) in
  let loader = ref (Theory_loader.create foundation) in
  fun name ->
    match Theory_loader.load !loader ~read (Theory_name.of_string name) with
    | Ok (loaded, entry) -> loader := loaded; entry.theory
    | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)

let load foundation = checker foundation [] (Theory_name.to_string Namespace.prelude)

let check foundation name text = checker foundation [ name, text ] name

let over base = Theory.import ~name:(Theory_name.of_string "Numbered") base [ load base ]

let fresh () = over (Foundation.create (Bootstrap.create ()))
