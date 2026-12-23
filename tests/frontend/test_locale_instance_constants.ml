(** A definition or fact of a locale reaches every instance of it in an
    imported locale, along sublocale edges that theories outside the imports
    declare. Here [Middle] declares the sublocales [Gauges] and [Separation],
    and [Dual], importing it, an instance [Epigraph] of [LocallySeparating] at
    other arguments. A theory importing [Dual] and the definition's theory,
    but not [Middle], names the definition through the whole instance path, in
    statements as in proofs, and displays it so. *)
open Graded
open Check

let base = lazy (Foundation.create (Bootstrap.create ()))

let checked ?(imports = []) name body =
  check_theory (Theory.import ~name:(Theory_name.of_string name) (Lazy.force base) imports) name body

let build ?imports name body = (success (checked ?imports name body)).theory

let structure = lazy (build "Structure" {|
locale Pointed = fixes p : prop
locale Complete = Pointed p + fixes p : prop
|})

let middle = lazy (build ~imports:[Lazy.force structure] "Middle" {|
open Structure
locale Separating = fixes p : prop where
  sublocale Gauges: Complete p by truth
end
locale LocallySeparating = fixes p : prop where
  sublocale Separation: Separating p by truth
end
|})

let dual = lazy (build ~imports:[Lazy.force middle] "Dual" {|
open Middle
locale Dual = LocallySeparating p + fixes p : prop where
  sublocale Epigraph: LocallySeparating (p ∧ p) by truth
end
|})

let extension = lazy (build ~imports:[Lazy.force structure] "Extension" {|
context Structure.Pointed where
  def extended : prop where extended = (p ∨ p)
  lemma extended_self: shows extended ⇒ extended by (intro; assumption)
end
|})

let () =
  run "an instance's definition is named through an edge no import declares" (fun () ->
      let imports = [Lazy.force dual; Lazy.force extension] in
      let outcome = checked ~imports "Probe" {|
context Dual.Dual where
  lemma through_instance:
    assumes held: Epigraph.Separation.Gauges.Pointed.extended
      shows Epigraph.Separation.Gauges.Pointed.extended
    by (rule held)

  lemma parent:
    assumes held: Separation.Gauges.Pointed.extended
      shows Separation.Gauges.Pointed.extended
    by (rule held)

  lemma unfolded:
      shows Epigraph.Separation.Gauges.Pointed.extended ⇔ (p ∧ p) ∨ (p ∧ p)
    by (rule Epigraph.Separation.Gauges.Pointed.extended.def)

  lemma cited:
      shows Epigraph.Separation.Gauges.Pointed.extended ⇒ Epigraph.Separation.Gauges.Pointed.extended
    by (rule Epigraph.Separation.Gauges.Pointed.extended_self)
end
|} in
      check_ok "statements name the instance constant" outcome;
      let checked = success outcome in
      let result = List.find (fun (result : Theory_document.result) ->
          List.exists (fun (entity : Documentation.entity) -> Ident.basename entity.name = "through_instance") result.declared)
          checked.results in
      (* Inside the locale, as a goal shows it. *)
      let syntax = Theory.syntax result.theory and scope = Theory.scope result.theory in
      let written = "Epigraph.Separation.Gauges.Pointed.extended" in
      let term = Parser.parse_prop syntax ~scope written in
      let shown = Printer.Round_trip.string_of_term_in (Printer.options syntax) scope term in
      check_eq "the instance constant displays by its instance path" ~show:Fun.id written shown;
      check "the display reads back" (Kernel.alpha_equal (Parser.parse_prop syntax ~scope shown) term);
      check_eq "every statement displays and reads back" ~show:(String.concat "; ") []
        (Statement_round_trip.check checked).failures);
  run "a definition declared after the imports crosses the same edges" (fun () ->
      check_ok "a later definition reaches the instance" (checked ~imports:[Lazy.force dual; Lazy.force structure] "Later" {|
context Structure.Pointed where
  def doubled : prop where doubled = (p ∧ p)
end
context Dual.Dual where
  lemma doubled_instance:
      shows Epigraph.Separation.Gauges.Pointed.doubled ⇔ (p ∧ p) ∧ (p ∧ p)
    by (rule Epigraph.Separation.Gauges.Pointed.doubled.def)
end
|}));
  run "an instance path names only what its locale has" (fun () ->
      rejected "a definition of no locale on the path"
        ~code:"elaboration.unknown" ~message:"unknown qualified name Epigraph.Separation.Pointed.extended"
        (checked ~imports:[Lazy.force dual; Lazy.force extension] "Missing" {|
context Dual.Dual where
  lemma missing: assumes held: Epigraph.Separation.Pointed.extended shows Epigraph.Separation.Pointed.extended by (rule held)
end
|}));
  finish ()
