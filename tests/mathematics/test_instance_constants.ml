(** In [ConvexDuality] the sublocale [Epigraph] interprets
    [LocallyConvexSeparation] on the product [V ×ˢ univ], whose sublocale
    [Separation] has a sublocale [Gauges] of [CompleteSublinearSpace], with
    the unlabelled parent [SublinearSpace]. [Extension] defines
    [dominated_extension] in [SublinearSpace]. A theory importing [Duality]
    and [Extension], but not [LocallyConvex], which declares [Separation] and
    [Gauges], names the definition at the epigraph instance through its whole
    path, as at the locale's own parent. *)
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Analysis.Convexity.Duality"; "Analysis.Normed.HahnBanach.Extension"; "Sets.Set.Basic"] end)

let preamble = {|theory InstanceConstants where
open import Analysis.Convexity.Duality
open import Analysis.Normed.HahnBanach.Extension
open import Sets.Set.Basic

|}

let checked body = check_document Fixture.theory (preamble ^ body)

let () =
  run "a sublocale instance's definition is named through its path" (fun () ->
      check_ok "the epigraph instance and the parent's" (checked {|context ConvexDuality where
  lemma epigraph_extension:
    assumes extension: Epigraph.Separation.Gauges.SublinearSpace.dominated_extension {(z, 0)}
      shows Epigraph.Separation.Gauges.SublinearSpace.dominated_extension {(z, 0)}
    by (rule extension)

  lemma parent_extension:
    assumes extension: Separation.Gauges.SublinearSpace.dominated_extension {z}
      shows Separation.Gauges.SublinearSpace.dominated_extension {z}
    by (rule extension)

  lemma epigraph_line:
    assumes line: x ∈ Epigraph.Separation.Gauges.SublinearSpace.line_extension {(z, 0)} v
      shows x ∈ Epigraph.Separation.Gauges.SublinearSpace.line_extension {(z, 0)} v
    by (rule line)
end
|}));
  finish ()
