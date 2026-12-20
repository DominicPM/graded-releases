[@@@warning "+4"]

(* Weak, so that a theorem is not kept by having been admitted. *)
module Admitted = Weak.Make (struct
  type t = Kernel.thm
  let equal = ( == )
  let hash th = Kernel.term_hash (Kernel.conclusion th)
end)

(* The theorems admitted by the signature last asked about, each domain with
   its own. The signature keys an ephemeron, so that the cache keeps no
   signature alive by itself. *)
let last = Domain.DLS.new_key (fun () -> None)

let () = Domain_cache.register (fun () -> Domain.DLS.set last None)

let admitted signature =
  match Option.bind (Domain.DLS.get last) (fun entry -> Ephemeron.K1.query entry signature) with
  | Some admitted -> admitted
  | None ->
      let admitted = Admitted.create 1024 in
      Domain.DLS.set last (Some (Ephemeron.K1.make signature admitted));
      admitted

let admits signature th =
  let admitted = admitted signature in
  Admitted.mem admitted th
  || Kernel.Signature.admits signature th && (Admitted.add admitted th; true)
