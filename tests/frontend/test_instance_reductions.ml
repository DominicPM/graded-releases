(** Canonical instance computations remain distinct from implementation bodies. *)
open Graded
open Check
let id = Ident.of_string
let base = Foundation.create (Bootstrap.create ())
(* The theory imports no prelude, so its datatype gives a constructor an
   argument: an enumeration numbers its constructors by the prelude's
   natural numerals. *)
let checked = success (check_document ~uri:"file:///InstanceReductions.grd" ~version:1 base {|theory InstanceReductions where
data bit = Low | High nat
class action α where transform : α → α
instance action bit where
  def transform : bit → bit where transform value = value
by truth
|})
let theory = checked.theory
let reduction () = match Theory.instance_reductions theory with
  | [entry] -> entry | _ -> failwith "expected exactly the declared action instance"
let join name imports = Theory.import ~name:(Theory_name.of_string name) base imports
let () =
  run "retain actual canonical computations without local implementation definitions" (fun () ->
      let entry = reduction () in
      check "nominal instance constant is admitted" (Kernel.Signature.admits_term (Theory.signature theory) entry.instance_constant);
      check "one actual method and one canonical computation" (List.length entry.operation_constants = 1 && List.length entry.computation_equations = 1);
      check "canonical computations are closed and constructive" (List.for_all closed_constructive entry.computation_equations);
      let equation = Logic.specialise_all (List.hd entry.computation_equations) in
      let operation, arguments = Syntax.strip_applications (Syntax.left_side (Kernel.conclusion equation)) in
      check "computation instantiates the actual declared method" (match operation, List.hd entry.operation_constants with
          | Kernel.Constant (actual, _), Kernel.Constant (declared, _) -> Kernel.symbol_equal actual declared
              && Kernel.Signature.admits_term (Theory.signature theory) operation
          | _ -> false);
      check "computation uses the actual registered dictionary" (match arguments with [argument] -> Kernel.term_equal argument entry.instance_constant | _ -> false);
      let published = (Theory.fact theory (id (Ident.to_string entry.instance_name ^ ".unfoldings"))).theorems in
      check "published group also includes implementation definitions" (List.length published > List.length entry.computation_equations);
      check "implementation body is not dispatch metadata" (List.exists (fun theorem ->
          not (List.exists (fun canonical -> Syntax.compare_thm canonical theorem = 0) entry.computation_equations)) published));
  run "private imports do not re-export computation metadata" (fun () ->
      let middle = join "Middle" [theory] in
      check "direct importer sees the instance" (List.length (Theory.instance_reductions middle) = 1);
      let private_overlay = join "PrivateOverlay" [middle] in
      check "private ancestry has no public dispatch evidence" (Theory.instance_reductions private_overlay = []);
      let public_middle = Theory.with_scope middle
          (Namespace.import ~opened:false ~public:true (Theory_name.to_ident (Theory.name theory)) (Theory.scope middle)) in
      let public_overlay = join "PublicOverlay" [public_middle; theory; public_middle] in
      let actual = Theory.instance_reductions public_overlay in
      check "public and repeated routes coalesce" (List.length actual = 1);
      check "import preserves actual nominal identity" (Kernel.term_equal (List.hd actual).instance_constant (reduction ()).instance_constant));
  run "relocate metadata origins without changing logical objects or old snapshots" (fun () ->
      let original = reduction () in
      let range = Option.get original.declaration_origin in
      let old = range.source in
      let current = Source.make ~uri:(Source.uri old) ~version:2 ("\n" ^ Source.text old) in
      let relocated = Theory.map_origins (fun (range : Source.range) ->
          if range.source == old then Source.range current (range.start + 1) (range.stop + 1) else range) theory in
      let moved = List.hd (Theory.instance_reductions relocated) in
      check "new origin follows the edit" (match moved.declaration_origin with
          | Some target -> target.source == current && target.start = range.start + 1 && target.stop = range.stop + 1
          | None -> false);
      check "original origin remains unchanged" ((Option.get (reduction ()).declaration_origin).source == old);
      check "constant and proofs retain identity" (Kernel.term_equal moved.instance_constant original.instance_constant
          && List.for_all2 ( == ) moved.computation_equations original.computation_equations));
  finish ()
