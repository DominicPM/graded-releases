(** A site written from theories installed from their images is the site a
    cold check writes: an image keeps what its proofs name, so the links and
    the "Used by" lists that proof bodies make are the same however the
    theories were loaded, installed whole by the front end that recorded
    them or elaborated with certified proofs for another. *)
open Graded
open Check
module I = Theory_image

let base = Foundation.create (Bootstrap.create ())
let secret = String.make 32 's'

let sources = [
  "Base", {|/// The bottom of a chain.
theory Base where

/// A constant at the bottom.
def bottom : prop where
  bottom = ⊤

/// The bottom holds.
lemma bottom_holds:
  shows bottom
by (simp add: bottom.def)
|};
  "Middle", {|/// The middle of a chain.
theory Middle where

import Base

/// A constant in the middle.
def middle : prop where
  middle = Base.bottom

/// The middle holds.
lemma middle_holds:
  shows middle
by (simp add: middle.def; rule Base.bottom_holds)
|};
  "Top", {|/// The top of a chain.
theory Top where

import Base
import Middle

/// The middle holds again.
lemma top_holds:
  shows Middle.middle
by (rule Middle.middle_holds)

/// The bottom holds again.
lemma top_bottom:
  shows Base.bottom
by (rule Base.bottom_holds)
|}]

let read name =
  let name = Theory_name.to_string name in
  match List.assoc_opt name sources with
  | Some text -> Ok (Source.make ~uri:("memory:///" ^ name ^ ".grd") ~version:0 text)
  | None -> Error ("no theory " ^ name)

(* The site the closure of Top makes when loaded through a store of the
   front end named, and how many theories it installed whole and how many
   proofs it certified instead of running. *)
let site store =
  let loaded, _ = Theory_loader.load ~jobs:1 (Theory_loader.create ~verifier:(I.verifier ~results:true store) base)
      ~read (Theory_name.of_string "Top") |> success in
  I.drain store;
  let theories = List.filter_map (fun (name, (entry : Theory_loader.entry)) ->
      Option.map (fun checked -> name, Theory_document.presentation_of_checked checked) (Theory_loader.checked entry))
      (Theory_loader.entries loaded) in
  let output = Filename.concat (temporary_directory "graded-image-site-") "site" in
  let report = Site_fixture.write ~base ~output ~roots:[] theories in
  check "the site is clean" (Site_fixture.clean report);
  Site_fixture.files output

let with_store ?frontend directory action =
  let store = match frontend with
    | None -> I.create ~secret ~directory ()
    | Some frontend -> I.For_test.create ~secret ~frontend ~directory () in
  Fun.protect ~finally:(fun () -> I.close store) (fun () -> action store)

let same_site name expected actual =
  check_eq (name ^ ": the same files") ~show:(String.concat ", ") (List.map fst expected) (List.map fst actual);
  List.iter (fun (path, contents) ->
      check (name ^ ": " ^ path ^ " is the same") (List.assoc_opt path actual = Some contents)) expected

let () =
  run "a site from installed images is the site of a cold check" (fun () ->
      let directory = Filename.concat (temporary_directory "graded-image-site-store-") "images" in
      let cold = with_store directory (fun store ->
          let files = site store in
          check "the first check ran every proof" ((I.usage store).from_source = 3);
          files) in
      let installed = with_store directory (fun store ->
          let files = site store in
          check "the imports were installed whole" ((I.usage store).installed = 2);
          files) in
      same_site "installed whole" cold installed;
      let certified = with_store ~frontend:"another front end" directory (fun store ->
          let files = site store in
          let usage = I.usage store in
          check "another front end certified the stored proofs" (usage.installed = 0 && usage.accepted > 0);
          files) in
      same_site "certified proofs" cold certified;
      let variant = with_store ~frontend:"another front end" directory (fun store ->
          let files = site store in
          check "and later installed what it recorded" ((I.usage store).installed = 2);
          files) in
      same_site "installed from another front end's record" cold variant);
  finish ()
