(** The libraries of this repository as one source of theories; see the
    interface. *)

module Collection = Graded_editor.Library.Collection

let search repository = [Filename.concat repository "src/mathematics"; Filename.concat repository "src/libraries"]

let collection repository =
  match Collection.gather ~search:(search repository) with
  | Ok collection -> collection
  | Error message -> failwith message

(* The tests run in the repository's tests directory. *)
let tests = lazy (collection "..")

let root name = Collection.root (Lazy.force tests) name

let read name = Collection.read (Lazy.force tests) name
