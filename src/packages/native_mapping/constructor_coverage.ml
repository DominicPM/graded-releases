[@@@warning "+4"]

open Kernel
open Syntax

let matches ?control source_type constructors theorem =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let statement = conclusion theorem in
  if constructors = [] || List.length (List.sort_uniq term_compare constructors) <> List.length constructors ||
     not (is_forall statement) then false else
  let value, body = destruct_forall statement in
  let rec disjuncts depth term tail =
    Search_control.step control;
    if depth > 128 then raise (Search_control.Resource_limit "constructor coverage exceeds depth 128");
    if is_disjunction term then let left, right = destruct_disjunction term in
      disjuncts (depth + 1) left (disjuncts (depth + 1) right tail) else term :: tail in
  let shape disjunct =
    Search_control.step control;
    let fields, equation = strip_exists disjunct in
    if not (is_equation equation) then None else
    let left, right = destruct_equation equation in
    let head, arguments = strip_applications right in
    if term_equal left value && List.length fields = List.length arguments &&
       List.length (List.sort_uniq term_compare fields) = List.length fields &&
       List.for_all2 term_equal fields arguments then Some head else None in
  let clauses = List.map shape (disjuncts 0 body []) in
  type_equal (type_of value) source_type && List.length clauses = List.length constructors &&
  List.for_all (fun constructor ->
      List.length (List.filter (fun clause ->
          Search_control.step control;
          Option.equal term_equal (Some constructor) clause) clauses) = 1) constructors
