[@@@warning "+4"]

(** Fourier–Motzkin elimination with certificates.  See the interface. *)

module Z = Big_integer
module F = Linear_form
module C = Linear_certificate

type outcome = Refuted of C.cert | Exhausted | Gave_up of string

(** A charge for each term of a form, as the work of reading or building it. *)
let charge ~step (f : F.t) = List.iter (fun _ -> step ()) f.terms

let default_limit = 4000

let refute ?(limit = default_limit) ~step ~integer inputs =
  if limit < 1 then invalid_arg "Fourier_motzkin.refute: limit must be positive";
  let b = C.builder () in
  let tighten (cert : C.cert) =
    let c = cert.fact in
    if not integer || c.strict || F.is_constant c.form then cert
    else begin
      charge ~step c.form;
      let g = F.content c.form in
      if Z.compare g Z.one <= 0 then cert
      else (charge ~step c.form; C.tighten b g cert)
    end in
  let exception Found of C.cert in
  let exception Retained_limit in
  (* Retain only the strongest constraint for each variable part, checking
     the cap on insertion, before the next pair is constructed. *)
  let keep table (cert : C.cert) =
    let c = cert.fact in
    if F.false_constant c then raise (Found cert);
    if not (F.trivial c) then
      match F.Terms.find_opt table c.form.terms with
      | Some (kept : C.cert) when F.stronger kept.fact c -> ()
      | _ ->
          F.Terms.replace table c.form.terms cert;
          if F.Terms.length table > limit then raise Retained_limit in
  let entries table =
    F.Terms.fold (fun _ cert acc -> step (); cert :: acc) table []
    |> List.sort (fun (x : C.cert) (y : C.cert) ->
        step ();
        match F.compare x.fact.form y.fact.form with
        | 0 -> (match Bool.compare x.fact.strict y.fact.strict with 0 -> Int.compare x.id y.id | c -> c)
        | c -> c) in
  let coefficient v (cert : C.cert) = charge ~step cert.fact.form; F.coefficient v cert.fact.form in
  let rec eliminate (certs : C.cert list) =
    step ();
    (* The variable whose real shadow adds the fewest constraints, by the
       count of its lower and upper bounds; the count is a heuristic only. *)
    let signs = Hashtbl.create 16 in
    List.iter (fun (cert : C.cert) ->
        List.iter (fun (v, a) ->
            step ();
            let lower, upper = Option.value ~default:(0, 0) (Hashtbl.find_opt signs v) in
            Hashtbl.replace signs v (if Z.sign a > 0 then lower + 1, upper else lower, upper + 1)) cert.fact.form.terms) certs;
    let cost (lower, upper) =
      let lower = Int64.of_int lower and upper = Int64.of_int upper in
      Int64.sub (Int64.sub (Int64.mul lower upper) lower) upper in
    let chosen = Hashtbl.fold (fun v counts best ->
        step ();
        let score = cost counts in
        match best with
        | Some (w, old) when old < score || (old = score && F.Variable.compare w v < 0) -> best
        | _ -> Some (v, score)) signs None in
    match chosen with
    | None -> Exhausted
    | Some (v, _) ->
        let next = F.Terms.create 64 in
        let lowers, uppers = List.fold_left (fun (lowers, uppers) cert ->
            step ();
            let a = coefficient v cert in
            if Z.sign a > 0 then cert :: lowers, uppers
            else if Z.sign a < 0 then lowers, cert :: uppers
            else (keep next cert; lowers, uppers)) ([], []) certs in
        List.iter (fun lower ->
            List.iter (fun upper ->
                (* A pair consumes work even when it is redundant. *)
                step ();
                let shadow = C.real_shadow b v lower upper in
                charge ~step shadow.fact.form;
                keep next (tighten shadow)) (List.rev uppers)) (List.rev lowers);
        eliminate (entries next) in
  try
    let start = F.Terms.create 64 in
    List.iteri (fun i c ->
        step ();
        keep start (tighten (C.hypothesis b i c))) inputs;
    eliminate (entries start)
  with
  | Found cert -> Refuted cert
  | Retained_limit -> Gave_up (Printf.sprintf "elimination kept more than %d constraints at once" limit)
