[@@@warning "+4"]

(** The proof boundary is the same for source syntax and direct OCaml clients. *)
let define environment spec theorem =
  Environment.transaction environment (fun () ->
      let goal = Tactics.mk_goal ~bound:(Kernel.grade theorem)
          (Specification_spec.goal (Environment.classes environment) spec) in
      let proof = Proof_state.certify (Environment.signature environment) goal ~operation:"specification" theorem in
      let theorem = Environment.declare environment (fun signature ->
          Kernel.new_specification signature (Ident.to_string spec.Specification_spec.name) proof) in
      if spec.context <> [] then
        Environment.register_dictionaries environment spec.name spec.context;
      theorem)
