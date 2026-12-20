(** A generated page before shared site chrome and picture replacement. *)

type t = {
  path : string;
  title : string;
  description : string;
  outline : Html.t option;
  trail : Html.t list;
  theory : string option;
  body_html : Html.t;
}
(** Pure page content. It contains no checked theory or proof state and is the
    producer seam for durable documentation snapshots. *)
