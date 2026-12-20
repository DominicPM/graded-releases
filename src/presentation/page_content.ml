[@@@warning "+4"]

(** Pure page content; see the interface. *)

type t = {
  path : string;
  title : string;
  description : string;
  outline : Html.t option;
  trail : Html.t list;
  theory : string option;
  body_html : Html.t;
}
