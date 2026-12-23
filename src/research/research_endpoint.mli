(** The endpoints of the per-user socket directory, which the authority's
    listener, its clients and the buffer queries address, and the checkpoints
    tests observe their transport through. *)

type endpoint = Editor | Headless
(** Separate endpoints let a headless research authority coexist with an
    editor whose actual unsaved buffers must still guard source publication. *)

val description : endpoint -> string
(** What the endpoint's process is called in a message: the language server or
    the headless research server. *)

val socket_directory : unit -> string
(** The directory of the user's sockets: a directory private to the current
    user, [graded-UID], beneath [XDG_RUNTIME_DIR] or [TMPDIR] when sockets fit
    in their paths and otherwise [/tmp], created if absent. Processes of one
    user must see the same environment to find each other. Refuses with
    {!Graded.Refusal.Refused} when the directory is not private to the user. *)

val root_key : root:string -> string
(** The text that names a physical source root in its sockets' file names. *)

val endpoint_path : endpoint -> root:string -> string
(** Private same-user endpoint for the physical source root. *)

val path : root:string -> string
(** Deterministic editor socket in a private directory, for a physical root.
    Refuses when that directory is not private to the current user. *)

val connect : endpoint -> root:string -> Unix.file_descr option
(** A connection to the endpoint's socket, or [None] when nothing listens
    there: no socket, or one a process that has gone left behind. *)

module For_test : sig
  type checkpoint = Input_opened | Output_opened | Session_created | Before_client_spawn | After_client_spawn
    | Listener_lock_owned | Listener_bound | Before_listener_spawn | After_listener_spawn
    | Listener_poll | Listener_joined | Client_joined | Socket_closed | Lock_closed
    | Attach_connected | Attach_sent | Attach_answered | Buffers_connected | Buffers_sent | Buffers_answered
    | Before_bridge_spawn | After_bridge_spawn | Before_bridge_channel | Bridge_channel_opened
    | Local_service_created | Local_state_created | Local_connection_created | Local_before_publish | Bridge_retired
    | Bridge_before_response | Bridge_before_reply | Bridge_after_reply | Bridge_before_failure_write | Bridge_forwarded | Route_waiting
  val hook : (checkpoint -> unit) Domain.DLS.key
  (** The calling domain's current callback, which {!Research_bridge} reads
      for the checkpoints of its router. *)

  val with_checkpoint : (checkpoint -> unit) -> (unit -> 'a) -> 'a
  (** Scoped internal checkpoints for transport ownership.
      Listeners and agent transports capture constructor callbacks, including
      local setup on bridge-reader domains; attachment/query checkpoints use
      only the calling domain's current callback. Production uses no-ops.
      [Route_waiting] runs before waiting for logical routing ownership and
      without its physical mutex; it must not reenter the transport. Other
      checkpoints inside ownership locks must not block or reenter it.
      No MCP parameter or process-global request callback registry. *)
end
