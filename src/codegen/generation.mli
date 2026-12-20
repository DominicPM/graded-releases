(** Source-certified lowering followed by native candidate generation.
    Native candidates retain explicit external obligations and are never
    reported as final-byte certification. *)
type state = Source_certified | Serialized | Failed | Blocked
type event = {constant : Graded.Kernel.term; parent : Graded.Kernel.term option; state : state; problems : Problem.t list}
type root = private {constant : Graded.Kernel.term; state : state;
                     problems : Problem.t list}
type t = private {plan : Plan.t; bindings : Layout.binding list; roots : root list;
                  candidate : Native.candidate option; mappings : Mapping.t; functional : Functional_program.t option;
                  native_states : Functional_native.event list; problems : Problem.t list}

val build : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?memo:Functional_program.memo -> ?jobs:int -> ?configuration:string -> ?on_event:(event -> unit) ->
  ?on_functional_event:(Functional_program.event -> unit) ->
  ?on_native_event:(Functional_native.event -> unit) ->
  ?on_diagnostics:(Problem.t list -> unit) ->
  ?on_phase:(string -> unit) ->
  registry:Backend.t -> target:Profile.target -> Graded.Theory.t -> Plan.t -> t
(** Recover a dependency-complete general typed graph from the actual selected
    source equations, revalidate operational evidence, allocate the requested
    API, and serialize through the registered shared generator.
    Call [Mapping_configuration.assemble] before [Plan.build], supplying the
    selected [mappings] to planning and the consumed target here. The plan's
    immutable selection is used without late additions or overrides; pending
    target mapping settings are refused. Failed roots/configurations prevent a complete candidate while
    reports retain successful source proofs. Backend data/name policies and source-recovery
    events apply uniformly to every root. No truth-table synthesis is selected
    implicitly and no native or serialized-byte certification is inferred.
    [on_diagnostics] receives the complete generation failure list once, before
    native blocked events reference it. Blocked items retain concise local
    diagnostics instead of copying the complete list to every node. An
    exhausted budget ends generation with the single problem
    [export.resource_limit], naming the budget and the plan's roots, which it
    blocks; cancellation propagates. [memo] and [jobs], the most domains
    that recover definitions at once, are passed to
    {!Functional_program.build}. Each source and interface file opens with
    the comment of {!Native_assumptions.header}, whose digest, when the plan
    captured its checked inputs, is {!Source_semantics.digest} of the plan
    and of [configuration], the text that selected the export. [on_phase] is
    told, in a sentence, each stage generation enters and what it is for. *)

val successful : t -> bool
val event_json : event -> Graded_wire.Json.t
val diagnostics_json : Problem.t list -> Graded_wire.Json.t
val json : t -> Graded_wire.Json.t
