(** Export failures, with optional real source positions. A profile or an
    unsupported capability need not have a Graded source range. *)

(** Why an export was refused, by the stable name clients see. {!code_name}
    gives the name; a code added here breaks every exhaustive consumer. *)
type code =
  | Arity
  | ArrayLaw
  | ArtifactChanged
  | ArtifactCollision
  | ArtifactEmpty
  | ArtifactLimit
  | ArtifactPath
  | Backend
  | Build
  | BuildUnits
  | Capability
  | Case
  | CaseBinding
  | CaseCorrespondence
  | CaseCoverage
  | CaseIdentity
  | CaseInterface
  | CaseOpen
  | CaseProof
  | CaseRegistry
  | CaseSelection
  | CaseShape
  | CaseSignature
  | CaseType
  | CodataBackend
  | CodataContract
  | CompilerBuild
  | CompilerChanged
  | CompilerEdition
  | CompilerIdentity
  | CompilerMinimum
  | CompilerMissing
  | CompilerOutput
  | CompilerProcess
  | CompilerTimeout
  | CompilerVersion
  | ConstructorEta
  | ConstructorProof
  | ConstructorReceipt
  | ConstructorCoverage
  | CorecursionEquations
  | Dependency
  | Dictionary
  | DictionaryReceipt
  | DocumentationConstructor
  | Edition
  | EquationBundle
  | EquationCondition
  | EquationConflict
  | EquationConstructor
  | EquationEmpty
  | EquationFact
  | EquationHead
  | EquationInstance
  | EquationOpen
  | EquationOrigin
  | EquationPattern
  | EquationPresentation
  | EquationShape
  | EquationSignature
  | EquationSource
  | ExpressionScope
  | ExpressionSignature
  | ExpressionType
  | FunctionalArity
  | FunctionalCodata
  | FunctionalConstant
  | FunctionalConstructor
  | FunctionalCorrespondence
  | FunctionalDependency
  | FunctionalHigherOrder
  | FunctionalLayout
  | FunctionalLayoutCycle
  | FunctionalLayoutRecursiveFunctions
  | FunctionalLayoutRecursiveTypes
  | FunctionalLayoutShadow
  | FunctionalMappingRepresentation
  | FunctionalMappingUnsigned
  | FunctionalName
  | FunctionalOperation
  | FunctionalOperationArity
  | FunctionalOperationConnective
  | FunctionalOperationDuplicate
  | FunctionalOperationEquality
  | FunctionalOperationPrefix
  | FunctionalOperationSelection
  | FunctionalOperationType
  | FunctionalOperationView
  | FunctionalOriginalSelection
  | FunctionalProjection
  | FunctionalProof
  | FunctionalRecursion
  | FunctionalRepresentation
  | FunctionalRoot
  | FunctionalSelection
  | FunctionalSource
  | FunctionalSubtypeEvidence
  | FunctionalType
  | FunctionalUnitDependency
  | FunctionalVisibility
  | Grade
  | Implementation
  | Internal
  | IrBinding
  | IrCase
  | IrCodata
  | IrCorrespondence
  | IrDependency
  | IrInterpreted
  | IrNaturalMatch
  | IrOpen
  | IrScope
  | IrSignature
  | IrType
  | Layout
  | LayoutInstance
  | LayoutParameters
  | Mapping
  | MappingBackend
  | MappingCallable
  | MappingCodecs
  | MappingConfiguration
  | MappingConflict
  | MappingConstant
  | MappingEvidence
  | MappingExpression
  | MappingFamily
  | MappingInstance
  | MappingNamespace
  | MappingNatural
  | MappingNaturalModel
  | MappingNaturalOperation
  | MappingNaturalResult
  | MappingOracle
  | MappingPath
  | MappingPosition
  | MappingPresentation
  | MappingProvider
  | MappingSelection
  | MappingSource
  | MappingStorage
  | MappingSupport
  | MappingUnsigned
  | MappingUnsignedScope
  | MappingUnsupported
  | MappingUnused
  | MappingWidth
  | ModulusEvidence
  | NativeBlocked
  | NaturalLaw
  | NaturalLiteral
  | NonuniformDatatype
  | NormalisationBinding
  | NormalisationGrade
  | NormalisationProof
  | NormalisationReceipt
  | NormalisationSource
  | OcamlWordBackend
  | OcamlWordExpressionLimit
  | OcamlWordInput
  | OcamlWordLiteral
  | OcamlWordNarrowing
  | OcamlWordOperand
  | OcamlWordStorage
  | OcamlWordWidth
  | Option
  | OutputExists
  | OwnershipClone
  | PartialEmpty
  | Presentation
  | PresentationLimit
  | Profile
  | Proposition
  | ProvenanceContext
  | Publication
  | PublicationIo
  | QuotientConfiguration
  | QuotientEvidence
  | QuotientLift
  | QuotientOperation
  | QuotientOperationExecution
  | QuotientOperationMapping
  | RecursionBinding
  | RecursionBranching
  | RecursionCall
  | RecursionCase
  | RecursionCodata
  | RecursionControl
  | RecursionDecrease
  | RecursionEquations
  | RecursionEscape
  | RecursionEvidence
  | RecursionExpansionCycle
  | RecursionExpansionLimit
  | RecursionExpansionSelection
  | RecursionExpansionType
  | RecursionGuard
  | RecursionInput
  | RecursionModel
  | RecursionMutual
  | RecursionNested
  | RecursionOpen
  | RecursionPartial
  | RecursionProof
  | RecursionSequence
  | RecursionSignature
  | RecursionSubtype
  | ReferenceAddition
  | ReferenceSourceAddition
  | ReferenceUnsignedAddition
  | ResourceLimit
  | Root
  | RootInstance
  | Roots
  | RustForm
  | RustWordBackend
  | RustWordExpressionLimit
  | RustWordInput
  | RustWordLiteral
  | RustWordNarrowing
  | RustWordOperand
  | RustWordStorage
  | RustWordWidth
  | Selection
  | SelectionContext
  | SelectionEvidence
  | SelectionGrade
  | SelectionMissing
  | SelectionPresentation
  | SelectionReceipt
  | SelectionSource
  | Source
  | Specialisation
  | SpecialisationBinding
  | SpecialisationPresentation
  | SpecialisationReceipt
  | SpecialisationView
  | Type
  | UnsignedAddition
  | Visibility

val code_name : code -> string
(** The stable name of a code, as reported in JSON and in text. *)

type t = {
  code : code;
  message : string;
  primary : Graded.Source.range option;
  related : (Graded.Source.range * string) list;
}

val make : ?primary:Graded.Source.range -> ?related:(Graded.Source.range * string) list ->
  code -> string -> t
val internal : target:string -> phase:string -> exn -> t
(** [export.internal]: a fault of Graded itself, which is neither a refusal of
    the source nor a budget, found while a target was [phase]. It carries
    {!Graded.Internal_error.describe}'s text and no source position. Control
    exceptions must not be passed. *)

val resource_limit : roots:string list -> exn -> t
(** [export.resource_limit] for a budget that {!Graded.Control_exception.exhaustion}
    reports, naming the exhausted budget and the roots whose export it ended.
    Other exceptions must not be passed. *)

val phase_resource_limit : target:string -> phase:string -> max_steps:int -> exn -> t
(** [export.resource_limit] for a budget that {!Graded.Control_exception.exhaustion}
    reports in a phase of preparing a target for planning, such as assembling
    its mappings, naming the target, the phase and the profile's search step
    budget. Other exceptions must not be passed. *)

val json : t -> Graded_wire.Json.t
val location_json : Graded.Source.range -> Graded_wire.Json.t
val text : t -> string
