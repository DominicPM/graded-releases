[@@@warning "+4"]

open Graded
module J = Graded_wire.Json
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

let code_name = function
  | Arity -> "export.arity"
  | ArrayLaw -> "export.array.law"
  | ArtifactChanged -> "export.artifact.changed"
  | ArtifactCollision -> "export.artifact.collision"
  | ArtifactEmpty -> "export.artifact.empty"
  | ArtifactLimit -> "export.artifact.limit"
  | ArtifactPath -> "export.artifact.path"
  | Backend -> "export.backend"
  | Build -> "export.build"
  | BuildUnits -> "export.build.units"
  | Capability -> "export.capability"
  | Case -> "export.case"
  | CaseBinding -> "export.case.binding"
  | CaseCorrespondence -> "export.case.correspondence"
  | CaseCoverage -> "export.case.coverage"
  | CaseIdentity -> "export.case.identity"
  | CaseInterface -> "export.case.interface"
  | CaseOpen -> "export.case.open"
  | CaseProof -> "export.case.proof"
  | CaseRegistry -> "export.case.registry"
  | CaseSelection -> "export.case.selection"
  | CaseShape -> "export.case.shape"
  | CaseSignature -> "export.case.signature"
  | CaseType -> "export.case.type"
  | CodataBackend -> "export.codata.backend"
  | CodataContract -> "export.codata.contract"
  | CompilerBuild -> "export.compiler.build"
  | CompilerChanged -> "export.compiler.changed"
  | CompilerEdition -> "export.compiler.edition"
  | CompilerIdentity -> "export.compiler.identity"
  | CompilerMinimum -> "export.compiler.minimum"
  | CompilerMissing -> "export.compiler.missing"
  | CompilerOutput -> "export.compiler.output"
  | CompilerProcess -> "export.compiler.process"
  | CompilerTimeout -> "export.compiler.timeout"
  | CompilerVersion -> "export.compiler.version"
  | ConstructorEta -> "export.constructor.eta"
  | ConstructorProof -> "export.constructor.proof"
  | ConstructorReceipt -> "export.constructor.receipt"
  | ConstructorCoverage -> "export.constructor_coverage"
  | CorecursionEquations -> "export.corecursion.equations"
  | Dependency -> "export.dependency"
  | Dictionary -> "export.dictionary"
  | DictionaryReceipt -> "export.dictionary.receipt"
  | DocumentationConstructor -> "export.documentation.constructor"
  | Edition -> "export.edition"
  | EquationBundle -> "export.equation.bundle"
  | EquationCondition -> "export.equation.condition"
  | EquationConflict -> "export.equation.conflict"
  | EquationConstructor -> "export.equation.constructor"
  | EquationEmpty -> "export.equation.empty"
  | EquationFact -> "export.equation.fact"
  | EquationHead -> "export.equation.head"
  | EquationInstance -> "export.equation.instance"
  | EquationOpen -> "export.equation.open"
  | EquationOrigin -> "export.equation.origin"
  | EquationPattern -> "export.equation.pattern"
  | EquationPresentation -> "export.equation.presentation"
  | EquationShape -> "export.equation.shape"
  | EquationSignature -> "export.equation.signature"
  | EquationSource -> "export.equation.source"
  | ExpressionScope -> "export.expression.scope"
  | ExpressionSignature -> "export.expression.signature"
  | ExpressionType -> "export.expression.type"
  | FunctionalArity -> "export.functional.arity"
  | FunctionalCodata -> "export.functional.codata"
  | FunctionalConstant -> "export.functional.constant"
  | FunctionalConstructor -> "export.functional.constructor"
  | FunctionalCorrespondence -> "export.functional.correspondence"
  | FunctionalDependency -> "export.functional.dependency"
  | FunctionalHigherOrder -> "export.functional.higher_order"
  | FunctionalLayout -> "export.functional.layout"
  | FunctionalLayoutCycle -> "export.functional.layout.cycle"
  | FunctionalLayoutRecursiveFunctions -> "export.functional.layout.recursive_functions"
  | FunctionalLayoutRecursiveTypes -> "export.functional.layout.recursive_types"
  | FunctionalLayoutShadow -> "export.functional.layout.shadow"
  | FunctionalMappingRepresentation -> "export.functional.mapping.representation"
  | FunctionalMappingUnsigned -> "export.functional.mapping.unsigned"
  | FunctionalName -> "export.functional.name"
  | FunctionalOperation -> "export.functional.operation"
  | FunctionalOperationArity -> "export.functional.operation.arity"
  | FunctionalOperationConnective -> "export.functional.operation.connective"
  | FunctionalOperationDuplicate -> "export.functional.operation.duplicate"
  | FunctionalOperationEquality -> "export.functional.operation.equality"
  | FunctionalOperationPrefix -> "export.functional.operation.prefix"
  | FunctionalOperationSelection -> "export.functional.operation.selection"
  | FunctionalOperationType -> "export.functional.operation.type"
  | FunctionalOperationView -> "export.functional.operation.view"
  | FunctionalOriginalSelection -> "export.functional.original_selection"
  | FunctionalProjection -> "export.functional.projection"
  | FunctionalProof -> "export.functional.proof"
  | FunctionalRecursion -> "export.functional.recursion"
  | FunctionalRepresentation -> "export.functional.representation"
  | FunctionalRoot -> "export.functional.root"
  | FunctionalSelection -> "export.functional.selection"
  | FunctionalSource -> "export.functional.source"
  | FunctionalSubtypeEvidence -> "export.functional.subtype.evidence"
  | FunctionalType -> "export.functional.type"
  | FunctionalUnitDependency -> "export.functional.unit_dependency"
  | FunctionalVisibility -> "export.functional.visibility"
  | Grade -> "export.grade"
  | Implementation -> "export.implementation"
  | Internal -> "export.internal"
  | IrBinding -> "export.ir.binding"
  | IrCase -> "export.ir.case"
  | IrCodata -> "export.ir.codata"
  | IrCorrespondence -> "export.ir.correspondence"
  | IrDependency -> "export.ir.dependency"
  | IrInterpreted -> "export.ir.interpreted"
  | IrNaturalMatch -> "export.ir.natural.match"
  | IrOpen -> "export.ir.open"
  | IrScope -> "export.ir.scope"
  | IrSignature -> "export.ir.signature"
  | IrType -> "export.ir.type"
  | Layout -> "export.layout"
  | LayoutInstance -> "export.layout.instance"
  | LayoutParameters -> "export.layout.parameters"
  | Mapping -> "export.mapping"
  | MappingBackend -> "export.mapping.backend"
  | MappingCallable -> "export.mapping.callable"
  | MappingCodecs -> "export.mapping.codecs"
  | MappingConfiguration -> "export.mapping.configuration"
  | MappingConflict -> "export.mapping.conflict"
  | MappingConstant -> "export.mapping.constant"
  | MappingEvidence -> "export.mapping.evidence"
  | MappingExpression -> "export.mapping.expression"
  | MappingFamily -> "export.mapping.family"
  | MappingInstance -> "export.mapping.instance"
  | MappingNamespace -> "export.mapping.namespace"
  | MappingNatural -> "export.mapping.natural"
  | MappingNaturalModel -> "export.mapping.natural.model"
  | MappingNaturalOperation -> "export.mapping.natural.operation"
  | MappingNaturalResult -> "export.mapping.natural.result"
  | MappingOracle -> "export.mapping.oracle"
  | MappingPath -> "export.mapping.path"
  | MappingPosition -> "export.mapping.position"
  | MappingPresentation -> "export.mapping.presentation"
  | MappingProvider -> "export.mapping.provider"
  | MappingSelection -> "export.mapping.selection"
  | MappingSource -> "export.mapping.source"
  | MappingStorage -> "export.mapping.storage"
  | MappingSupport -> "export.mapping.support"
  | MappingUnsigned -> "export.mapping.unsigned"
  | MappingUnsignedScope -> "export.mapping.unsigned.scope"
  | MappingUnsupported -> "export.mapping.unsupported"
  | MappingUnused -> "export.mapping.unused"
  | MappingWidth -> "export.mapping.width"
  | ModulusEvidence -> "export.modulus.evidence"
  | NativeBlocked -> "export.native.blocked"
  | NaturalLaw -> "export.natural.law"
  | NaturalLiteral -> "export.natural.literal"
  | NonuniformDatatype -> "export.type.nonuniform"
  | NormalisationBinding -> "export.normalisation.binding"
  | NormalisationGrade -> "export.normalisation.grade"
  | NormalisationProof -> "export.normalisation.proof"
  | NormalisationReceipt -> "export.normalisation.receipt"
  | NormalisationSource -> "export.normalisation.source"
  | OcamlWordBackend -> "export.ocaml.word.backend"
  | OcamlWordExpressionLimit -> "export.ocaml.word.expression_limit"
  | OcamlWordInput -> "export.ocaml.word.input"
  | OcamlWordLiteral -> "export.ocaml.word.literal"
  | OcamlWordNarrowing -> "export.ocaml.word.narrowing"
  | OcamlWordOperand -> "export.ocaml.word.operand"
  | OcamlWordStorage -> "export.ocaml.word.storage"
  | OcamlWordWidth -> "export.ocaml.word.width"
  | Option -> "export.option"
  | OutputExists -> "export.output.exists"
  | OwnershipClone -> "export.ownership.clone"
  | PartialEmpty -> "export.partial.empty"
  | Presentation -> "export.presentation"
  | PresentationLimit -> "export.presentation.limit"
  | Profile -> "export.profile"
  | Proposition -> "export.proposition"
  | ProvenanceContext -> "export.provenance.context"
  | Publication -> "export.publication"
  | PublicationIo -> "export.publication.io"
  | QuotientConfiguration -> "export.quotient.configuration"
  | QuotientEvidence -> "export.quotient.evidence"
  | QuotientLift -> "export.quotient.lift"
  | QuotientOperation -> "export.quotient.operation"
  | QuotientOperationExecution -> "export.quotient.operation.execution"
  | QuotientOperationMapping -> "export.quotient.operation.mapping"
  | RecursionBinding -> "export.recursion.binding"
  | RecursionBranching -> "export.recursion.branching"
  | RecursionCall -> "export.recursion.call"
  | RecursionCase -> "export.recursion.case"
  | RecursionCodata -> "export.recursion.codata"
  | RecursionControl -> "export.recursion.control"
  | RecursionDecrease -> "export.recursion.decrease"
  | RecursionEquations -> "export.recursion.equations"
  | RecursionEscape -> "export.recursion.escape"
  | RecursionEvidence -> "export.recursion.evidence"
  | RecursionExpansionCycle -> "export.recursion.expansion.cycle"
  | RecursionExpansionLimit -> "export.recursion.expansion.limit"
  | RecursionExpansionSelection -> "export.recursion.expansion.selection"
  | RecursionExpansionType -> "export.recursion.expansion.type"
  | RecursionGuard -> "export.recursion.guard"
  | RecursionInput -> "export.recursion.input"
  | RecursionModel -> "export.recursion.model"
  | RecursionMutual -> "export.recursion.mutual"
  | RecursionNested -> "export.recursion.nested"
  | RecursionOpen -> "export.recursion.open"
  | RecursionPartial -> "export.recursion.partial"
  | RecursionProof -> "export.recursion.proof"
  | RecursionSequence -> "export.recursion.sequence"
  | RecursionSignature -> "export.recursion.signature"
  | RecursionSubtype -> "export.recursion.subtype"
  | ReferenceAddition -> "export.reference.addition"
  | ReferenceSourceAddition -> "export.reference.source-addition"
  | ReferenceUnsignedAddition -> "export.reference.unsigned-addition"
  | ResourceLimit -> "export.resource_limit"
  | Root -> "export.root"
  | RootInstance -> "export.root.instance"
  | Roots -> "export.roots"
  | RustForm -> "export.rust.form"
  | RustWordBackend -> "export.rust.word.backend"
  | RustWordExpressionLimit -> "export.rust.word.expression_limit"
  | RustWordInput -> "export.rust.word.input"
  | RustWordLiteral -> "export.rust.word.literal"
  | RustWordNarrowing -> "export.rust.word.narrowing"
  | RustWordOperand -> "export.rust.word.operand"
  | RustWordStorage -> "export.rust.word.storage"
  | RustWordWidth -> "export.rust.word.width"
  | Selection -> "export.selection"
  | SelectionContext -> "export.selection.context"
  | SelectionEvidence -> "export.selection.evidence"
  | SelectionGrade -> "export.selection.grade"
  | SelectionMissing -> "export.selection.missing"
  | SelectionPresentation -> "export.selection.presentation"
  | SelectionReceipt -> "export.selection.receipt"
  | SelectionSource -> "export.selection.source"
  | Source -> "export.source"
  | Specialisation -> "export.specialisation"
  | SpecialisationBinding -> "export.specialisation.binding"
  | SpecialisationPresentation -> "export.specialisation.presentation"
  | SpecialisationReceipt -> "export.specialisation.receipt"
  | SpecialisationView -> "export.specialisation.view"
  | Type -> "export.type"
  | UnsignedAddition -> "export.unsigned.addition"
  | Visibility -> "export.visibility"

type t = {code : code; message : string; primary : Source.range option; related : (Source.range * string) list}
let make ?primary ?(related = []) code message = {code; message; primary; related}
let internal ~target ~phase exn =
  make Internal (Printf.sprintf "internal error while %s for target %s: %s" phase target (Internal_error.describe exn))
let resource_limit ~roots exn = match Control_exception.exhaustion exn with
  | Some exhaustion -> make ResourceLimit
      (Printf.sprintf "%s while exporting %s" exhaustion.message (String.concat ", " roots))
  | None -> invalid_arg "Problem.resource_limit requires an exhausted budget"
let phase_resource_limit ~target ~phase ~max_steps exn = match Control_exception.exhaustion exn with
  | Some exhaustion -> make ResourceLimit
      (Printf.sprintf "%s while %s for target %s, under the profile's budget of %d search steps"
         exhaustion.message phase target max_steps)
  | None -> invalid_arg "Problem.phase_resource_limit requires an exhausted budget"
let position (p : Source.position) = J.Object ["line", J.integer p.line; "character", J.integer p.character]
let location (range : Source.range) = J.Object [
    "uri", J.String (Source.uri range.source);
    "version", J.integer (Source.version range.source);
    "range", J.Object ["start", position (Source.position range.source range.start);
                       "end", position (Source.position range.source range.stop)]]
let location_json = location
let json p = J.Object (["code", J.String (code_name p.code); "message", J.String p.message;
    "related", J.Array (List.map (fun (range, message) -> J.Object ["location", location range; "message", J.String message]) p.related)]
    @ Option.fold ~none:[] ~some:(fun range -> ["location", location range]) p.primary)
let text p =
  let prefix = Option.fold ~none:"" ~some:(fun (range : Source.range) ->
      let position = Source.position range.source range.start in
      Printf.sprintf "%s:%d:%d: " (Source.uri range.source) (position.line + 1) (position.character + 1)) p.primary in
  prefix ^ code_name p.code ^ ": " ^ p.message
