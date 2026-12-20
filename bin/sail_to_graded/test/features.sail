/* Feature tests: the feature enumeration and the register of implemented
   features, as the model declares them, with IsFeatureImplemented, HaveEL
   and a function that combines them, as EL2Enabled and the system register
   accessors do. */

enum Feature = {FEAT_AA64EL0, FEAT_AA64EL1, FEAT_AA64EL2, FEAT_AA64EL3, FEAT_FGT, FEAT_RAS}

register FeatureImpl : vector(6, bool)
register FEAT_RAS_IMPLEMENTED : bool = true

/* The feature array is ordinary mutable model state. */
val WriteFirstFeature : bool -> unit
function WriteFirstFeature b = FeatureImpl[0] = b

val ReadFirstFeature : unit -> bool
function ReadFirstFeature () = FeatureImpl[0]

val UpdateTwoFeatures : (bool, bool) -> bool
function UpdateTwoFeatures (a, b) = {
  FeatureImpl[0] = a;
  FeatureImpl[1] = b;
  FeatureImpl[0]
}

val SetAndReadRAS : bool -> bool
function SetAndReadRAS b = { FEAT_RAS_IMPLEMENTED = b; FEAT_RAS_IMPLEMENTED }

val IsFeatureImplemented : Feature -> bool

function IsFeatureImplemented feat = FeatureImpl[num_of_Feature(feat)]

let EL3 : bits(2) = 0b11

let EL2 : bits(2) = 0b10

val HaveEL : bits(2) -> bool

function HaveEL el =
    if el == EL3 then IsFeatureImplemented(FEAT_AA64EL3)
    else if el == EL2 then IsFeatureImplemented(FEAT_AA64EL2)
    else true

val HaveRASExt : unit -> bool

function HaveRASExt () = IsFeatureImplemented(FEAT_RAS)

val FineGrainedTrapsEnabled : bits(1) -> bool

function FineGrainedTrapsEnabled fgten =
    IsFeatureImplemented(FEAT_FGT) & (not_bool(HaveEL(EL3)) | fgten == 0b1)

/* A caller before its callee still belongs inside the feature locale. */
val BeforeFeatures : unit -> bool
val LaterFeatures : unit -> bool
function BeforeFeatures () = LaterFeatures()
function LaterFeatures () = IsFeatureImplemented(FEAT_RAS) & IsFeatureImplemented(FEAT_FGT)

/* The source enumeration has no generated type or constructors. Direct uses
   and their callers must be refused, while feature tests above remain valid. */
val PickFeature : unit -> Feature
function PickFeature () = FEAT_RAS

val SameFeature : unit -> bool
function SameFeature () = FEAT_RAS == FEAT_FGT

val CallsPickFeature : unit -> Feature
function CallsPickFeature () = PickFeature()
