{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination using (funArity)
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.SignatureElaboration

-- | Parts XIV & XVII: Executable Raw Annotation Plans, General Scope
-- Preservation, and `funArity` Compatibility.
--
-- Provides the constructive raw-level elaboration machinery needed to resolve
-- C08 Limitation D:
--   1. Executable `RawAnnotationPlan`, `applyRawPlan`, `applyRawSigPlan`.
--   2. Unconditional `applyRawPlan-annotated` & `applyRawSigPlan-annotated`
--      (constructing `AnnotatedRawSignature rs (applyRawSigPlan ps rs)`).
--   3. General `applyRawSigPlan-scoped : RawSignatureScoped rs → ... →
--      RawSignatureScoped (applyRawSigPlan ps rs)` for arbitrary signatures
--      (preserving all defs, datas, and recs!).
--   4. Part XVII: `TopLamPreserving` proves that interior `TAnn` insertion
--      preserves `funArity`, while wrapping a top-level `TLam` in `TAnn`
--      strictly changes `funArity` (`Suc _ ≠ Zero`).
module Agda.Core.Metatheory.RawElaborationCorrespondence where

-- =========================================================================
-- 1. Executable RawAnnotationPlan & RawSignature Transformation
-- =========================================================================

data RawAnnotationPlan : Set where
  rpKeep : RawAnnotationPlan
  rpWrap : RawType → RawAnnotationPlan → RawAnnotationPlan
  rpApp  : RawAnnotationPlan → RawAnnotationPlan → RawAnnotationPlan
  rpLam  : RawAnnotationPlan → RawAnnotationPlan
  rpLet  : RawAnnotationPlan → RawAnnotationPlan → RawAnnotationPlan
  rpProj : RawAnnotationPlan → RawAnnotationPlan
  rpLSuc : RawAnnotationPlan → RawAnnotationPlan
  rpLMax : RawAnnotationPlan → RawAnnotationPlan → RawAnnotationPlan

rawPlanInsertCount : RawAnnotationPlan → Nat
rawPlanInsertCount rpKeep       = zero
rawPlanInsertCount (rpWrap _ p) = suc (rawPlanInsertCount p)
rawPlanInsertCount (rpApp p q)  = rawPlanInsertCount p + rawPlanInsertCount q
rawPlanInsertCount (rpLam p)    = rawPlanInsertCount p
rawPlanInsertCount (rpLet p q)  = rawPlanInsertCount p + rawPlanInsertCount q
rawPlanInsertCount (rpProj p)   = rawPlanInsertCount p
rawPlanInsertCount (rpLSuc p)   = rawPlanInsertCount p
rawPlanInsertCount (rpLMax p q) = rawPlanInsertCount p + rawPlanInsertCount q

applyRawPlan : RawAnnotationPlan → RawTerm → RawTerm
applyRawPlan rpKeep       u             = u
applyRawPlan (rpWrap a p) u             = RAnn (applyRawPlan p u) a
applyRawPlan (rpApp p q)  (RApp u v)    = RApp (applyRawPlan p u) (applyRawPlan q v)
applyRawPlan (rpApp _ _)  u             = u
applyRawPlan (rpLam p)    (RLam u)      = RLam (applyRawPlan p u)
applyRawPlan (rpLam _)    u             = u
applyRawPlan (rpLet p q)  (RLet u v)    = RLet (applyRawPlan p u) (applyRawPlan q v)
applyRawPlan (rpLet _ _)  u             = u
applyRawPlan (rpProj p)   (RProj r u f) = RProj r (applyRawPlan p u) f
applyRawPlan (rpProj _)   u             = u
applyRawPlan (rpLSuc p)   (RLSuc u)     = RLSuc (applyRawPlan p u)
applyRawPlan (rpLSuc _)   u             = u
applyRawPlan (rpLMax p q) (RLMax u v)   = RLMax (applyRawPlan p u) (applyRawPlan q v)
applyRawPlan (rpLMax _ _) u             = u

applyRawSigDefPlan : RawAnnotationPlan → RawSigDef → RawSigDef
applyRawSigDefPlan _ RAxiomDef        = RAxiomDef
applyRawSigDefPlan p (RFunctionDef b) = RFunctionDef (applyRawPlan p b)

applyRawDefPlan : RawAnnotationPlan → RawDefEntry → RawDefEntry
applyRawDefPlan p (MkRawDefEntry nm q ty body) =
  MkRawDefEntry nm q ty (applyRawSigDefPlan p body)

applyRawDefsPlan : List RawAnnotationPlan → List RawDefEntry → List RawDefEntry
applyRawDefsPlan []       ds       = ds
applyRawDefsPlan (_ ∷ _)  []       = []
applyRawDefsPlan (p ∷ ps) (d ∷ ds) = applyRawDefPlan p d ∷ applyRawDefsPlan ps ds

applyRawSigPlan : List RawAnnotationPlan → RawSignature → RawSignature
applyRawSigPlan ps (MkRawSignature defs datas recs) =
  MkRawSignature (applyRawDefsPlan ps defs) datas recs

-- =========================================================================
-- 2. Unconditional Raw Annotation & Structural Shape Preservation
-- =========================================================================

@0 applyRawPlan-annotated : (p : RawAnnotationPlan) (u : RawTerm) →
  AnnotatedRawTerm u (applyRawPlan p u)
applyRawPlan-annotated rpKeep       u             = artRefl u
applyRawPlan-annotated (rpWrap a p) u             = artWrap a (applyRawPlan-annotated p u)
applyRawPlan-annotated (rpApp p q)  (RApp u v)    = artApp (applyRawPlan-annotated p u) (applyRawPlan-annotated q v)
applyRawPlan-annotated (rpApp _ _)  u@(RVar _)    = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RDef _)    = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RData _ _ _) = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RRec _ _)  = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RDataCon _ _ _) = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RRecCon _ _) = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RLam _)    = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RProj _ _ _) = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RCase _ _ _ _) = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RPi _ _ _) = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RSort _)   = artRefl u
applyRawPlan-annotated (rpApp _ _)  RLevel        = artRefl RLevel
applyRawPlan-annotated (rpApp _ _)  RLZero        = artRefl RLZero
applyRawPlan-annotated (rpApp _ _)  u@(RLSuc _)   = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RLMax _ _) = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RPrimTy _) = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RLit _)    = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RLet _ _)  = artRefl u
applyRawPlan-annotated (rpApp _ _)  u@(RAnn _ _)  = artRefl u
applyRawPlan-annotated (rpLam p)    (RLam u)      = artLam (applyRawPlan-annotated p u)
applyRawPlan-annotated (rpLam _)    u@(RVar _)    = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RDef _)    = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RData _ _ _) = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RRec _ _)  = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RDataCon _ _ _) = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RRecCon _ _) = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RApp _ _)  = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RProj _ _ _) = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RCase _ _ _ _) = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RPi _ _ _) = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RSort _)   = artRefl u
applyRawPlan-annotated (rpLam _)    RLevel        = artRefl RLevel
applyRawPlan-annotated (rpLam _)    RLZero        = artRefl RLZero
applyRawPlan-annotated (rpLam _)    u@(RLSuc _)   = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RLMax _ _) = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RPrimTy _) = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RLit _)    = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RLet _ _)  = artRefl u
applyRawPlan-annotated (rpLam _)    u@(RAnn _ _)  = artRefl u
applyRawPlan-annotated (rpLet p q)  (RLet u v)    = artLet (applyRawPlan-annotated p u) (applyRawPlan-annotated q v)
applyRawPlan-annotated (rpLet _ _)  u@(RVar _)    = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RDef _)    = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RData _ _ _) = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RRec _ _)  = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RDataCon _ _ _) = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RRecCon _ _) = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RLam _)    = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RApp _ _)  = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RProj _ _ _) = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RCase _ _ _ _) = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RPi _ _ _) = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RSort _)   = artRefl u
applyRawPlan-annotated (rpLet _ _)  RLevel        = artRefl RLevel
applyRawPlan-annotated (rpLet _ _)  RLZero        = artRefl RLZero
applyRawPlan-annotated (rpLet _ _)  u@(RLSuc _)   = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RLMax _ _) = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RPrimTy _) = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RLit _)    = artRefl u
applyRawPlan-annotated (rpLet _ _)  u@(RAnn _ _)  = artRefl u
applyRawPlan-annotated (rpProj p)   (RProj r u f) = artProj r f (applyRawPlan-annotated p u)
applyRawPlan-annotated (rpProj _)   u@(RVar _)    = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RDef _)    = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RData _ _ _) = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RRec _ _)  = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RDataCon _ _ _) = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RRecCon _ _) = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RLam _)    = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RApp _ _)  = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RCase _ _ _ _) = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RPi _ _ _) = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RSort _)   = artRefl u
applyRawPlan-annotated (rpProj _)   RLevel        = artRefl RLevel
applyRawPlan-annotated (rpProj _)   RLZero        = artRefl RLZero
applyRawPlan-annotated (rpProj _)   u@(RLSuc _)   = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RLMax _ _) = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RPrimTy _) = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RLit _)    = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RLet _ _)  = artRefl u
applyRawPlan-annotated (rpProj _)   u@(RAnn _ _)  = artRefl u
applyRawPlan-annotated (rpLSuc p)   (RLSuc u)     = artLSuc (applyRawPlan-annotated p u)
applyRawPlan-annotated (rpLSuc _)   u@(RVar _)    = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RDef _)    = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RData _ _ _) = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RRec _ _)  = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RDataCon _ _ _) = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RRecCon _ _) = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RLam _)    = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RApp _ _)  = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RProj _ _ _) = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RCase _ _ _ _) = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RPi _ _ _) = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RSort _)   = artRefl u
applyRawPlan-annotated (rpLSuc _)   RLevel        = artRefl RLevel
applyRawPlan-annotated (rpLSuc _)   RLZero        = artRefl RLZero
applyRawPlan-annotated (rpLSuc _)   u@(RLMax _ _) = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RPrimTy _) = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RLit _)    = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RLet _ _)  = artRefl u
applyRawPlan-annotated (rpLSuc _)   u@(RAnn _ _)  = artRefl u
applyRawPlan-annotated (rpLMax p q) (RLMax u v)   = artLMax (applyRawPlan-annotated p u) (applyRawPlan-annotated q v)
applyRawPlan-annotated (rpLMax _ _) u@(RVar _)    = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RDef _)    = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RData _ _ _) = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RRec _ _)  = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RDataCon _ _ _) = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RRecCon _ _) = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RLam _)    = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RApp _ _)  = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RProj _ _ _) = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RCase _ _ _ _) = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RPi _ _ _) = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RSort _)   = artRefl u
applyRawPlan-annotated (rpLMax _ _) RLevel        = artRefl RLevel
applyRawPlan-annotated (rpLMax _ _) RLZero        = artRefl RLZero
applyRawPlan-annotated (rpLMax _ _) u@(RLSuc _)   = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RPrimTy _) = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RLit _)    = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RLet _ _)  = artRefl u
applyRawPlan-annotated (rpLMax _ _) u@(RAnn _ _)  = artRefl u

@0 applyRawPlan-strip : (p : RawAnnotationPlan) (u : RawTerm) →
  stripRawTerm (applyRawPlan p u) ≡ stripRawTerm u
applyRawPlan-strip p u = annotatedRawTerm-strip (applyRawPlan-annotated p u)

@0 annotatedRawDefs-refl : (ds : List RawDefEntry) → AnnotatedRawDefs ds ds
annotatedRawDefs-refl [] = ardsNil
annotatedRawDefs-refl (MkRawDefEntry nm q ty RAxiomDef ∷ ds) =
  ardsCons (ardEntry nm q ty arsAxiom) (annotatedRawDefs-refl ds)
annotatedRawDefs-refl (MkRawDefEntry nm q ty (RFunctionDef b) ∷ ds) =
  ardsCons (ardEntry nm q ty (arsFun (artRefl b))) (annotatedRawDefs-refl ds)

@0 applyRawDefsPlan-annotated : (ps : List RawAnnotationPlan) (ds : List RawDefEntry) →
  AnnotatedRawDefs ds (applyRawDefsPlan ps ds)
applyRawDefsPlan-annotated [] ds = annotatedRawDefs-refl ds
applyRawDefsPlan-annotated (_ ∷ _) [] = ardsNil
applyRawDefsPlan-annotated (p ∷ ps) (MkRawDefEntry nm q ty RAxiomDef ∷ ds) =
  ardsCons (ardEntry nm q ty arsAxiom) (applyRawDefsPlan-annotated ps ds)
applyRawDefsPlan-annotated (p ∷ ps) (MkRawDefEntry nm q ty (RFunctionDef b) ∷ ds) =
  ardsCons (ardEntry nm q ty (arsFun (applyRawPlan-annotated p b))) (applyRawDefsPlan-annotated ps ds)

@0 applyRawSigPlan-annotated : (ps : List RawAnnotationPlan) (rs : RawSignature) →
  AnnotatedRawSignature rs (applyRawSigPlan ps rs)
applyRawSigPlan-annotated ps (MkRawSignature defs datas recs) =
  arsSig datas recs (applyRawDefsPlan-annotated ps defs)

@0 applyRawDefsPlan-len : (ps : List RawAnnotationPlan) (ds : List RawDefEntry) →
  lenL (applyRawDefsPlan ps ds) ≡ lenL ds
applyRawDefsPlan-len []       _        = refl
applyRawDefsPlan-len (_ ∷ _)  []       = refl
applyRawDefsPlan-len (p ∷ ps) (_ ∷ ds) = cong suc (applyRawDefsPlan-len ps ds)

-- =========================================================================
-- 3. GENERAL Raw Scope Preservation Theorem (`applyRawSigPlan-scoped`)
-- =========================================================================

record SameRawSigShape (rs₁ rs₂ : RawSignature) : Set where
  constructor sameRawSigShape
  field
    srssDefsLen : lenL (rawDefs rs₁) ≡ lenL (rawDefs rs₂)
    srssDatas   : rawDatas rs₁ ≡ rawDatas rs₂
    srssRecs    : rawRecs rs₁ ≡ rawRecs rs₂

open SameRawSigShape public

@0 applyRawSigPlan-sameShape : (ps : List RawAnnotationPlan) (rs : RawSignature) →
  SameRawSigShape rs (applyRawSigPlan ps rs)
applyRawSigPlan-sameShape ps (MkRawSignature defs datas recs) =
  sameRawSigShape (sym (applyRawDefsPlan-len ps defs)) refl refl

-- Mutual transport of Raw*Scoped across any two signatures with the same shape!
@0 transport-rawSortScoped : ∀ {rs₁ rs₂ n s} → SameRawSigShape rs₁ rs₂ →
  RawSortScoped rs₁ n s → RawSortScoped rs₂ n s
@0 transport-rawTermScoped : ∀ {rs₁ rs₂ n u} → SameRawSigShape rs₁ rs₂ →
  RawTermScoped rs₁ n u → RawTermScoped rs₂ n u
@0 transport-rawTypeScoped : ∀ {rs₁ rs₂ n ty} → SameRawSigShape rs₁ rs₂ →
  RawTypeScoped rs₁ n ty → RawTypeScoped rs₂ n ty
@0 transport-rawTermSScoped : ∀ {rs₁ rs₂ n k ts} → SameRawSigShape rs₁ rs₂ →
  RawTermSScoped rs₁ n k ts → RawTermSScoped rs₂ n k ts
@0 transport-rawBranchesScoped : ∀ {rs₁ rs₂ n cs idx bs} → SameRawSigShape rs₁ rs₂ →
  RawBranchesScoped rs₁ n cs idx bs → RawBranchesScoped rs₂ n cs idx bs
@0 transport-rawTelScoped : ∀ {rs₁ rs₂ n tel} → SameRawSigShape rs₁ rs₂ →
  RawTelScoped rs₁ n tel → RawTelScoped rs₂ n tel

transport-rawSortScoped sh (rssTyp sl)    = rssTyp (transport-rawTermScoped sh sl)
transport-rawSortScoped sh (rssProp sl)   = rssProp (transport-rawTermScoped sh sl)
transport-rawSortScoped sh (rssSSet sl)   = rssSSet (transport-rawTermScoped sh sl)
transport-rawSortScoped _  (rssInf k)     = rssInf k
transport-rawSortScoped _  (rssPropInf k) = rssPropInf k
transport-rawSortScoped _  (rssSSetInf k) = rssSSetInf k

transport-rawTypeScoped sh (rtyScoped ss st) =
  rtyScoped (transport-rawSortScoped sh ss) (transport-rawTermScoped sh st)

transport-rawTermSScoped _  rtsNil          = rtsNil
transport-rawTermSScoped sh (rtsCons st ts) =
  rtsCons (transport-rawTermScoped sh st) (transport-rawTermSScoped sh ts)

transport-rawBranchesScoped _  rbsNil               = rbsNil
transport-rawBranchesScoped sh (rbsBranch eq sb bs) =
  rbsBranch eq (transport-rawTermScoped sh sb) (transport-rawBranchesScoped sh bs)
transport-rawBranchesScoped sh (rbsAbsurd eq bs)    =
  rbsAbsurd eq (transport-rawBranchesScoped sh bs)

transport-rawTelScoped _  rtelNil          = rtelNil
transport-rawTelScoped sh (rtelCons st tl) =
  rtelCons (transport-rawTypeScoped sh st) (transport-rawTelScoped sh tl)

transport-rawTermScoped _  (rtVar lt) = rtVar lt
transport-rawTermScoped sh (rtDef {f = f} lt) =
  rtDef (subst0 (λ k → f <ℕ k) (srssDefsLen sh) lt)
transport-rawTermScoped {rs₁ = MkRawSignature _ ds₁ _} {rs₂ = MkRawSignature _ ds₂ _}
  sh@(sameRawSigShape _ eqD _) (rtData {d = d} {ps = ps} {is = is} lt sps sis)
  with eqD
... | refl = rtData lt (transport-rawTermSScoped sh sps) (transport-rawTermSScoped sh sis)
transport-rawTermScoped {rs₁ = MkRawSignature _ _ rc₁} {rs₂ = MkRawSignature _ _ rc₂}
  sh@(sameRawSigShape _ _ eqR) (rtRec lt sps)
  with eqR
... | refl = rtRec lt (transport-rawTermSScoped sh sps)
transport-rawTermScoped {rs₁ = MkRawSignature _ ds₁ _} {rs₂ = MkRawSignature _ ds₂ _}
  sh@(sameRawSigShape _ eqD _) (rtDataCon ltD ltC sus)
  with eqD
... | refl = rtDataCon ltD ltC (transport-rawTermSScoped sh sus)
transport-rawTermScoped {rs₁ = MkRawSignature _ _ rc₁} {rs₂ = MkRawSignature _ _ rc₂}
  sh@(sameRawSigShape _ _ eqR) (rtRecCon lt sus)
  with eqR
... | refl = rtRecCon lt (transport-rawTermSScoped sh sus)
transport-rawTermScoped sh (rtLam sb)     = rtLam (transport-rawTermScoped sh sb)
transport-rawTermScoped sh (rtApp su sv)  = rtApp (transport-rawTermScoped sh su) (transport-rawTermScoped sh sv)
transport-rawTermScoped {rs₁ = MkRawSignature _ _ rc₁} {rs₂ = MkRawSignature _ _ rc₂}
  sh@(sameRawSigShape _ _ eqR) (rtProj ltR ltF su)
  with eqR
... | refl = rtProj ltR ltF (transport-rawTermScoped sh su)
transport-rawTermScoped {rs₁ = MkRawSignature _ ds₁ _} {rs₂ = MkRawSignature _ ds₂ _}
  sh@(sameRawSigShape _ eqD _) (rtCase ltD su sbs sm)
  with eqD
... | refl = rtCase ltD (transport-rawTermScoped sh su) (transport-rawBranchesScoped sh sbs) (transport-rawTypeScoped sh sm)
transport-rawTermScoped sh (rtPi sa sb)   = rtPi (transport-rawTypeScoped sh sa) (transport-rawTypeScoped sh sb)
transport-rawTermScoped sh (rtSort ss)    = rtSort (transport-rawSortScoped sh ss)
transport-rawTermScoped _  rtLevel        = rtLevel
transport-rawTermScoped _  rtLZero        = rtLZero
transport-rawTermScoped sh (rtLSuc sl)    = rtLSuc (transport-rawTermScoped sh sl)
transport-rawTermScoped sh (rtLMax s1 s2) = rtLMax (transport-rawTermScoped sh s1) (transport-rawTermScoped sh s2)
transport-rawTermScoped _  (rtPrimTy pt)  = rtPrimTy pt
transport-rawTermScoped _  (rtLit l)      = rtLit l
transport-rawTermScoped sh (rtLet su sv)  = rtLet (transport-rawTermScoped sh su) (transport-rawTermScoped sh sv)
transport-rawTermScoped sh (rtAnn su sty) = rtAnn (transport-rawTermScoped sh su) (transport-rawTypeScoped sh sty)

-- Well-scopedness of a RawAnnotationPlan at depth `n`!
data RawPlanScoped (rs : RawSignature) : Nat → RawAnnotationPlan → Set where
  rpsKeep : ∀ {n} → RawPlanScoped rs n rpKeep
  rpsWrap : ∀ {n ty p} → RawTypeScoped rs n ty → RawPlanScoped rs n p →
            RawPlanScoped rs n (rpWrap ty p)
  rpsApp  : ∀ {n p q} → RawPlanScoped rs n p → RawPlanScoped rs n q →
            RawPlanScoped rs n (rpApp p q)
  rpsLam  : ∀ {n p} → RawPlanScoped rs (suc n) p → RawPlanScoped rs n (rpLam p)
  rpsLet  : ∀ {n p q} → RawPlanScoped rs n p → RawPlanScoped rs (suc n) q →
            RawPlanScoped rs n (rpLet p q)
  rpsProj : ∀ {n p} → RawPlanScoped rs n p → RawPlanScoped rs n (rpProj p)
  rpsLSuc : ∀ {n p} → RawPlanScoped rs n p → RawPlanScoped rs n (rpLSuc p)
  rpsLMax : ∀ {n p q} → RawPlanScoped rs n p → RawPlanScoped rs n q →
            RawPlanScoped rs n (rpLMax p q)

@0 applyRawPlan-scoped : ∀ {rs n u p} →
  RawTermScoped rs n u → RawPlanScoped rs n p →
  RawTermScoped rs n (applyRawPlan p u)
applyRawPlan-scoped su rpsKeep          = su
applyRawPlan-scoped su (rpsWrap sty sp) = rtAnn (applyRawPlan-scoped su sp) sty
applyRawPlan-scoped (rtApp su sv) (rpsApp sp sq) =
  rtApp (applyRawPlan-scoped su sp) (applyRawPlan-scoped sv sq)
applyRawPlan-scoped su@(rtVar _)        (rpsApp _ _) = su
applyRawPlan-scoped su@(rtDef _)        (rpsApp _ _) = su
applyRawPlan-scoped su@(rtData _ _ _)   (rpsApp _ _) = su
applyRawPlan-scoped su@(rtRec _ _)      (rpsApp _ _) = su
applyRawPlan-scoped su@(rtDataCon _ _ _) (rpsApp _ _) = su
applyRawPlan-scoped su@(rtRecCon _ _)   (rpsApp _ _) = su
applyRawPlan-scoped su@(rtLam _)        (rpsApp _ _) = su
applyRawPlan-scoped su@(rtProj _ _ _)   (rpsApp _ _) = su
applyRawPlan-scoped su@(rtCase _ _ _ _) (rpsApp _ _) = su
applyRawPlan-scoped su@(rtPi _ _)       (rpsApp _ _) = su
applyRawPlan-scoped su@(rtSort _)       (rpsApp _ _) = su
applyRawPlan-scoped rtLevel             (rpsApp _ _) = rtLevel
applyRawPlan-scoped rtLZero             (rpsApp _ _) = rtLZero
applyRawPlan-scoped su@(rtLSuc _)       (rpsApp _ _) = su
applyRawPlan-scoped su@(rtLMax _ _)     (rpsApp _ _) = su
applyRawPlan-scoped su@(rtPrimTy _)     (rpsApp _ _) = su
applyRawPlan-scoped su@(rtLit _)        (rpsApp _ _) = su
applyRawPlan-scoped su@(rtLet _ _)      (rpsApp _ _) = su
applyRawPlan-scoped su@(rtAnn _ _)      (rpsApp _ _) = su
applyRawPlan-scoped (rtLam sb)          (rpsLam sp)  = rtLam (applyRawPlan-scoped sb sp)
applyRawPlan-scoped su@(rtVar _)        (rpsLam _)   = su
applyRawPlan-scoped su@(rtDef _)        (rpsLam _)   = su
applyRawPlan-scoped su@(rtData _ _ _)   (rpsLam _)   = su
applyRawPlan-scoped su@(rtRec _ _)      (rpsLam _)   = su
applyRawPlan-scoped su@(rtDataCon _ _ _) (rpsLam _)  = su
applyRawPlan-scoped su@(rtRecCon _ _)   (rpsLam _)   = su
applyRawPlan-scoped su@(rtApp _ _)      (rpsLam _)   = su
applyRawPlan-scoped su@(rtProj _ _ _)   (rpsLam _)   = su
applyRawPlan-scoped su@(rtCase _ _ _ _) (rpsLam _)   = su
applyRawPlan-scoped su@(rtPi _ _)       (rpsLam _)   = su
applyRawPlan-scoped su@(rtSort _)       (rpsLam _)   = su
applyRawPlan-scoped rtLevel             (rpsLam _)   = rtLevel
applyRawPlan-scoped rtLZero             (rpsLam _)   = rtLZero
applyRawPlan-scoped su@(rtLSuc _)       (rpsLam _)   = su
applyRawPlan-scoped su@(rtLMax _ _)     (rpsLam _)   = su
applyRawPlan-scoped su@(rtPrimTy _)     (rpsLam _)   = su
applyRawPlan-scoped su@(rtLit _)        (rpsLam _)   = su
applyRawPlan-scoped su@(rtLet _ _)      (rpsLam _)   = su
applyRawPlan-scoped su@(rtAnn _ _)      (rpsLam _)   = su
applyRawPlan-scoped (rtLet su sv)       (rpsLet sp sq) =
  rtLet (applyRawPlan-scoped su sp) (applyRawPlan-scoped sv sq)
applyRawPlan-scoped su@(rtVar _)        (rpsLet _ _) = su
applyRawPlan-scoped su@(rtDef _)        (rpsLet _ _) = su
applyRawPlan-scoped su@(rtData _ _ _)   (rpsLet _ _) = su
applyRawPlan-scoped su@(rtRec _ _)      (rpsLet _ _) = su
applyRawPlan-scoped su@(rtDataCon _ _ _) (rpsLet _ _) = su
applyRawPlan-scoped su@(rtRecCon _ _)   (rpsLet _ _) = su
applyRawPlan-scoped su@(rtLam _)        (rpsLet _ _) = su
applyRawPlan-scoped su@(rtApp _ _)      (rpsLet _ _) = su
applyRawPlan-scoped su@(rtProj _ _ _)   (rpsLet _ _) = su
applyRawPlan-scoped su@(rtCase _ _ _ _) (rpsLet _ _) = su
applyRawPlan-scoped su@(rtPi _ _)       (rpsLet _ _) = su
applyRawPlan-scoped su@(rtSort _)       (rpsLet _ _) = su
applyRawPlan-scoped rtLevel             (rpsLet _ _) = rtLevel
applyRawPlan-scoped rtLZero             (rpsLet _ _) = rtLZero
applyRawPlan-scoped su@(rtLSuc _)       (rpsLet _ _) = su
applyRawPlan-scoped su@(rtLMax _ _)     (rpsLet _ _) = su
applyRawPlan-scoped su@(rtPrimTy _)     (rpsLet _ _) = su
applyRawPlan-scoped su@(rtLit _)        (rpsLet _ _) = su
applyRawPlan-scoped su@(rtAnn _ _)      (rpsLet _ _) = su
applyRawPlan-scoped (rtProj ltR ltF su) (rpsProj sp) = rtProj ltR ltF (applyRawPlan-scoped su sp)
applyRawPlan-scoped su@(rtVar _)        (rpsProj _)  = su
applyRawPlan-scoped su@(rtDef _)        (rpsProj _)  = su
applyRawPlan-scoped su@(rtData _ _ _)   (rpsProj _)  = su
applyRawPlan-scoped su@(rtRec _ _)      (rpsProj _)  = su
applyRawPlan-scoped su@(rtDataCon _ _ _) (rpsProj _) = su
applyRawPlan-scoped su@(rtRecCon _ _)   (rpsProj _)  = su
applyRawPlan-scoped su@(rtLam _)        (rpsProj _)  = su
applyRawPlan-scoped su@(rtApp _ _)      (rpsProj _)  = su
applyRawPlan-scoped su@(rtCase _ _ _ _) (rpsProj _)  = su
applyRawPlan-scoped su@(rtPi _ _)       (rpsProj _)  = su
applyRawPlan-scoped su@(rtSort _)       (rpsProj _)  = su
applyRawPlan-scoped rtLevel             (rpsProj _)  = rtLevel
applyRawPlan-scoped rtLZero             (rpsProj _)  = rtLZero
applyRawPlan-scoped su@(rtLSuc _)       (rpsProj _)  = su
applyRawPlan-scoped su@(rtLMax _ _)     (rpsProj _)  = su
applyRawPlan-scoped su@(rtPrimTy _)     (rpsProj _)  = su
applyRawPlan-scoped su@(rtLit _)        (rpsProj _)  = su
applyRawPlan-scoped su@(rtLet _ _)      (rpsProj _)  = su
applyRawPlan-scoped su@(rtAnn _ _)      (rpsProj _)  = su
applyRawPlan-scoped (rtLSuc su)         (rpsLSuc sp) = rtLSuc (applyRawPlan-scoped su sp)
applyRawPlan-scoped su@(rtVar _)        (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtDef _)        (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtData _ _ _)   (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtRec _ _)      (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtDataCon _ _ _) (rpsLSuc _) = su
applyRawPlan-scoped su@(rtRecCon _ _)   (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtLam _)        (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtApp _ _)      (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtProj _ _ _)   (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtCase _ _ _ _) (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtPi _ _)       (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtSort _)       (rpsLSuc _)  = su
applyRawPlan-scoped rtLevel             (rpsLSuc _)  = rtLevel
applyRawPlan-scoped rtLZero             (rpsLSuc _)  = rtLZero
applyRawPlan-scoped su@(rtLMax _ _)     (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtPrimTy _)     (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtLit _)        (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtLet _ _)      (rpsLSuc _)  = su
applyRawPlan-scoped su@(rtAnn _ _)      (rpsLSuc _)  = su
applyRawPlan-scoped (rtLMax s1 s2)      (rpsLMax sp sq) =
  rtLMax (applyRawPlan-scoped s1 sp) (applyRawPlan-scoped s2 sq)
applyRawPlan-scoped su@(rtVar _)        (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtDef _)        (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtData _ _ _)   (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtRec _ _)      (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtDataCon _ _ _) (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtRecCon _ _)   (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtLam _)        (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtApp _ _)      (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtProj _ _ _)   (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtCase _ _ _ _) (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtPi _ _)       (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtSort _)       (rpsLMax _ _) = su
applyRawPlan-scoped rtLevel             (rpsLMax _ _) = rtLevel
applyRawPlan-scoped rtLZero             (rpsLMax _ _) = rtLZero
applyRawPlan-scoped su@(rtLSuc _)       (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtPrimTy _)     (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtLit _)        (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtLet _ _)      (rpsLMax _ _) = su
applyRawPlan-scoped su@(rtAnn _ _)      (rpsLMax _ _) = su

-- Transport AllL over entries & construct RawSignatureScoped (applyRawSigPlan ps rs)!
private
  @0 transport-conEntry : ∀ {rs₁ rs₂ dE cE} → SameRawSigShape rs₁ rs₂ →
    RawConEntryScoped rs₁ dE cE → RawConEntryScoped rs₂ dE cE
  transport-conEntry sh (rawConEntryScoped sf six) =
    rawConEntryScoped (transport-rawTelScoped sh sf) (transport-rawTermSScoped sh six)

  @0 transport-allCon : ∀ {rs₁ rs₂ dE cs} → SameRawSigShape rs₁ rs₂ →
    AllL (RawConEntryScoped rs₁ dE) cs → AllL (RawConEntryScoped rs₂ dE) cs
  transport-allCon _  allNil          = allNil
  transport-allCon sh (allCons c cs') = allCons (transport-conEntry sh c) (transport-allCon sh cs')

  @0 transport-dataEntry : ∀ {rs₁ rs₂ dE} → SameRawSigShape rs₁ rs₂ →
    RawDataEntryScoped rs₁ dE → RawDataEntryScoped rs₂ dE
  transport-dataEntry sh (rawDataEntryScoped ss sp si sc) =
    rawDataEntryScoped (transport-rawSortScoped sh ss) (transport-rawTelScoped sh sp)
      (transport-rawTelScoped sh si) (transport-allCon sh sc)

  @0 transport-allData : ∀ {rs₁ rs₂ ds} → SameRawSigShape rs₁ rs₂ →
    AllL (RawDataEntryScoped rs₁) ds → AllL (RawDataEntryScoped rs₂) ds
  transport-allData _  allNil          = allNil
  transport-allData sh (allCons d ds') = allCons (transport-dataEntry sh d) (transport-allData sh ds')

  @0 transport-recEntry : ∀ {rs₁ rs₂ rE} → SameRawSigShape rs₁ rs₂ →
    RawRecEntryScoped rs₁ rE → RawRecEntryScoped rs₂ rE
  transport-recEntry sh (rawRecEntryScoped ss sp sf) =
    rawRecEntryScoped (transport-rawSortScoped sh ss) (transport-rawTelScoped sh sp)
      (transport-rawTelScoped sh sf)

  @0 transport-allRec : ∀ {rs₁ rs₂ rcs} → SameRawSigShape rs₁ rs₂ →
    AllL (RawRecEntryScoped rs₁) rcs → AllL (RawRecEntryScoped rs₂) rcs
  transport-allRec _  allNil          = allNil
  transport-allRec sh (allCons r rs') = allCons (transport-recEntry sh r) (transport-allRec sh rs')

  @0 transport-defEntry : ∀ {rs₁ rs₂ e} → SameRawSigShape rs₁ rs₂ →
    RawDefEntryScoped rs₁ e → RawDefEntryScoped rs₂ e
  transport-defEntry {e = MkRawDefEntry _ _ _ _} sh (rawDefEntryScoped sty rsdAxiom) =
    rawDefEntryScoped (transport-rawTypeScoped sh sty) rsdAxiom
  transport-defEntry {e = MkRawDefEntry _ _ _ _} sh (rawDefEntryScoped sty (rsdFun sb)) =
    rawDefEntryScoped (transport-rawTypeScoped sh sty) (rsdFun (transport-rawTermScoped sh sb))

  @0 apply-allDefs-scoped : ∀ {rs₁ rs₂} (sh : SameRawSigShape rs₁ rs₂)
    (ps : List RawAnnotationPlan) {ds : List RawDefEntry} →
    AllL (RawDefEntryScoped rs₁) ds →
    AllL (RawPlanScoped rs₁ 0) ps →
    AllL (RawDefEntryScoped rs₂) (applyRawDefsPlan ps ds)
  apply-allDefs-scoped _  []       allNil          _               = allNil
  apply-allDefs-scoped sh []       (allCons d ds)  _               =
    allCons (transport-defEntry sh d) (apply-allDefs-scoped sh [] ds allNil)
  apply-allDefs-scoped _  (_ ∷ _)  allNil          _               = allNil
  apply-allDefs-scoped sh (p ∷ ps) {ds = MkRawDefEntry _ _ _ _ ∷ _}
    (allCons (rawDefEntryScoped sty rsdAxiom) ds) (allCons _ sps) =
    allCons (rawDefEntryScoped (transport-rawTypeScoped sh sty) rsdAxiom)
            (apply-allDefs-scoped sh ps ds sps)
  apply-allDefs-scoped sh (p ∷ ps) {ds = MkRawDefEntry _ _ _ _ ∷ _}
    (allCons (rawDefEntryScoped sty (rsdFun sb)) ds) (allCons sp sps) =
    allCons (rawDefEntryScoped (transport-rawTypeScoped sh sty)
              (rsdFun (transport-rawTermScoped sh (applyRawPlan-scoped sb sp))))
            (apply-allDefs-scoped sh ps ds sps)

-- MAIN GENERAL RAW SCOPE PRESERVATION THEOREM:
-- Applying ANY well-scoped list of RawAnnotationPlans to ANY well-scoped
-- RawSignature (arbitrary defs, datas, recs) CONSTRUCTIVELY produces
-- `RawSignatureScoped (applyRawSigPlan ps rs)`!
@0 applyRawSigPlan-scoped : (ps : List RawAnnotationPlan) {rs : RawSignature} →
  RawSignatureScoped rs →
  AllL (RawPlanScoped rs 0) ps →
  RawSignatureScoped (applyRawSigPlan ps rs)
applyRawSigPlan-scoped ps {rs = MkRawSignature defs datas recs} (rawSignatureScoped sdefs sdatas srecs) sps =
  let sh = applyRawSigPlan-sameShape ps (MkRawSignature defs datas recs)
  in rawSignatureScoped
       (apply-allDefs-scoped sh ps sdefs sps)
       (transport-allData sh sdatas)
       (transport-allRec sh srecs)

-- =========================================================================
-- 4. Part XVII: `funArity` Preservation & Outer-`TAnn` Boundary
-- =========================================================================

module ArityCompatibility {{@0 globals : Globals}} {{@0 sig : Signature}} where
  private variable
    @0 x : Name
    @0 α : Scope Name

  -- An elaborated body preserves top-level lambdas iff it does not wrap a
  -- top-level `TLam` in `TAnn` (interior `TAnn` wrappers are completely free!).
  data TopLamPreserving : ∀ {@0 α : Scope Name} → Term α → Term α → Set where
    tlpLam  : ∀ {@0 x : Name} {u u' : Term (α ▸ x)} →
              TopLamPreserving u u' →
              TopLamPreserving (TLam x u) (TLam x u')
    tlpBody : ∀ {u u' : Term α} →
              funArity u ≡ Zero → funArity u' ≡ Zero →
              TopLamPreserving u u'

  -- Positive theorem: any top-lambda-preserving elaboration preserves `funArity`!
  @0 topLamPreserving-funArity : ∀ {u u' : Term α} →
    TopLamPreserving u u' → funArity u' ≡ funArity u
  topLamPreserving-funArity (tlpLam p)       = cong Suc (topLamPreserving-funArity p)
  topLamPreserving-funArity (tlpBody eq1 eq2) = trans eq2 (sym eq1)

  -- Negative boundary theorem: wrapping a top-level `TLam` in `TAnn` STRICTLY
  -- changes `funArity` from `Suc _` to `Zero`!
  @0 outer-tann-changes-funArity : ∀ {@0 x : Name} (u : Term (α ▸ x)) (a : Type α) →
    funArity (TAnn (TLam x u) a) ≡ funArity (TLam x u) → ⊥
  outer-tann-changes-funArity _ _ ()
