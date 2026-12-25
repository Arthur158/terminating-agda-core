{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Reflection.Checked
open import Agda.Core.Metatheory.SignatureEventual using (EventuallyEither)
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
open import Agda.Core.Metatheory.DeclarativeSignatureBridge

-- | Part XIV: Whole-Signature Raw Annotation Correspondence and
-- Elaborated Signature Verification (`EventuallyDep (verify rs')`).
--
-- Connects raw-level annotation insertion (`AnnotatedRawSignature rs rs'`)
-- and raw annotation stripping (`stripRawTerm`) directly to C07's
-- `GenDependentSignature` and public `verify`.
module Agda.Core.Metatheory.SignatureElaboration where

-- =========================================================================
-- 1. Raw-level annotation relation & stripping (source fidelity for RawTerm)
-- =========================================================================

data AnnotatedRawTerm : RawTerm → RawTerm → Set where
  artRefl : ∀ (u : RawTerm) → AnnotatedRawTerm u u
  artWrap : ∀ {u u' : RawTerm} (a : RawType) → AnnotatedRawTerm u u' → AnnotatedRawTerm u (RAnn u' a)
  artLam  : ∀ {u u' : RawTerm} → AnnotatedRawTerm u u' → AnnotatedRawTerm (RLam u) (RLam u')
  artApp  : ∀ {u u' v v' : RawTerm} →
            AnnotatedRawTerm u u' → AnnotatedRawTerm v v' →
            AnnotatedRawTerm (RApp u v) (RApp u' v')
  artLet  : ∀ {u u' v v' : RawTerm} →
            AnnotatedRawTerm u u' → AnnotatedRawTerm v v' →
            AnnotatedRawTerm (RLet u v) (RLet u' v')
  artProj : ∀ (r f : Nat) {u u' : RawTerm} →
            AnnotatedRawTerm u u' → AnnotatedRawTerm (RProj r u f) (RProj r u' f)
  artLSuc : ∀ {u u' : RawTerm} → AnnotatedRawTerm u u' → AnnotatedRawTerm (RLSuc u) (RLSuc u')
  artLMax : ∀ {u u' v v' : RawTerm} →
            AnnotatedRawTerm u u' → AnnotatedRawTerm v v' →
            AnnotatedRawTerm (RLMax u v) (RLMax u' v')
  artAnn  : ∀ {u u' : RawTerm} (a : RawType) →
            AnnotatedRawTerm u u' → AnnotatedRawTerm (RAnn u a) (RAnn u' a)

stripRawTerm : RawTerm → RawTerm
stripRawTerm (RApp u v)   = RApp (stripRawTerm u) (stripRawTerm v)
stripRawTerm (RLam u)     = RLam (stripRawTerm u)
stripRawTerm (RLet u v)   = RLet (stripRawTerm u) (stripRawTerm v)
stripRawTerm (RProj r u f) = RProj r (stripRawTerm u) f
stripRawTerm (RLSuc u)    = RLSuc (stripRawTerm u)
stripRawTerm (RLMax u v)  = RLMax (stripRawTerm u) (stripRawTerm v)
stripRawTerm (RAnn u _)   = stripRawTerm u
stripRawTerm u@(RVar _)         = u
stripRawTerm u@(RDef _)         = u
stripRawTerm u@(RData _ _ _)    = u
stripRawTerm u@(RRec _ _)       = u
stripRawTerm u@(RDataCon _ _ _) = u
stripRawTerm u@(RRecCon _ _)    = u
stripRawTerm u@(RCase _ _ _ _)  = u
stripRawTerm u@(RPi _ _ _)      = u
stripRawTerm u@(RSort _)        = u
stripRawTerm RLevel             = RLevel
stripRawTerm RLZero             = RLZero
stripRawTerm u@(RPrimTy _)      = u
stripRawTerm u@(RLit _)         = u

@0 annotatedRawTerm-strip : ∀ {u u' : RawTerm} →
  AnnotatedRawTerm u u' → stripRawTerm u' ≡ stripRawTerm u
annotatedRawTerm-strip (artRefl _)   = refl
annotatedRawTerm-strip (artWrap _ p) = annotatedRawTerm-strip p
annotatedRawTerm-strip (artLam p)    = cong RLam (annotatedRawTerm-strip p)
annotatedRawTerm-strip (artApp p q)  = cong₂ RApp (annotatedRawTerm-strip p) (annotatedRawTerm-strip q)
annotatedRawTerm-strip (artLet p q)  = cong₂ RLet (annotatedRawTerm-strip p) (annotatedRawTerm-strip q)
annotatedRawTerm-strip (artProj r f p) = cong (λ t → RProj r t f) (annotatedRawTerm-strip p)
annotatedRawTerm-strip (artLSuc p)   = cong RLSuc (annotatedRawTerm-strip p)
annotatedRawTerm-strip (artLMax p q) = cong₂ RLMax (annotatedRawTerm-strip p) (annotatedRawTerm-strip q)
annotatedRawTerm-strip (artAnn _ p)  = annotatedRawTerm-strip p

data AnnotatedRawSigDef : RawSigDef → RawSigDef → Set where
  arsAxiom : AnnotatedRawSigDef RAxiomDef RAxiomDef
  arsFun   : ∀ {b b' : RawTerm} → AnnotatedRawTerm b b' →
             AnnotatedRawSigDef (RFunctionDef b) (RFunctionDef b')

data AnnotatedRawDefEntry : RawDefEntry → RawDefEntry → Set where
  ardEntry : ∀ (nm : String) (q : Qty) (ty : RawType) {b b' : RawSigDef} →
             AnnotatedRawSigDef b b' →
             AnnotatedRawDefEntry (MkRawDefEntry nm q ty b) (MkRawDefEntry nm q ty b')

data AnnotatedRawDefs : List RawDefEntry → List RawDefEntry → Set where
  ardsNil  : AnnotatedRawDefs [] []
  ardsCons : ∀ {d d' : RawDefEntry} {ds ds' : List RawDefEntry} →
             AnnotatedRawDefEntry d d' → AnnotatedRawDefs ds ds' →
             AnnotatedRawDefs (d ∷ ds) (d' ∷ ds')

-- Two raw signatures are annotation-related iff they have the exact same
-- datatypes and records, and every definition preserves name, quantity, and
-- declared type while inserting only `RAnn` wrappers in its function body.
data AnnotatedRawSignature : RawSignature → RawSignature → Set where
  arsSig : ∀ {defs defs' : List RawDefEntry}
           (datas : List RawDataEntry) (recs : List RawRecEntry) →
           AnnotatedRawDefs defs defs' →
           AnnotatedRawSignature (MkRawSignature defs datas recs)
                                 (MkRawSignature defs' datas recs)

-- =========================================================================
-- 2. Whole-signature elaboration record & public verification theorems
-- =========================================================================

record ElaboratedRawSignature (rs : RawSignature) : Set where
  constructor mkElabRawSig
  field
    ersTarget  : RawSignature
    @0 ersAnn  : AnnotatedRawSignature rs ersTarget
    @0 ersGen  : GenDependentSignature ersTarget

open ElaboratedRawSignature public

@0 elaborated-signature-checkRaw : ∀ {rs : RawSignature} →
  ElaboratedRawSignature rs →
  Σ[ rs' ∈ RawSignature ]
    (AnnotatedRawSignature rs rs' × EventuallyEither (SC.Scoped.checkRawSignature rs'))
elaborated-signature-checkRaw ers =
  ersTarget ers , ersAnn ers , genDependent-signature-complete (ersGen ers)

@0 elaborated-signature-verify : ∀ {rs : RawSignature} →
  ElaboratedRawSignature rs →
  Σ[ rs' ∈ RawSignature ]
    (AnnotatedRawSignature rs rs' × EventuallyDep (verify rs'))
elaborated-signature-verify ers =
  ersTarget ers , ersAnn ers , genDependent-verify-complete (ersGen ers)
