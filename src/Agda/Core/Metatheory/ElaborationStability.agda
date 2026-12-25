{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.DeclarativeBidirectionalBridge
open import Agda.Core.Metatheory.StructuralAnnotations
open import Agda.Core.Metatheory.AnnotationErasure
open import Agda.Core.Metatheory.ConversionElaboration

-- | Part XIII: Elaboration Stability, Identity on Already-Bidirectional Terms,
-- Idempotence, and Exact Annotation Insertion Bounds.
module Agda.Core.Metatheory.ElaborationStability
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 x : Name
  @0 α : Scope Name
  @0 rγ : RScope Name
  @0 d : NameData
  @0 c : NameDataCon d
  @0 cs : RScope (NameDataCon d)
  @0 Γ : Context α
  @0 u : Term α
  @0 a b : Type α

-- =========================================================================
-- 1. Identity on already-bidirectional terms & idempotence
-- =========================================================================

@0 already-genCheck-identity : GenCheck Γ u a →
  Σ[ ec ∈ ElaboratedCheck Γ u a ] (ecTerm ec ≡ u)
already-genCheck-identity {u = u} chk =
  mkElabCheck u (annTerm-refl u) chk , refl

@0 already-genSynth-identity : GenSynth Γ u a →
  Σ[ es ∈ ElaboratedSynth Γ u a ] (esTerm es ≡ u)
already-genSynth-identity {u = u} syn =
  mkElabSynth u (annTerm-refl u) syn , refl

-- Idempotence: re-elaborating an already-elaborated term produces the exact
-- same term with ZERO additional annotations!
@0 elabCheck-idempotent : (ec : ElaboratedCheck Γ u a) →
  Σ[ ec' ∈ ElaboratedCheck Γ (ecTerm ec) a ] (ecTerm ec' ≡ ecTerm ec)
elabCheck-idempotent ec = already-genCheck-identity (ecCheck ec)

@0 elabSynth-idempotent : (es : ElaboratedSynth Γ u a) →
  Σ[ es' ∈ ElaboratedSynth Γ (esTerm es) a ] (esTerm es' ≡ esTerm es)
elabSynth-idempotent es = already-genSynth-identity (esSynth es)

-- =========================================================================
-- 2. Exact count of newly inserted TAnn annotations & conversion-chain bound
-- =========================================================================

countInserted     : ∀ {u u' : Term α} → AnnotatedTerm u u' → Nat
countInsertedS    : ∀ {us us' : TermS α rγ} → AnnotatedTermS us us' → Nat
countInsertedType : ∀ {a a' : Type α} → AnnotatedType a a' → Nat
countInsertedSort : ∀ {s s' : Sort α} → AnnotatedSort s s' → Nat
countInsertedBr   : ∀ {@0 d : NameData} {@0 c : NameDataCon d} {b b' : Branch α {d = d} c} → AnnotatedBranch b b' → Nat
countInsertedBrs  : ∀ {@0 d : NameData} {@0 cs : RScope (NameDataCon d)} {bs bs' : Branches α d cs} → AnnotatedBranches bs bs' → Nat

countInserted (atWrap _ p)        = suc (countInserted p)
countInserted (atVar _)           = zero
countInserted (atDef _)           = zero
countInserted (atData _ ps is)    = countInsertedS ps + countInsertedS is
countInserted (atRec _ ps)        = countInsertedS ps
countInserted (atDataCon _ us)    = countInsertedS us
countInserted (atRecCon _ us)     = countInsertedS us
countInserted (atLam p)           = countInserted p
countInserted (atApp p q)         = countInserted p + countInserted q
countInserted (atProj _ p)        = countInserted p
countInserted (atCase _ _ pu pbs pm) = countInserted pu + (countInsertedBrs pbs + countInsertedType pm)
countInserted (atPi _ pa pb)      = countInsertedType pa + countInsertedType pb
countInserted (atSort p)          = countInsertedSort p
countInserted atLevel             = zero
countInserted atLZero             = zero
countInserted (atLSuc p)          = countInserted p
countInserted (atLMax p q)        = countInserted p + countInserted q
countInserted (atPrimTy _)        = zero
countInserted (atLit _)           = zero
countInserted (atLet p q)         = countInserted p + countInserted q
countInserted (atAnn p pa)        = countInserted p + countInsertedType pa

countInsertedS atsNil         = zero
countInsertedS (atsCons p ps) = countInserted p + countInsertedS ps

countInsertedType (atyEl ps pu) = countInsertedSort ps + countInserted pu

countInsertedSort (asTyp p)     = countInserted p
countInsertedSort (asProp p)    = countInserted p
countInsertedSort (asSSet p)    = countInserted p
countInsertedSort (asInf _)     = zero
countInsertedSort (asPropInf _) = zero
countInsertedSort (asSSetInf _) = zero

countInsertedBr (abBranch _ _ p) = countInserted p
countInsertedBr (abAbsurd _ _)   = zero

countInsertedBrs absNil         = zero
countInsertedBrs (absCons p ps) = countInsertedBr p + countInsertedBrs ps

-- Exact bound on stepwise conversion-chain elaboration:
-- a chain of `k` steps inserts EXACTLY `k` additional `TAnn` wrappers!
private
  @0 plus-zero-r : (n : Nat) → n + zero ≡ n
  plus-zero-r zero    = refl
  plus-zero-r (suc n) = cong suc (plus-zero-r n)

  @0 plus-suc-r : (m n : Nat) → m + suc n ≡ suc (m + n)
  plus-suc-r zero    _ = refl
  plus-suc-r (suc m) n = cong suc (plus-suc-r m n)

@0 conversion-chain-insert-exact : ∀ {Γ : Context α} {u : Term α} {a b : Type α}
  (ec : ElaboratedCheck Γ u a) (chain : SupportedStepChain Γ a b) →
  countInserted (ecAnn (elaborate-conversion-chain ec chain))
    ≡ countInserted (ecAnn ec) + stepChain-len chain
conversion-chain-insert-exact ec sscNil = sym (plus-zero-r (countInserted (ecAnn ec)))
conversion-chain-insert-exact ec (sscCons formA levA frag rest) =
  trans (conversion-chain-insert-exact (elaborate-conversion-step ec formA levA frag) rest)
        (sym (plus-suc-r (countInserted (ecAnn ec)) (stepChain-len rest)))
