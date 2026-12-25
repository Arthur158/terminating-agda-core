{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
import Agda.Core.Metatheory.IntrinsicSubstitution
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf; scopedEqOf)
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; Slot; New; embed; embed-lookup; module Extend)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.CheckerCoverage using (attach)
import Agda.Core.Metatheory.RawScopedDependencyBridge as RSDB

module Agda.Core.Metatheory.LevelDeclarationExtension where

rawLevelType : RawType
rawLevelType = REl (RSTyp RLZero) RLevel

-- The entry inversion is the argument used privately by
-- SourceProgramCertificationAudit, here for arbitrary declaration tables.
private
  @0 bind-right-inv : ∀ {A B C : Set} (m : Either A B) {f : B → Either A C} {c : C} →
    (m >>= f) ≡ Right c → Σ[ b ∈ B ] ((m ≡ Right b) × (f b ≡ Right c))
  bind-right-inv (Left _)  ()
  bind-right-inv (Right b) eq = b , (refl , eq)

  @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
  right-inj refl = refl

  opaque
    unfolding SC.Scoped.ScopeCheckThings

    @0 getType-level-from-raw :
      ∀ (rs : RawSignature) (sc : RawSignatureScoped rs) {@0 α : Scope Name}
        (f : NameIn (Globals.defScope (SC.buildGlobals rs))) →
      rawDefType (SC.lookupList (rawDefs rs) f) ≡ rawLevelType →
      getType {{SC.buildGlobals rs}} {α = α} (scopedSigOf sc) f ≡ levelType {{SC.buildGlobals rs}}
    getType-level-from-raw rs sc f eqRaw =
      let eqE = RSDB.ScopedBridge.scopeCheckSignature-defEntry rs (scopedSigOf sc) (scopedEqOf sc) f
          r0  = sing (Monoid.mempty iMonoidScope)
          ty , eqTy , eqR = bind-right-inv (SC.Scoped.scopeCheckType rs r0 (rawDefType (SC.lookupList (rawDefs rs) f))) eqE
          _  , _    , eqR' = bind-right-inv (SC.Scoped.scopeCheckDefBody rs (rawDefBody (SC.lookupList (rawDefs rs) f))) eqR
          eqFst : ty ≡ fst (sigDefs {{SC.buildGlobals rs}} (scopedSigOf sc) f)
          eqFst = cong fst (right-inj eqR')
          eqTyL : ty ≡ levelType {{SC.buildGlobals rs}}
          eqTyL = right-inj (trans (sym eqTy) (cong (SC.Scoped.scopeCheckType rs r0) eqRaw))
      in cong (substType {{SC.buildGlobals rs}} ⌈⌉) (trans (sym eqFst) eqTyL)

@0 Declares : ∀ {xs} → Slot xs → Set
Declares {xs} f = rawDefType (SC.lookupList {f = rawDefName} xs f) ≡ rawLevelType

@0 preserves : ∀ {xs ys} (p : Prefix xs ys) (f : Slot xs) → Declares {xs} f → Declares {ys} (embed p f)
preserves p f h = trans (cong rawDefType (embed-lookup p f)) h

module At (rs : RawSignature) (sc : RawSignatureScoped rs) where
  private
    instance
      @0 ig : Globals
      ig = SC.buildGlobals rs
      @0 sig : Signature
      sig = scopedSigOf sc

  @0 reference : ∀ {@0 α : Scope Name} (Γ : Context α) (f : Slot (rawDefs rs)) →
    Declares {rawDefs rs} f → Γ ⊢ⁱ TDef f ∶ levelType
  reference Γ f h =
    let eq = getType-level-from-raw rs sc f h
        wf = transport (Agda.Core.Metatheory.IntrinsicSubstitution.Formed Γ) (sym eq) level-type
    in transport (λ a → Γ ⊢ⁱ TDef f ∶ a) eq (TyDef , attach TyDef wf 0 tt)

module Grow {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry)
  (sc : RawSignatureScoped (MkRawSignature xs ds rs))
  (fresh : New (Agda.Core.Metatheory.RawScopeCompleteness.RawDefEntryScoped (MkRawSignature ys ds rs)) p) where
  private
    @0 scoped : RawSignatureScoped (MkRawSignature ys ds rs)
    scoped = Extend.signature p ds rs sc fresh
    instance
      @0 ig : Globals
      ig = SC.buildGlobals (MkRawSignature ys ds rs)
      @0 sig : Signature
      sig = scopedSigOf scoped

  @0 reuse : ∀ {@0 α : Scope Name} (Γ : Context α) (f : Slot xs) → Declares {xs} f →
    Γ ⊢ⁱ TDef (embed p f) ∶ levelType
  reuse Γ f h = At.reference (MkRawSignature ys ds rs) scoped Γ (embed p f) (preserves p f h)
