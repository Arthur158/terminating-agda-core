{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax using (Globals; Signature; CtxEmpty; TDef; levelType)
open import Agda.Core.Rules.Intrinsic using (_⊢ⁱ_∶_)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.LevelDeclarationExtension as Level
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.RawSignatureExtension

module Agda.Core.Metatheory.RawSignatureExtensionAudit where

private
  lev = REl (RSTyp RLZero) RLevel
  f = MkRawDefEntry "f" QOmega lev (RFunctionDef RLZero)
  g = MkRawDefEntry "g" QOmega lev (RFunctionDef (RDef 0))
  h = MkRawDefEntry "h" QOmega lev (RFunctionDef (RLMax (RDef 0) (RDef 1)))
  changed = MkRawDefEntry "f" QOmega lev (RFunctionDef (RLSuc RLZero))
  one = f ∷ []
  two = f ∷ g ∷ []
  three = f ∷ g ∷ h ∷ []

  @0 level-ok : ∀ {rs} → RawTypeScoped rs 0 lev
  level-ok = rtyScoped (rssTyp rtLZero) rtLevel

  @0 first : Prefix one two
  first = keep start
  @0 second : Prefix two three
  second = keep (keep start)

  @0 source : RawSignatureScoped (MkRawSignature one [] [])
  source = rawSignatureScoped (allCons (rawDefEntryScoped level-ok (rsdFun rtLZero)) allNil) allNil allNil

@0 additions : New (RawDefEntryScoped (MkRawSignature three [] [])) (compose first second)
additions = (old (suffix (allCons (rawDefEntryScoped level-ok (rsdFun (rtDef z<s)))
    (allCons (rawDefEntryScoped level-ok (rsdFun (rtLMax (rtDef z<s) (rtDef (s<s z<s))))) allNil))))

@0 batch : RawSignatureScoped (MkRawSignature three [] [])
batch = Extend.signature (compose first second) [] [] source additions

@0 original : nthL three 0 (bound (compose first second) z<s) ≡ f
original = old-lookup (compose first second) 0 z<s

-- Matching names, types and quantities do not license a body change.
@0 rejects-replacement : Prefix one (changed ∷ g ∷ []) → ⊥
rejects-replacement ()

open import Agda.Core.Metatheory.RawDefinitionDependencies using
  (rawCheckAcyclic; rdoCons; rdoNil; rsdoFun; rcroDef; rcroLMax)

@0 batch-order : rawCheckAcyclic (MkRawSignature three [] []) id ≡ True
batch-order = acyclic {ord = id} (compose first second) [] [] refl
  (rdoCons (rsdoFun (rcroDef refl))
    (rdoCons (rsdoFun (rcroLMax (rcroDef refl) (rcroDef refl))) rdoNil))

module Reuse where
  private
    instance
      @0 ig : Globals
      ig = SC.buildGlobals (MkRawSignature three [] [])
      @0 sig : Signature
      sig = scopedSigOf batch

  opaque
    unfolding ScopeThings SC.listToScope SC.lookupList embed
    @0 old-name : Slot one
    old-name = ⟨ "f" ⟩ (Zero ⟨ IsZero refl ⟩)

    @0 transported : CtxEmpty ⊢ⁱ TDef (embed (compose first second) old-name) ∶ levelType
    transported = Level.Grow.reuse (compose first second) [] [] source additions CtxEmpty old-name refl
