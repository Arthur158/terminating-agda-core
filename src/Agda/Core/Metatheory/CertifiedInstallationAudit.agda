{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.FreshDefinition
open import Agda.Core.Metatheory.RawSignatureExtension using (Slot)
open import Agda.Core.Metatheory.RawScopeCompleteness
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.GlobalScopeTransport as Simple
import Agda.Core.Metatheory.CertifiedInstallation as Install
import Agda.Core.Rules.WellFormed as WF

module Agda.Core.Metatheory.CertifiedInstallationAudit where

module @0 Example where
  lev = REl (RSTyp RLZero) RLevel
  f = MkRawDefEntry "f" QOmega lev (RFunctionDef RLZero)
  xs = f ∷ []
  src = MkRawSignature xs [] []
  u = RLSuc (RDef 0)
  next = MkRawDefEntry "next" QOmega lev (RFunctionDef u)
  sc : RawSignatureScoped src
  sc = rawSignatureScoped (allCons (rawDefEntryScoped
    (rtyScoped (rssTyp rtLZero) rtLevel) (rsdFun rtLZero)) allNil) allNil allNil
  result : Installation src next
  result = installedAtEnd (install src next) refl
    (rawDefEntryScoped (rtyScoped (rssTyp rtLZero) rtLevel) (rsdFun (rtLSuc (rtDef z<s))))
  successful : tryInstall src next ≡ Just result
  successful = refl
  module S = Success xs [] [] next sc result
  module C = Install.Function xs [] [] "next" QOmega lev u sc result
  module A = WF {{SC.buildGlobals src}} {{scopedSigOf sc}}
  module B = WF {{SC.buildGlobals (install src next)}} {{scopedSigOf S.scoped}}
  opaque
    unfolding ScopedProofs.scopeCheckSignature-complete SC.Scoped.ScopeCheckThings
      ScopeThings SC.listToScope SC.lookupList SC.scopeCheckNatIn SC.scopeCheckNatInGo
    prior : (i : Slot xs) → A.WfDef i
    prior i@(⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) =
      A.MkWfFunDef i TLZero refl S.A.TyLevel S.A.TyLZero
    prior (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))
    table : (i : Slot (f ∷ next ∷ [])) → B.WfDef i
    table = C.all-definitions (allCons Simple.lz allNil)
      (λ where
        (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) → Simple.el (Simple.typ Simple.lz) Simple.level
        (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)))
      prior (λ where
        (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) → tt , tt
        (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)))
      {s = levelSort {{SC.buildGlobals src}}} {b = TLevel}
      {v = TLSuc (TDef (⟨ "f" ⟩ (Zero ⟨ IsZero refl ⟩)))}
      (Simple.el (Simple.typ Simple.lz) Simple.level) (Simple.ls (Simple.def 0))
      refl refl S.A.TyLevel tt (S.A.TyLSuc S.A.TyDef) (Simple.el (Simple.typ Simple.lz) Simple.level)

    automatic-table : (i : Slot (f ∷ next ∷ [])) → B.WfDef i
    automatic-table = C.certify-table prior
      (λ where
        (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) → tt , tt
        (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩)))
      {s = levelSort {{SC.buildGlobals src}}} {b = TLevel}
      {v = TLSuc (TDef (⟨ "f" ⟩ (Zero ⟨ IsZero refl ⟩)))}
      refl refl S.A.TyLevel tt (S.A.TyLSuc S.A.TyDef) tt
