{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.FreshDefinition
open import Agda.Core.Metatheory.RawSignatureExtension using (Slot)
open import Agda.Core.Metatheory.RawScopeCompleteness using (AllL; RawSignatureScoped)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.GlobalBodies as Bodies
import Agda.Core.Metatheory.GlobalScopeTransport as Simple
import Agda.Core.Metatheory.GlobalWellFormed as Previous
import Agda.Core.Metatheory.InstalledDefinition as Added
open import Agda.Core.Metatheory.InstalledTable using (cover)
import Agda.Core.Rules.WellFormed as WF

module Agda.Core.Metatheory.CertifiedInstallation where

module @0 Function (xs : List RawDefEntry) (ds : List RawDataEntry) (rs : List RawRecEntry)
  (nm : String) (q : Qty) (a : RawType) (u : RawTerm)
  (let src = MkRawSignature xs ds rs
       e = MkRawDefEntry nm q a (RFunctionDef u))
  (sc : RawSignatureScoped src) (out : Installation src e) where
  private
    g = SC.buildGlobals src
    module S = Success xs ds rs e sc out
    module N = Added.Function xs ds rs nm q a u sc out
    addition = Insert.addition xs ds rs e (accepted out)
    module D = Bodies.Grow (prefix xs e) ds rs sc addition
    module P = Previous (prefix xs e) ds rs sc addition
    module O = SC.Scoped src
    module A = WF {{g}} {{scopedSigOf sc}}
    module B = WF {{SC.buildGlobals (install src e)}} {{scopedSigOf S.scoped}}
    emptyScope : Scope Name
    emptyScope = Monoid.mempty iMonoidScope
    r : Singleton emptyScope
    r = sing emptyScope

  all-definitions : AllL (λ d → D.Supported (rawDefBody d)) xs →
    ((f : Slot xs) → D.Declared f) →
    (old : (f : Slot xs) → A.WfDef f) → ((f : Slot xs) → P.Supported (old f)) →
    {s : Sort {{g}} emptyScope} {b v : Term {{g}} emptyScope} →
    Simple.SimpleType a → Simple.Simple u →
    O.scopeCheckType r a ≡ Right (El s b) → O.scopeCheckTerm r u ≡ Right v →
    (form : S.A.TyTerm CtxEmpty b (sortType {{g}} s)) → S.Supported form →
    (body : S.A.TyTerm CtxEmpty v (El s b)) → S.Supported body →
    (j : Slot (xs ++ (e ∷ []))) → B.WfDef j
  all-definitions hs decl old support sa su ta tu form i body j =
    cover xs e B.WfDef (λ f → P.reuse hs f (decl f) (old f) (support f))
      (N.certify hs sa su ta tu form i body j)
