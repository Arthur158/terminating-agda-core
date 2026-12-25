{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; keep; start)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.AllRawSyntax as All
import Agda.Core.Metatheory.GlobalScopeTransport as Transport
import Agda.Core.Metatheory.ScopedSignatureExtension as Map

module Agda.Core.Metatheory.FullScopeAudit where

-- The old global is used in a constructor argument and beneath a pattern
-- binder. The motive refers to its own scrutinee binder. Only scope is tested.
private
  s = RSTyp RLZero
  a = REl s RLevel
  fields : List (Qty × RawType)
  fields = (QOmega , a) ∷ []
  ds = MkRawDataEntry "D" s [] []
    (MkRawConEntry "box" fields [] ∷ MkRawConEntry "none" [] [] ∷ []) ∷ []
  rs = MkRawRecEntry "R" s False False [] fields ∷ []
  f = MkRawDefEntry "f" QOmega a (RFunctionDef RLZero)
  g = MkRawDefEntry "g" QOmega a (RFunctionDef (RDef 0))
  xs = f ∷ []
  ys = f ∷ g ∷ []
  p : Prefix xs ys
  p = keep start
  module A = SC.Scoped (MkRawSignature xs ds rs)
  module B = SC.Scoped (MkRawSignature ys ds rs)
  module E = Map p ds rs
  module G = Transport.Grow p ds rs
  empty : Scope Name
  empty = Monoid.mempty iMonoidScope
  r : Singleton empty
  r = sing empty
  box = RAnn (RDataCon 0 0 (RDef 0 ∷ [])) (REl s (RData 0 [] []))
  wrapped = RAnn (RRecCon 0 (RLMax (RVar 0) (RDef 0) ∷ [])) (REl s (RRec 0 []))
  motive = REl s (RVar 0)
  arms = RBBranch 0 (RProj 0 wrapped 0) ∷ RBAbsurd 1 ∷ []
  test = RCase 0 box arms motive

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToScope SC.lookupList
    SC.listToRScope SC.lookupListR SC.scopeCheckNatIn SC.scopeCheckNatInGo
    SC.scopeCheckNatInR SC.scopeCheckNatInRGo SC.mapRList SC.rScopeRun
    SC.singListScope SC.singListRScope Globals.AllNameCon extScope
  @0 source : Term {{SC.buildGlobals (MkRawSignature xs ds rs)}} empty
  source = extract (A.scopeCheckTerm r test) tt
  @0 moved : B.scopeCheckTerm r test ≡ Right (E.term source)
  moved = G.tm r (All.term test) {x = source} refl

  @0 rejects : ∀ {X : Set} → Either String X → Set
  rejects (Left _) = ⊤
  rejects (Right _) = ⊥
  @0 swapped : rejects (B.scopeCheckTerm r (RCase 0 box (RBAbsurd 1 ∷ RBAbsurd 0 ∷ []) motive))
  swapped = tt
  @0 escaped : rejects (B.scopeCheckTerm r (RCase 0 box
    (RBBranch 0 (RVar 1) ∷ RBAbsurd 1 ∷ []) motive))
  escaped = tt
