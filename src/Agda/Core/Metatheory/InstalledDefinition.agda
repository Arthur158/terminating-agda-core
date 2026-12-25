{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.FreshDefinition
open import Agda.Core.Metatheory.RawSignatureExtension using (Slot)
open import Agda.Core.Metatheory.RawScopeCompleteness using (AllL; RawSignatureScoped)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf; scopedEqOf)
import Agda.Core.Checkers.ScopeCheck as SC
import Agda.Core.Metatheory.GlobalBodies as Bodies
import Agda.Core.Metatheory.GlobalScopeTransport as Simple
import Agda.Core.Metatheory.ScopedSignatureExtension as Map
import Agda.Core.Metatheory.GlobalTyping as Typing
import Agda.Core.Metatheory.RawScopedDependencyBridge as Bridge
import Agda.Core.Metatheory.CoreSyntaxAlgebra as Algebra
import Agda.Core.Rules.WellFormed as WF

module Agda.Core.Metatheory.InstalledDefinition where

opaque
  unfolding ScopeThings SC.listToScope SC.lookupList
  @0 last-slot : ∀ xs e → Slot (xs ++ (e ∷ []))
  last-slot [] e = ⟨ rawDefName e ⟩ (Zero ⟨ IsZero refl ⟩)
  last-slot (_ ∷ xs) e with last-slot xs e
  ... | ⟨ x ⟩ (n ⟨ h ⟩) = ⟨ x ⟩ (Suc n ⟨ IsSuc h ⟩)

  @0 lookup-last : ∀ xs e → SC.lookupList {f = rawDefName} (xs ++ (e ∷ [])) (last-slot xs e) ≡ e
  lookup-last [] e = refl
  lookup-last (_ ∷ xs) e with last-slot xs e | lookup-last xs e
  ... | ⟨ x ⟩ (n ⟨ h ⟩) | eq = eq

module @0 Function (xs : List RawDefEntry) (ds : List RawDataEntry) (rs : List RawRecEntry)
  (nm : String) (q : Qty) (a : RawType) (u : RawTerm)
  (let src = MkRawSignature xs ds rs
       e = MkRawDefEntry nm q a (RFunctionDef u))
  (sc : RawSignatureScoped src) (out : Installation src e) where
  private
    dst = install src e
    g = SC.buildGlobals src
    g′ = SC.buildGlobals dst
    p = prefix xs e
    module S = Success xs ds rs e sc out
    module D = Bodies.Grow p ds rs sc (Insert.addition xs ds rs e (accepted out))
    module E = Map p ds rs
    module L = Typing.Lift p ds rs (scopedSigOf sc) (scopedSigOf S.scoped)
    module O = SC.Scoped src
    module N = SC.Scoped dst
    module W = WF {{g′}} {{scopedSigOf S.scoped}}
    module J = Bridge.ScopedBridge dst (scopedSigOf S.scoped)
    module Alg = Algebra {{g′}}
    emptyScope : Scope Name
    emptyScope = Monoid.mempty iMonoidScope
    r : Singleton emptyScope
    r = sing emptyScope
    f = last-slot xs e

  opaque
    unfolding SC.Scoped.ScopeCheckThings
    @0 entry : {t : Type {{g}} emptyScope} {v : Term {{g}} emptyScope} →
      Simple.SimpleType a → Simple.Simple u →
      O.scopeCheckType r a ≡ Right t → O.scopeCheckTerm r u ≡ Right v →
      sigDefs {{g′}} (scopedSigOf S.scoped) f ≡ (E.ty t , FunctionDef (E.term v))
    entry sa su ta tu with J.scopeCheckSignature-defEntry (scopedEqOf S.scoped) f
    ... | eq rewrite lookup-last xs e =
      pair (N.scopeCheckType r a) (N.scopeCheckTerm r u)
        (Simple.Grow.ty p ds rs r sa ta) (Simple.Grow.tm p ds rs r su tu) eq
      where
      pair : (x : Either String (Type {{g′}} emptyScope)) (y : Either String (Term {{g′}} emptyScope))
        {b : Type {{g′}} emptyScope} {w : Term {{g′}} emptyScope} {z : Type {{g′}} emptyScope × SigDefinition {{g′}}} →
        x ≡ Right b → y ≡ Right w →
        (x >>= λ t → (FunctionDef {{g′}} <$> y) >>= λ defn → Right (t , defn)) ≡ Right z →
        z ≡ (b , FunctionDef w)
      pair (Right b) (Right w) refl refl refl = refl

  opaque
    unfolding Map.term Map.context
    @0 certify : AllL (λ d → D.Supported (rawDefBody d)) xs →
      {s : Sort {{g}} emptyScope} {b v : Term {{g}} emptyScope} →
      Simple.SimpleType a → Simple.Simple u →
      O.scopeCheckType r a ≡ Right (El s b) → O.scopeCheckTerm r u ≡ Right v →
      (form : S.A.TyTerm CtxEmpty b (sortType {{g}} s)) → S.Supported form →
      (body : S.A.TyTerm CtxEmpty v (El s b)) → S.Supported body →
      W.WfDef f
    certify hs {s} {b} {v} sa su ta tu form i body j =
      W.wfFunDef' f (E.ty (El s b)) type-eq (E.term v) (cong snd found)
        (subst0 (S.B.TyTerm CtxEmpty (E.term b)) (L.universe s) (S.reuse hs form i))
        (S.reuse hs body j)
      where
      found : sigDefs {{g′}} (scopedSigOf S.scoped) f ≡ (E.ty (El s b) , FunctionDef (E.term v))
      found = entry sa su ta tu
      type-eq : getType {{g′}} {α = emptyScope} (scopedSigOf S.scoped) f ≡ E.ty (El s b)
      type-eq = trans (cong (substType {{g′}} SNil) (cong fst found))
        (trans (Alg.substType-subToSubst-gen {σ = SNil} {p = subRefl}
          (λ where _ (_ ⟨ () ⟩)) (E.ty (El s b))) (Alg.weakenType-id (E.ty (El s b))))
