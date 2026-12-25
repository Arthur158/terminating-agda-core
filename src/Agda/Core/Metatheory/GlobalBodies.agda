{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawSignatureScoped)
open import Agda.Core.Metatheory.StructuralSignature using (scopedSigOf; scopedEqOf)
open import Agda.Core.Metatheory.RawSignatureExtension using (Prefix; Slot; New; embed; embed-lookup; module Extend)
import Agda.Core.Metatheory.RawScopedDependencyBridge as RSDB

module Agda.Core.Metatheory.GlobalBodies where

private
  @0 bind-right-inv : ∀ {A B C : Set} (m : Either A B) {f : B → Either A C} {c : C} →
    (m >>= f) ≡ Right c → Σ[ b ∈ B ] ((m ≡ Right b) × (f b ≡ Right c))
  bind-right-inv (Left _)  ()
  bind-right-inv (Right b) eq = b , (refl , eq)

  @0 right-inj : ∀ {A B : Set} {x y : B} → Right {a = A} x ≡ Right y → x ≡ y
  right-inj refl = refl

  opaque
    unfolding SC.Scoped.ScopeCheckThings
    @0 entry : ∀ (rs : RawSignature) (sc : RawSignatureScoped rs) (f : Slot (rawDefs rs)) →
      SC.Scoped.scopeCheckDefBody rs (rawDefBody (SC.lookupList (rawDefs rs) f)) ≡
      Right (getDefinition {{SC.buildGlobals rs}} (scopedSigOf sc) f)
    entry rs sc f =
      let eq = RSDB.ScopedBridge.scopeCheckSignature-defEntry rs (scopedSigOf sc) (scopedEqOf sc) f
          e = SC.lookupList (rawDefs rs) f
          _ , _ , rest = bind-right-inv (SC.Scoped.scopeCheckType rs (sing (Monoid.mempty iMonoidScope)) (rawDefType e)) eq
          _ , body , pair = bind-right-inv (SC.Scoped.scopeCheckDefBody rs (rawDefBody e)) rest
      in trans body (cong Right (cong snd (right-inj pair)))

import Agda.Core.Metatheory.GlobalMachine as Global
import Agda.Core.Metatheory.GlobalScopeTransport as Syntax
import Agda.Core.Metatheory.ScopedSignatureExtension as Map
open import Agda.Core.Metatheory.RawScopeCompleteness using (RawDefEntryScoped; AllL; allCons)

module Grow {xs ys} (p : Prefix xs ys) (ds : List RawDataEntry) (rs : List RawRecEntry)
  (sc : RawSignatureScoped (MkRawSignature xs ds rs))
  (fresh : New (RawDefEntryScoped (MkRawSignature ys ds rs)) p) where
  private
    src = MkRawSignature xs ds rs
    dst = MkRawSignature ys ds rs
    @0 target : RawSignatureScoped dst
    target = Extend.signature p ds rs sc fresh
  module M = Global.Machine p ds rs (scopedSigOf sc) (scopedSigOf target)

  @0 Stable : RawSigDef → Set
  Stable b = ∀ {u v} → SC.Scoped.scopeCheckDefBody src b ≡ Right u →
    SC.Scoped.scopeCheckDefBody dst b ≡ Right v →
    M.result-term (defBody {{SC.buildGlobals src}} u) ≡ defBody {{SC.buildGlobals dst}} v

  opaque
    unfolding M.Bodies
    @0 derive : ((f : Slot xs) → Stable (rawDefBody (SC.lookupList xs f))) → M.Bodies
    derive h f = h f (entry src sc f)
      (trans (cong (λ e → SC.Scoped.scopeCheckDefBody dst (rawDefBody e)) (sym (embed-lookup p f)))
             (entry dst target (embed p f)))

  opaque
    unfolding M.result-term Map.term SC.Scoped.ScopeCheckThings
    @0 axiom : Stable RAxiomDef
    axiom refl refl = refl

    @0 level-zero : Stable (RFunctionDef RLZero)
    level-zero refl refl = refl

    @0 level-code : Stable (RFunctionDef RLevel)
    level-code refl refl = refl

    @0 literal : (l : Literal) → Stable (RFunctionDef (RLit l))
    literal l refl refl = refl

    @0 primitive-type : (t : PrimType) → Stable (RFunctionDef (RPrimTy t))
    primitive-type t refl refl = refl

    @0 function : ∀ {u} → Syntax.Simple u → Stable (RFunctionDef u)
    function {u} h eq eq′ with SC.Scoped.scopeCheckTerm src (sing (Monoid.mempty iMonoidScope)) u in run
    ... | Left _ = case eq of λ ()
    ... | Right v with eq
    ...   | refl = sym (cong (defBody {{SC.buildGlobals dst}}) (right-inj (trans (sym eq′)
      (cong (Functor.fmap iFunctorEither (FunctionDef {{SC.buildGlobals dst}}))
        (Syntax.Grow.tm p ds rs (sing (Monoid.mempty iMonoidScope)) h run)))))

  @0 Supported : RawSigDef → Set
  Supported RAxiomDef = ⊤
  Supported (RFunctionDef u) = Syntax.Simple u

  opaque
    unfolding ScopeThings SC.listToScope SC.lookupList
    private
      @0 at-slot : ∀ {zs} → AllL (λ e → Supported (rawDefBody e)) zs →
        (f : Slot zs) → Supported (rawDefBody (SC.lookupList zs f))
      at-slot (allCons h _) (⟨ _ ⟩ (Zero ⟨ IsZero _ ⟩)) = h
      at-slot (allCons _ hs) (⟨ y ⟩ (Suc i ⟨ IsSuc q ⟩)) = at-slot hs (⟨ y ⟩ (i ⟨ q ⟩))

      @0 from-syntax : (b : RawSigDef) → Supported b → Stable b
      from-syntax RAxiomDef _ = axiom
      from-syntax (RFunctionDef u) h = function h

    @0 from-source : AllL (λ e → Supported (rawDefBody e)) xs → M.Bodies
    from-source hs = derive λ f → from-syntax (rawDefBody (SC.lookupList xs f)) (at-slot hs f)
