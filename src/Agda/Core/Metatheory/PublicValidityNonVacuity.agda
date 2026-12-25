{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Reflection.Checked using (Accepted; verify)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Metatheory.DependentRecursiveAudit using (rs-PolyLength; pos57-PolyLength-verify)
open import Agda.Core.Metatheory.SignatureEventual using (fl-refl)
open import Agda.Core.Metatheory.PublicRunValidity using (module Runs)
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Valid)
open import Agda.Core.Metatheory.LookupRunValidity using (valid; empty; extend-env; define)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (variable-at)
open import Agda.Core.Metatheory.SimpleWeakening using (stable)
open import Agda.Core.Metatheory.RecursiveRunValidity using (certify; convert; set-at)
import Agda.Core.Metatheory.LevelFamilies as L

module Agda.Core.Metatheory.PublicValidityNonVacuity where

-- Reuse an eventual proof for a polymorphic recursive list program at
-- its own sufficient fuel. The open term has a separate checker budget.
opaque
  @0 accepted : Σ[ n ∈ Fuel ] Σ[ a ∈ Accepted rs-PolyLength n ] (verify rs-PolyLength n ≡ Right a)
  accepted = let n , h = pos57-PolyLength-verify in n , h n (fl-refl n)

module Open {fl : Fuel} (@0 a : Accepted rs-PolyLength fl) where
  private
    instance
      @0 ig : Globals
      ig = SC.buildGlobals rs-PolyLength
      @0 sg : Signature
      sg = Accepted.signature a

  opaque
    unfolding ScopeThings RScope extScope subExtScope subToSubst
    Γ : Context (mempty ▸ "i" ▸ "alias")
    Γ = CtxLet (CtxExtend CtxEmpty "i" levelType) "alias" (TVar (⟨ "i" ⟩ inHere)) levelType

    @0 environment : Valid Γ
    environment = valid (define (extend-env empty (stable (λ _ → level-type)))
      (stable (λ _ → level-type)) (variable-at _ level-type))

    l : Term (mempty ▸ "i" ▸ "alias")
    l = TVar (⟨ "alias" ⟩ inHere)
    @0 ρ : TCEnv
    ρ = MkTCEnv (sing sg) (fuel 24)
    @0 returned : Γ ⊢ TSort (STyp l) ∶ sortType (STyp (TLSuc l))
    returned = extract (runTCM (checkType Γ (TSort (STyp l)) (sortType (STyp (TLSuc l)))) ρ) tt

    @0 witness : Valid Γ × (Runs.Check ρ returned × Certified returned)
    witness = environment , refl , certify (L.end (L.up (L.var L.local)))
      (convert (set-at (L.var L.local))) ρ returned refl

open module @0 Example = Open (fst (snd accepted)) public
