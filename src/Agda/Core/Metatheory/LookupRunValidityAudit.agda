{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic using (Certified)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck using (inferType; checkType)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.IntrinsicSubstitution using (zero-level)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.SimpleWeakening using (stable)
open import Agda.Core.Metatheory.LookupRunValidity
open import Agda.Core.Metatheory.PublicRunValidity using (module Runs)
import Agda.Core.Metatheory.CheckerCoverage as C

module Agda.Core.Metatheory.LookupRunValidityAudit where

private
  raw = MkRawSignature (MkRawDefEntry "unknown" QOmega (REl (RSTyp RLZero) RLevel) RAxiomDef ∷ []) [] []
  instance
    @0 g : Globals
    g = SC.buildGlobals raw
  open SC.Scoped raw

opaque
  unfolding ScopeThings RScope ScopeCheckThings SC.listToScope SC.lookupList SC.singListScope
  private
    instance
      @0 sig : Signature
      sig = fst (extract (checkRawSignature (fuel 24)) tt)
    @0 ρ : TCEnv
    ρ = MkTCEnv (sing sig) (fuel 24)

    @0 globals-ok : GlobalsOK
    globals-ok (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = stable (λ _ → level-type)
    globals-ok (⟨ _ ⟩ (Suc _ ⟨ IsSuc () ⟩))

    @0 Γ : Context (mempty ▸ "i" ▸ "i")
    Γ = CtxLet (CtxExtend CtxEmpty "i" levelType) "i" TLZero levelType

    @0 env : Environment Γ
    env = define (extend-env empty (stable (λ _ → level-type))) (stable (λ _ → level-type)) zero-level

    @0 example : Term (mempty ▸ "i" ▸ "i")
    example = TLMax (TVar (⟨ "i" ⟩ inThere inHere))
      (TLMax (TLSuc (TVar (⟨ "i" ⟩ inHere))) (TDef (⟨ "unknown" ⟩ inHere)))

    @0 syntax-ok : LookupTerm example
    syntax-ok = join local (join (rise local) reference)

  @0 synthesis : Γ ⊢ example ∶ levelType
  synthesis = snd (extract (runTCM (inferType Γ example) ρ) tt)

  @0 checking : Γ ⊢ example ∶ levelType
  checking = extract (runTCM (checkType Γ example levelType) ρ) tt

  @0 exact-inference : Runs.Infer ρ synthesis × Certified synthesis
  exact-inference = refl , With.inferred globals-ok env syntax-ok ρ synthesis refl

  @0 exact-checking : Runs.Check ρ checking × Certified checking
  exact-checking = refl , With.checked globals-ok env syntax-ok C.level-domain ρ checking refl
