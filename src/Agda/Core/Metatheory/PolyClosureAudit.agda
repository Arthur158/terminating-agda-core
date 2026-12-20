{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.DependentApplication
open import Agda.Core.Metatheory.PolyChecking
open import Agda.Core.Metatheory.PolyFamilies using (Poly; lev; ref; arr; set-at)
open import Agda.Core.Metatheory.LevelFamilies using (var; skip; top; z; mx)
import Agda.Core.Metatheory.RecursiveValidity as R

module Agda.Core.Metatheory.PolyClosureAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open import Agda.Core.Metatheory.PolyAuditSupport

open import Agda.Core.Metatheory.PolyIdentity using (id-type; endo; after-level)

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst id-type

  @0 Γ : Context (mempty ▸ "f")
  Γ = CtxExtend CtxEmpty "f" id-type

  @0 f : Term (mempty ▸ "f")
  f = TVar (⟨ "f" ⟩ inHere)

  @0 head-body : Body Γ f id-type 3
  head-body = use (arr lev (arr (set-at (var top))
    (arr (ref (var (skip top)) refl) (ref (var (skip (skip top))) refl))))

  @0 l : Term (mempty ▸ "f")
  l = TLMax TLZero TLZero

  @0 level-step : Body Γ (TApp f l) (after-level l) 2
  level-step = call-code head-body (as-level (mx z z))

  -- One declared parameter remains, but A itself now has an arrow.
  @0 partial : Term (mempty ▸ "f")
  partial = TApp (TApp f l) (unType (endo levelType))

  @0 at-function : Body Γ partial (endo (endo levelType)) 2
  at-function = call-code level-step (as-type (arr lev lev))

  @0 returned : Term (mempty ▸ "f")
  returned = TApp partial (TLam "x" (TVar (⟨ "x" ⟩ inHere)))

  @0 at-identity : Body Γ returned (endo levelType) 1
  at-identity = apply-body {x = "x"} at-function (lam lev (use lev))

  @0 result : Body Γ (TApp returned TLZero) levelType 0
  result = call-code at-identity (as-level z)

  @0 inferred : Σ[ d ∈ Γ ⊢ TApp returned TLZero ∶ levelType ]
    (runTCM (inferType Γ (TApp returned TLZero)) ρ ≡ Right (levelType , d) × R.Every R.Local d)
  inferred = accepted (synth result) tt

  @0 wrong-input : ok (runTCM (inferType Γ (TApp returned TLevel)) ρ) → ⊥
  wrong-input ()

  -- A level variable below a let must still have a recoverable slot.
  @0 Δ : Context (((mempty ▸ "f") ▸ "i") ▸ "j")
  Δ = CtxLet (CtxExtend Γ "i" levelType) "j" TLZero levelType

  @0 i : Term (((mempty ▸ "f") ▸ "i") ▸ "j")
  i = TVar (⟨ "i" ⟩ inThere inHere)

  @0 open-call : Term (((mempty ▸ "f") ▸ "i") ▸ "j")
  open-call = TApp (TVar (⟨ "f" ⟩ inThere (inThere inHere))) i

  @0 under-let : Body Δ open-call (after-level i) 2
  under-let = apply-variable
    (use (arr lev (arr (set-at (var top))
      (arr (ref (var (skip top)) refl) (ref (var (skip (skip top))) refl)))))
    (use lev)

  @0 open-inferred : Σ[ d ∈ Δ ⊢ open-call ∶ after-level i ]
    (runTCM (inferType Δ open-call) ρ ≡ Right (after-level i , d) × R.Every R.Local d)
  open-inferred = accepted (synth under-let) tt
