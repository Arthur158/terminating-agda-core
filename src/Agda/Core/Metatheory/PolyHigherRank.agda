{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.DependentApplication
open import Agda.Core.Metatheory.TypeSchemes using (pi)
open import Agda.Core.Metatheory.PolyChecking
open import Agda.Core.Metatheory.PolyFamilies using (Poly; lev; ref; arr; set-at)
open import Agda.Core.Metatheory.LevelFamilies using (var; skip; top; z)
open import Agda.Core.Metatheory.PolyIdentity using (after-level; endo; specialize-body)
open import Agda.Core.Metatheory.PolyApply using (arrow)

module Agda.Core.Metatheory.PolyHigherRank
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  -- (l : Level) → (A : Set l) → ((Y : Set l) → Y → Y) → A → A
  -- The inner type parameter uses the same name A as the outer one.
  @0 rank-type : Type α
  rank-type = pi {x = "l"} QOmega levelType
    (pi {x = "A"} QOmega (sortType (STyp (TVar (⟨ "l" ⟩ inHere))))
      (let l = TVar (⟨ "l" ⟩ inThere inHere)
       in arrow "f" (after-level l) (endo (El (STyp l) (TVar (⟨ "A" ⟩ inHere))))))

  @0 rank-term : Term α
  rank-term = TAnn (TLam "l" (TLam "A" (TLam "f" (TLam "x"
    (TApp (TApp (TVar (⟨ "f" ⟩ inThere inHere))
      (TVar (⟨ "A" ⟩ inThere (inThere inHere)))) (TVar (⟨ "x" ⟩ inHere))))))) rank-type

  @0 rank-chain : ∀ {Γ : Context α} → Chain Γ rank-term rank-type 4
  rank-chain = start (lam lev (lam (set-at (var top))
    (lam (arr (set-at (var (skip top)))
      (arr (ref (var (skip (skip top))) refl) (ref (var (skip (skip (skip top)))) refl)))
    (lam (ref (var (skip (skip top))) refl)
      (apply-body {x = "x"}
        (specialize-body
          (use (arr (set-at (var (skip (skip (skip top)))))
            (arr (ref (var (skip (skip (skip (skip top))))) refl)
                 (ref (var (skip (skip (skip (skip (skip top)))))) refl))))
          (use (set-at (var (skip (skip (skip top))))))
          (arr (ref (var (skip (skip (skip top)))) refl)
               (ref (var (skip (skip (skip (skip top))))) refl)))
        (use (ref (var (skip (skip (skip top)))) refl))
        (ref (var (skip (skip (skip top)))) refl))))))
