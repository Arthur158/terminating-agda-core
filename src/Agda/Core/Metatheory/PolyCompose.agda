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
open import Agda.Core.Metatheory.PolyApply using (arrow)

module Agda.Core.Metatheory.PolyCompose
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name

-- All three type parameters are independent. The inner application
-- returns B and is itself checked as the argument of g.
opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  @0 compose-type : Type α
  compose-type = pi {x = "l"} QOmega levelType
    (pi {x = "A"} QOmega (sortType (STyp (TVar (⟨ "l" ⟩ inHere))))
    (pi {x = "B"} QOmega (sortType (STyp (TVar (⟨ "l" ⟩ inThere inHere))))
    (pi {x = "C"} QOmega (sortType (STyp (TVar (⟨ "l" ⟩ inThere (inThere inHere)))))
      (let s = STyp (TVar (⟨ "l" ⟩ inThere (inThere (inThere inHere))))
           a = El s (TVar (⟨ "A" ⟩ inThere (inThere inHere)))
           b = El s (TVar (⟨ "B" ⟩ inThere inHere))
           c = El s (TVar (⟨ "C" ⟩ inHere))
       in arrow "g" (arrow "z" b c) (arrow "f" (arrow "y" a b) (arrow "x" a c))))))

  @0 compose-term : Term α
  compose-term = TAnn
    (TLam "l" (TLam "A" (TLam "B" (TLam "C" (TLam "g" (TLam "f" (TLam "x"
      (TApp (TVar (⟨ "g" ⟩ inThere (inThere inHere)))
        (TApp (TVar (⟨ "f" ⟩ inThere inHere)) (TVar (⟨ "x" ⟩ inHere)))))))))))
    compose-type

  @0 composition : ∀ {Γ : Context α} → Chain Γ compose-term compose-type 7
  composition = start
    (lam lev (lam (set-at (var top)) (lam (set-at (var (skip top)))
    (lam (set-at (var (skip (skip top))))
    (lam (arr (ref (var (skip (skip (skip top)))) refl)
              (ref (var (skip (skip (skip (skip top))))) refl))
    (lam (arr (ref (var (skip (skip (skip (skip top))))) refl)
              (ref (var (skip (skip (skip (skip (skip top)))))) refl))
    (lam (ref (var (skip (skip (skip (skip (skip top)))))) refl)
      (apply-body {x = "z"}
        (use (arr (ref (var (skip (skip (skip (skip (skip (skip top))))))) refl)
                  (ref (var (skip (skip (skip (skip (skip (skip (skip top)))))))) refl)))
        (apply-body {x = "y"}
          (use (arr (ref (var (skip (skip (skip (skip (skip (skip top))))))) refl)
                    (ref (var (skip (skip (skip (skip (skip (skip (skip top)))))))) refl)))
          (use (ref (var (skip (skip (skip (skip (skip (skip top))))))) refl))
          (ref (var (skip (skip (skip (skip (skip (skip top))))))) refl))
        (ref (var (skip (skip (skip (skip (skip (skip top))))))) refl)))))))))
