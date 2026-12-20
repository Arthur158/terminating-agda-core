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
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (substType-weaken-lift; substTerm-weaken-drop; substSort-piSort)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.IntroductionCoverage using (Checkable)

module Agda.Core.Metatheory.PolyIdentity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

@0 endo : Type α → Type α
endo a = pi {x = "x"} QOmega a (weakenType (subBindDrop subRefl) a)

@0 after-level : Term α → Type α
after-level l = pi {x = "A"} QOmega (sortType (STyp l))
  (endo (El (STyp (weakenTerm (subBindDrop subRefl) l)) (TVar (⟨ "A" ⟩ inHere))))

private
  @0 sub-pi : ∀ {x} (σ : α ⇒ β) (a : Type α) (b : Type (α ▸ x)) →
    substType σ (pi QOmega a b) ≡ pi {x = x} QOmega (substType σ a) (substType (liftBindSubst σ) b)
  sub-pi {x = x} σ (El s u) (El k v) rewrite substSort-piSort {x = x} σ s k = refl

  @0 sub-endo : (σ : α ⇒ β) (a : Type α) → substType σ (endo a) ≡ endo (substType σ a)
  sub-endo σ a = trans (sub-pi {x = "x"} σ a (weakenType (subBindDrop subRefl) a))
    (cong (pi {x = "x"} QOmega (substType σ a)) (substType-weaken-lift {x = "x"} σ a))

opaque
  unfolding ScopeThings
  private
    @0 sub-level : (r : Singleton α) (l a : Term α) →
      substTop {x = "A"} r a
        (endo (El (STyp (weakenTerm (subBindDrop subRefl) l)) (TVar (⟨ "A" ⟩ inHere)))) ≡
      endo (El (STyp l) a)
    sub-level r l a = trans (sub-endo (idSubst r ▹ "A" ↦ a)
      (El (STyp (weakenTerm (subBindDrop subRefl) l)) (TVar (⟨ "A" ⟩ inHere))))
      (cong (λ k → endo (El (STyp k) a))
        (trans (substTerm-weaken-drop {x = "A"} (idSubst r) a l) (substTerm-id r l)))

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst

  @0 id-type : ∀ {@0 α} → Type α
  id-type = pi {x = "l"} QOmega levelType
    (pi {x = "A"} QOmega (sortType (STyp (TVar (⟨ "l" ⟩ inHere))))
      (pi {x = "x"} QOmega
        (El (STyp (TVar (⟨ "l" ⟩ inThere inHere))) (TVar (⟨ "A" ⟩ inHere)))
        (El (STyp (TVar (⟨ "l" ⟩ inThere (inThere inHere)))) (TVar (⟨ "A" ⟩ inThere inHere)))))

  @0 poly-id : ∀ {@0 α} → Term α
  poly-id = TAnn (TLam "l" (TLam "A" (TLam "x" (TVar (⟨ "x" ⟩ inHere))))) id-type

  @0 identity : ∀ {@0 α} {Γ : Context α} → Chain Γ poly-id id-type 3
  identity = start (lam lev (lam (set-at (var top)) (lam (ref (var (skip top)) refl)
    (use (ref (var (skip (skip top))) refl)))))

  @0 specialize : ∀ {Γ : Context α} {l} → Argument Γ l levelType →
    Chain Γ (TApp poly-id l) (after-level l) 2
  specialize {Γ = Γ} {l} h =
    let σ = idSubst (singScope Γ) ▹ "l" ↦ l
        a = sortType (STyp (TVar (⟨ "l" ⟩ inHere)))
        b = El (STyp (TVar (⟨ "l" ⟩ inThere inHere))) (TVar (⟨ "A" ⟩ inHere))
        e = trans (sub-pi {x = "A"} σ a (endo b))
          (cong (pi {x = "A"} QOmega (sortType (STyp l))) (sub-endo (liftBindSubst σ) b))
    in transport (λ t → Chain Γ (TApp poly-id l) t 2) e (next identity h)

@0 specialize-type : ∀ {Γ : Context α} {l a} →
  Argument Γ l levelType → Argument Γ a (sortType (STyp l)) →
  Chain Γ (TApp (TApp poly-id l) a) (endo (El (STyp l) a)) 1
specialize-type {Γ = Γ} {l} {a} h p =
  transport (λ t → Chain Γ (TApp (TApp poly-id l) a) t 1)
    (sub-level (singScope Γ) l a) (next (specialize h) p)

@0 run : Term α → Term α → Term α → Term α
run l a v = TApp (TApp (TApp poly-id l) a) v

@0 call : ∀ {Γ : Context α} {l a v} →
  Argument Γ l levelType → Argument Γ a (sortType (STyp l)) → Checkable Γ v (El (STyp l) a) →
  Chain Γ (run l a v) (El (STyp l) a) 0
call h p = finish-id (specialize-type h p)

-- Specialize an arbitrary polymorphic function inside a body. The
-- equality is the same one used when specializing identity itself.
@0 specialize-variable : ∀ {Γ : Context α} {l f i} →
  Body Γ f (after-level l) 2 → Body Γ (TVar i) (sortType (STyp l)) 0 →
  Body Γ (TApp f (TVar i)) (endo (El (STyp l) (TVar i))) 1
specialize-variable {Γ = Γ} {l} {i = i} h t =
  apply-as h t (variable-image t) (sub-level (singScope Γ) l (TVar i))

-- Explicit evidence remains available for more general bodies.
@0 specialize-body : ∀ {Γ : Context α} {l f a} →
  Body Γ f (after-level l) 2 → Body Γ a (sortType (STyp l)) 0 →
  Poly Γ (endo (El (STyp l) a)) 1 →
  Body Γ (TApp f a) (endo (El (STyp l) a)) 1
specialize-body {Γ = Γ} {l} {f} {a} h t p =
  let e = sub-level (singScope Γ) l a
  in transport (λ b → Body Γ (TApp f a) b 1) e
    (app h t (transport (λ b → Poly Γ b 1) (sym e) p))
