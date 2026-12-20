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
  (substType-weaken-lift; substTerm-weaken-lift; substTerm-weaken-drop; substType-weaken-drop; substSort-piSort)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id; substType-id)
open import Agda.Core.Metatheory.IntroductionCoverage using (Checkable)

module Agda.Core.Metatheory.PolyApply
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name

@0 arrow : (@0 x : Name) → Type α → Type α → Type α
arrow x a b = pi {x = x} QOmega a (weakenType (subBindDrop subRefl) b)

@0 after-types : Type α → Type α → Type α
after-types a b = arrow "f" (arrow "y" a b) (arrow "x" a b)

private
  @0 bound : (@0 x : Name) → Term α → Type (α ▸ x)
  bound x l = El (STyp (weakenTerm (subBindDrop subRefl) l)) (TVar (⟨ x ⟩ inHere))

@0 after-first : Term α → Type α → Type α
after-first l a = pi {x = "B"} QOmega (sortType (STyp l))
  (after-types (weakenType (subBindDrop subRefl) a) (bound "B" l))

@0 after-level : Term α → Type α
after-level l = pi {x = "A"} QOmega (sortType (STyp l))
  (after-first (weakenTerm (subBindDrop subRefl) l) (bound "A" l))

private
  @0 sub-pi : ∀ {x} (σ : α ⇒ β) (a : Type α) (b : Type (α ▸ x)) →
    substType σ (pi QOmega a b) ≡ pi {x = x} QOmega (substType σ a) (substType (liftBindSubst σ) b)
  sub-pi {x = x} σ (El s u) (El k v) rewrite substSort-piSort {x = x} σ s k = refl

  @0 sub-arrow : (σ : α ⇒ β) (@0 x : Name) (a b : Type α) →
    substType σ (arrow x a b) ≡ arrow x (substType σ a) (substType σ b)
  sub-arrow σ x a b = trans (sub-pi {x = x} σ a (weakenType (subBindDrop subRefl) b))
    (cong (pi {x = x} QOmega (substType σ a)) (substType-weaken-lift {x = x} σ b))

  @0 sub-types : (σ : α ⇒ β) (a b : Type α) →
    substType σ (after-types a b) ≡ after-types (substType σ a) (substType σ b)
  sub-types σ a b = trans (sub-arrow σ "f" (arrow "y" a b) (arrow "x" a b))
    (cong₂ (arrow "f") (sub-arrow σ "y" a b) (sub-arrow σ "x" a b))

opaque
  unfolding ScopeThings
  private
    @0 sub-first : (σ : α ⇒ β) (l : Term α) (a : Type α) →
      substType σ (after-first l a) ≡ after-first (substTerm σ l) (substType σ a)
    sub-first σ l a =
      let τ = liftBindSubst {x = "B"} {y = "B"} σ
          w = weakenType (subBindDrop {y = "B"} subRefl) a
      in trans (sub-pi {x = "B"} σ (sortType (STyp l)) (after-types w (bound "B" l)))
        (cong (pi {x = "B"} QOmega (sortType (STyp (substTerm σ l))))
          (trans (sub-types τ w (bound "B" l))
            (cong₂ after-types (substType-weaken-lift {x = "B"} σ a)
              (cong (λ k → El (STyp k) (TVar (⟨ "B" ⟩ inHere))) (substTerm-weaken-lift {x = "B"} σ l)))))

    @0 sub-level : (σ : α ⇒ β) (l : Term α) →
      substType σ (after-level l) ≡ after-level (substTerm σ l)
    sub-level σ l =
      let τ = liftBindSubst {x = "A"} {y = "A"} σ
          k = weakenTerm (subBindDrop {y = "A"} subRefl) l
      in trans (sub-pi {x = "A"} σ (sortType (STyp l)) (after-first k (bound "A" l)))
        (cong (pi {x = "A"} QOmega (sortType (STyp (substTerm σ l))))
          (trans (sub-first τ k (bound "A" l))
            (cong (λ j → after-first j (El (STyp j) (TVar (⟨ "A" ⟩ inHere))))
              (substTerm-weaken-lift {x = "A"} σ l))))

  @0 apply-type : Type α
  apply-type = pi {x = "l"} QOmega levelType (after-level (TVar (⟨ "l" ⟩ inHere)))

  @0 poly-apply : Term α
  poly-apply = TAnn (TLam "l" (TLam "A" (TLam "B" (TLam "f" (TLam "x"
    (TApp (TVar (⟨ "f" ⟩ inThere inHere)) (TVar (⟨ "x" ⟩ inHere)))))))) apply-type

  @0 declaration : ∀ {Γ : Context α} → Chain Γ poly-apply apply-type 5
  declaration = start (lam lev (lam (set-at (var top)) (lam (set-at (var (skip top)))
    (lam (arr (ref (var (skip (skip top))) refl) (ref (var (skip (skip (skip top)))) refl))
    (lam (ref (var (skip (skip (skip top)))) refl)
      (apply-body {x = "y"} (use (arr (ref (var (skip (skip (skip (skip top))))) refl)
                     (ref (var (skip (skip (skip (skip (skip top)))))) refl)))
           (use (ref (var (skip (skip (skip (skip top))))) refl))
           (ref (var (skip (skip (skip (skip top))))) refl)))))))

  @0 specialize : ∀ {Γ : Context α} {l} → Argument Γ l levelType →
    Chain Γ (TApp poly-apply l) (after-level l) 4
  specialize {Γ = Γ} {l} h = transport (λ a → Chain Γ (TApp poly-apply l) a 4)
    (sub-level (idSubst (singScope Γ) ▹ "l" ↦ l) (TVar (⟨ "l" ⟩ inHere))) (next declaration h)

  @0 first-type : ∀ {Γ : Context α} {l a} →
    Argument Γ l levelType → Argument Γ a (sortType (STyp l)) →
    Chain Γ (TApp (TApp poly-apply l) a) (after-first l (El (STyp l) a)) 3
  first-type {Γ = Γ} {l} {a} h p =
    let r = singScope Γ
        σ = idSubst r ▹ "A" ↦ a
        k = weakenTerm (subBindDrop {y = "A"} subRefl) l
        e = trans (sub-first σ k (bound "A" l))
              (cong (λ j → after-first j (El (STyp j) a))
                (trans (substTerm-weaken-drop {x = "A"} (idSubst r) a l) (substTerm-id r l)))
    in transport (λ t → Chain Γ (TApp (TApp poly-apply l) a) t 3) e (next (specialize h) p)

  @0 types : ∀ {Γ : Context α} {l a b} →
    Argument Γ l levelType → Argument Γ a (sortType (STyp l)) → Argument Γ b (sortType (STyp l)) →
    Chain Γ (TApp (TApp (TApp poly-apply l) a) b)
      (after-types (El (STyp l) a) (El (STyp l) b)) 2
  types {Γ = Γ} {l} {a} {b} h p q =
    let r = singScope Γ
        σ = idSubst r ▹ "B" ↦ b
        d = El (STyp l) a
        e = trans (sub-types σ (weakenType (subBindDrop subRefl) d) (bound "B" l))
          (cong₂ after-types
            (trans (substType-weaken-drop {x = "B"} (idSubst r) b d) (substType-id r d))
            (cong (λ j → El (STyp j) b)
              (trans (substTerm-weaken-drop {x = "B"} (idSubst r) b l) (substTerm-id r l))))
    in transport (λ t → Chain Γ (TApp (TApp (TApp poly-apply l) a) b) t 2) e (next (first-type h p) q)

@0 pass : ∀ {Γ : Context α} {u a b f} →
  Chain Γ u (after-types a b) 2 → Checkable Γ f (arrow "y" a b) →
  Chain Γ (TApp u f) (arrow "x" a b) 1
pass {Γ = Γ} {u} {a} {b} {f} h p =
  let t = arrow "x" a b
      r = singScope Γ
      e = trans (substType-weaken-drop {x = "f"} (idSubst r) f t) (substType-id r t)
  in transport (λ c → Chain Γ (TApp u f) c 1) e (pass-function h p)

@0 run : Term α → Term α → Term α → Term α → Term α → Term α
run l a b f v = TApp (TApp (TApp (TApp (TApp poly-apply l) a) b) f) v

@0 call : ∀ {Γ : Context α} {l a b f v} →
  Argument Γ l levelType → Argument Γ a (sortType (STyp l)) → Argument Γ b (sortType (STyp l)) →
  Checkable Γ f (arrow "y" (El (STyp l) a) (El (STyp l) b)) → Argument Γ v (El (STyp l) a) →
  Chain Γ (run l a b f v) (El (STyp l) b) 0
call {Γ = Γ} {l} {a} {b} {f} {v} h p q g t =
  let r = singScope Γ
      c = El (STyp l) b
      e = trans (substType-weaken-drop {x = "x"} (idSubst r) v c) (substType-id r c)
  in transport (λ d → Chain Γ (run l a b f v) d 0) e (next (pass (types h p q) g) t)
