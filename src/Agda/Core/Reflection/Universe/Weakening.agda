{-# OPTIONS --erasure #-}

-- Weakening algebra for universe levels, sorts, and types, and mechanized
-- proofs that translation into intrinsically scoped Core commutes with weakening.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Reflection.Universe.Syntax
open import Agda.Core.Reflection.Universe.Translation

module Agda.Core.Reflection.Universe.Weakening where

------------------------------------------------------------------------
-- 1. Syntax-level renaming, weakening, and strengthening laws

renLevel-id : ∀ {n} (l : ULevel n) → renLevel idRen l ≡ l
renLevel-id (uVar _)   = refl
renLevel-id uZero      = refl
renLevel-id (uSuc l)   = cong uSuc (renLevel-id l)
renLevel-id (uMax a b) = cong₂ uMax (renLevel-id a) (renLevel-id b)

renSort-id : ∀ {n} (s : USort n) → renSort idRen s ≡ s
renSort-id (uSet l)     = cong uSet (renLevel-id l)
renSort-id (uProp l)    = cong uProp (renLevel-id l)
renSort-id (uInf _)     = refl
renSort-id (uPropInf _) = refl

renLevel-comp : ∀ {k m n} (ρ : URen m n) (σ : URen k m) (l : ULevel k)
              → renLevel ρ (renLevel σ l) ≡ renLevel (λ i → ρ (σ i)) l
renLevel-comp _ _ (uVar _)   = refl
renLevel-comp _ _ uZero      = refl
renLevel-comp ρ σ (uSuc l)   = cong uSuc (renLevel-comp ρ σ l)
renLevel-comp ρ σ (uMax a b) = cong₂ uMax (renLevel-comp ρ σ a) (renLevel-comp ρ σ b)

renSort-comp : ∀ {k m n} (ρ : URen m n) (σ : URen k m) (s : USort k)
             → renSort ρ (renSort σ s) ≡ renSort (λ i → ρ (σ i)) s
renSort-comp ρ σ (uSet l)     = cong uSet (renLevel-comp ρ σ l)
renSort-comp ρ σ (uProp l)    = cong uProp (renLevel-comp ρ σ l)
renSort-comp _ _ (uInf _)     = refl
renSort-comp _ _ (uPropInf _) = refl

uStrengthenLevel-wkLevel : ∀ {n} (l : ULevel n) → uStrengthenLevel (wkLevel l) ≡ Just l
uStrengthenLevel-wkLevel (uVar _)   = refl
uStrengthenLevel-wkLevel uZero      = refl
uStrengthenLevel-wkLevel (uSuc l)   rewrite uStrengthenLevel-wkLevel l = refl
uStrengthenLevel-wkLevel (uMax a b)
  rewrite uStrengthenLevel-wkLevel a | uStrengthenLevel-wkLevel b = refl

uStrengthenSort-wkSort : ∀ {n} (s : USort n) → uStrengthenSort (wkSort s) ≡ Just s
uStrengthenSort-wkSort (uSet l)     rewrite uStrengthenLevel-wkLevel l = refl
uStrengthenSort-wkSort (uProp l)    rewrite uStrengthenLevel-wkLevel l = refl
uStrengthenSort-wkSort (uInf _)     = refl
uStrengthenSort-wkSort (uPropInf _) = refl

uSucSort-ren : ∀ {m n} (ρ : URen m n) (s : USort m)
             → renSort ρ (uSucSort s) ≡ uSucSort (renSort ρ s)
uSucSort-ren _ (uSet _)     = refl
uSucSort-ren _ (uProp _)    = refl
uSucSort-ren _ (uInf _)     = refl
uSucSort-ren _ (uPropInf _) = refl

uFunSort-ren : ∀ {m n} (ρ : URen m n) (k l : USort m)
             → renSort ρ (uFunSort k l) ≡ uFunSort (renSort ρ k) (renSort ρ l)
uFunSort-ren _ (uSet _)     (uSet _)     = refl
uFunSort-ren _ (uProp _)    (uSet _)     = refl
uFunSort-ren _ (uSet _)     (uProp _)    = refl
uFunSort-ren _ (uProp _)    (uProp _)    = refl
uFunSort-ren _ (uInf _)     (uInf _)     = refl
uFunSort-ren _ (uPropInf _) (uInf _)     = refl
uFunSort-ren _ (uInf _)     (uPropInf _) = refl
uFunSort-ren _ (uPropInf _) (uPropInf _) = refl
uFunSort-ren _ (uInf _)     (uSet _)     = refl
uFunSort-ren _ (uInf _)     (uProp _)    = refl
uFunSort-ren _ (uPropInf _) (uSet _)     = refl
uFunSort-ren _ (uPropInf _) (uProp _)    = refl
uFunSort-ren _ (uSet _)     (uInf _)     = refl
uFunSort-ren _ (uProp _)    (uInf _)     = refl
uFunSort-ren _ (uSet _)     (uPropInf _) = refl
uFunSort-ren _ (uProp _)    (uPropInf _) = refl

-- A non-dependent codomain sort simplifies `uPiSort` to `uFunSort`.
uPiSort-wk-cod : ∀ {n} (k l : USort n) → uPiSort k (wkSort l) ≡ uFunSort k l
uPiSort-wk-cod k l rewrite uStrengthenSort-wkSort l = refl

------------------------------------------------------------------------
-- 2. Commutation of intrinsically scoped Core translation with weakening

module ScopedWeakening {{@0 globals : Globals}} where
  open import Agda.Core.Syntax.Term
  open import Agda.Core.Syntax.Weakening
  open Scoped

  private variable
    @0 α β : Scope Name
    @0 x   : Name

  -- Pointwise congruence on `ScopeEnv` (avoids function extensionality).
  levelToCore-ext : ∀ {n} {ρ₁ ρ₂ : ScopeEnv n α}
                  → (∀ i → ρ₁ i ≡ ρ₂ i)
                  → (l : ULevel n)
                  → levelToCore ρ₁ l ≡ levelToCore ρ₂ l
  levelToCore-ext eq (uVar i)   = cong TVar (eq i)
  levelToCore-ext _  uZero      = refl
  levelToCore-ext eq (uSuc l)   = cong TLSuc (levelToCore-ext eq l)
  levelToCore-ext eq (uMax a b) = cong₂ TLMax (levelToCore-ext eq a) (levelToCore-ext eq b)

  sortToCore-ext : ∀ {n} {ρ₁ ρ₂ : ScopeEnv n α}
                 → (∀ i → ρ₁ i ≡ ρ₂ i)
                 → (s : USort n)
                 → sortToCore ρ₁ s ≡ sortToCore ρ₂ s
  sortToCore-ext eq (uSet l)     = cong STyp (levelToCore-ext eq l)
  sortToCore-ext eq (uProp l)    = cong SProp (levelToCore-ext eq l)
  sortToCore-ext _  (uInf _)     = refl
  sortToCore-ext _  (uPropInf _) = refl

  extScopeEnv-ext : ∀ {n} {ρ₁ ρ₂ : ScopeEnv n α}
                  → (∀ i → ρ₁ i ≡ ρ₂ i)
                  → ∀ i → extScopeEnv x ρ₁ i ≡ extScopeEnv x ρ₂ i
  extScopeEnv-ext _  iz     = refl
  extScopeEnv-ext eq (is i) = cong (weakenNameIn (subBindDrop subRefl)) (eq i)

  typeToCore-ext : ∀ {n} {Γ : UCtx n} {A : UType n} {s : USort n}
                   {ρ₁ ρ₂ : ScopeEnv n α}
                 → (∀ i → ρ₁ i ≡ ρ₂ i)
                 → (d : TypeOk Γ A s)
                 → typeToCore ρ₁ d ≡ typeToCore ρ₂ d
  typeToCore-ext _  tokLevel        = refl
  typeToCore-ext eq (tokSort {s} _) = cong TSort (sortToCore-ext eq s)
  typeToCore-ext eq (tokTVar {i} _) = cong TVar (eq i)
  typeToCore-ext eq (tokPi {q = q} {k = k} {l = l} sk sl pA pB) =
    cong₂ (TPi q defaultBinderName)
      (cong₂ El (sortToCore-ext eq k) (typeToCore-ext eq pA))
      (cong₂ El (sortToCore-ext (extScopeEnv-ext eq) l) (typeToCore-ext (extScopeEnv-ext eq) pB))

  -- Commutation with Core `weakenTerm` / `weakenSort` / `weakenType`.
  levelToCore-weaken : ∀ {n} (p : α ⊆ β) (ρ : ScopeEnv n α) (l : ULevel n)
                     → levelToCore (weakenScopeEnv p ρ) l ≡ weakenTerm p (levelToCore ρ l)
  levelToCore-weaken _ _ (uVar _)   = refl
  levelToCore-weaken _ _ uZero      = refl
  levelToCore-weaken p ρ (uSuc l)   = cong TLSuc (levelToCore-weaken p ρ l)
  levelToCore-weaken p ρ (uMax a b) = cong₂ TLMax (levelToCore-weaken p ρ a) (levelToCore-weaken p ρ b)

  sortToCore-weaken : ∀ {n} (p : α ⊆ β) (ρ : ScopeEnv n α) (s : USort n)
                    → sortToCore (weakenScopeEnv p ρ) s ≡ weakenSort p (sortToCore ρ s)
  sortToCore-weaken p ρ (uSet l)     = cong STyp (levelToCore-weaken p ρ l)
  sortToCore-weaken p ρ (uProp l)    = cong SProp (levelToCore-weaken p ρ l)
  sortToCore-weaken _ _ (uInf _)     = refl
  sortToCore-weaken _ _ (uPropInf _) = refl

  opaque
    unfolding ScopeThings
    weakenScopeEnv-ext : ∀ {n} (p : α ⊆ β) (ρ : ScopeEnv n α) (i : Ix (suc n))
                       → extScopeEnv x (weakenScopeEnv p ρ) i
                       ≡ weakenScopeEnv (subBindKeep p) (extScopeEnv x ρ) i
    weakenScopeEnv-ext {x = x} p ρ iz = refl
    weakenScopeEnv-ext {x = x} p ρ (is i) with ρ i
    ... | ⟨ y ⟩ (n ⟨ k ⟩) = refl

  typeToCore-weaken : ∀ {n} {Γ : UCtx n} {A : UType n} {s : USort n}
                      (p : α ⊆ β) (ρ : ScopeEnv n α) (d : TypeOk Γ A s)
                    → typeToCore (weakenScopeEnv p ρ) d ≡ weakenTerm p (typeToCore ρ d)
  typeToCore-weaken _ _ tokLevel        = refl
  typeToCore-weaken p ρ (tokSort {s} _) = cong TSort (sortToCore-weaken p ρ s)
  typeToCore-weaken _ _ (tokTVar _)     = refl
  typeToCore-weaken p ρ (tokPi {q = q} {k = k} {l = l} sk sl pA pB) =
    cong₂ (TPi q defaultBinderName)
      (cong₂ El (sortToCore-weaken p ρ k) (typeToCore-weaken p ρ pA))
      (cong₂ El
        (trans (sortToCore-ext (weakenScopeEnv-ext p ρ) l)
               (sortToCore-weaken (subBindKeep p) (extScopeEnv defaultBinderName ρ) l))
        (trans (typeToCore-ext (weakenScopeEnv-ext p ρ) pB)
               (typeToCore-weaken (subBindKeep p) (extScopeEnv defaultBinderName ρ) pB)))

  typeElToCore-weaken : ∀ {n} {Γ : UCtx n} {A : UType n} {s : USort n}
                        (p : α ⊆ β) (ρ : ScopeEnv n α) (d : TypeOk Γ A s)
                      → typeElToCore (weakenScopeEnv p ρ) d ≡ weakenType p (typeElToCore ρ d)
  typeElToCore-weaken {s = s} p ρ d =
    cong₂ El (sortToCore-weaken p ρ s) (typeToCore-weaken p ρ d)

  -- Commutation with single-binder `wkLevel` / `wkSort`.
  levelToCore-wkLevel : ∀ {n} (ρ : ScopeEnv n α) (l : ULevel n)
                      → levelToCore (extScopeEnv x ρ) (wkLevel l)
                      ≡ weakenTerm (subBindDrop subRefl) (levelToCore ρ l)
  levelToCore-wkLevel {x = x} ρ (uVar i)   = refl
  levelToCore-wkLevel         _ uZero      = refl
  levelToCore-wkLevel {x = x} ρ (uSuc l)   = cong TLSuc (levelToCore-wkLevel {x = x} ρ l)
  levelToCore-wkLevel {x = x} ρ (uMax a b) =
    cong₂ TLMax (levelToCore-wkLevel {x = x} ρ a) (levelToCore-wkLevel {x = x} ρ b)

  sortToCore-wkSort : ∀ {n} (ρ : ScopeEnv n α) (s : USort n)
                    → sortToCore (extScopeEnv x ρ) (wkSort s)
                    ≡ weakenSort (subBindDrop subRefl) (sortToCore ρ s)
  sortToCore-wkSort {x = x} ρ (uSet l)     = cong STyp (levelToCore-wkLevel {x = x} ρ l)
  sortToCore-wkSort {x = x} ρ (uProp l)    = cong SProp (levelToCore-wkLevel {x = x} ρ l)
  sortToCore-wkSort         _ (uInf _)     = refl
  sortToCore-wkSort         _ (uPropInf _) = refl
