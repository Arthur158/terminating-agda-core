{-# OPTIONS --erasure #-}

-- Level substitution algebra and mechanized proofs that translation into
-- intrinsically scoped Core commutes with simultaneous and top-level substitution.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Reflection.Universe.Syntax
open import Agda.Core.Reflection.Universe.Translation
open import Agda.Core.Reflection.Universe.Weakening

module Agda.Core.Reflection.Universe.Substitution where

------------------------------------------------------------------------
-- 1. Simultaneous and top-level level substitution

ULSub : Nat → Nat → Set
ULSub m n = Ix m → ULevel n

idLSub : ∀ {n} → ULSub n n
idLSub = uVar

liftLSub : ∀ {m n} → ULSub m n → ULSub (suc m) (suc n)
liftLSub _ iz     = uVar iz
liftLSub σ (is i) = wkLevel (σ i)

topLSub : ∀ {n} → ULevel n → ULSub (suc n) n
topLSub u iz     = u
topLSub _ (is i) = uVar i

substLevel : ∀ {m n} → ULSub m n → ULevel m → ULevel n
substLevel σ (uVar i)   = σ i
substLevel _ uZero      = uZero
substLevel σ (uSuc l)   = uSuc (substLevel σ l)
substLevel σ (uMax a b) = uMax (substLevel σ a) (substLevel σ b)

substSort : ∀ {m n} → ULSub m n → USort m → USort n
substSort σ (uSet l)     = uSet (substLevel σ l)
substSort σ (uProp l)    = uProp (substLevel σ l)
substSort _ (uInf k)     = uInf k
substSort _ (uPropInf k) = uPropInf k

substTopLevel : ∀ {n} → ULevel n → ULevel (suc n) → ULevel n
substTopLevel u = substLevel (topLSub u)

substTopSort : ∀ {n} → ULevel n → USort (suc n) → USort n
substTopSort u = substSort (topLSub u)

------------------------------------------------------------------------
-- 2. Substitution algebra and semantic evaluation preservation

substLevel-id : ∀ {n} (l : ULevel n) → substLevel idLSub l ≡ l
substLevel-id (uVar _)   = refl
substLevel-id uZero      = refl
substLevel-id (uSuc l)   = cong uSuc (substLevel-id l)
substLevel-id (uMax a b) = cong₂ uMax (substLevel-id a) (substLevel-id b)

substSort-id : ∀ {n} (s : USort n) → substSort idLSub s ≡ s
substSort-id (uSet l)     = cong uSet (substLevel-id l)
substSort-id (uProp l)    = cong uProp (substLevel-id l)
substSort-id (uInf _)     = refl
substSort-id (uPropInf _) = refl

substTopLevel-wkLevel : ∀ {n} (u l : ULevel n) → substTopLevel u (wkLevel l) ≡ l
substTopLevel-wkLevel _ (uVar _)   = refl
substTopLevel-wkLevel _ uZero      = refl
substTopLevel-wkLevel u (uSuc l)   = cong uSuc (substTopLevel-wkLevel u l)
substTopLevel-wkLevel u (uMax a b) =
  cong₂ uMax (substTopLevel-wkLevel u a) (substTopLevel-wkLevel u b)

substTopSort-wkSort : ∀ {n} (u : ULevel n) (s : USort n) → substTopSort u (wkSort s) ≡ s
substTopSort-wkSort u (uSet l)     = cong uSet (substTopLevel-wkLevel u l)
substTopSort-wkSort u (uProp l)    = cong uProp (substTopLevel-wkLevel u l)
substTopSort-wkSort _ (uInf _)     = refl
substTopSort-wkSort _ (uPropInf _) = refl

uSucSort-subst : ∀ {m n} (σ : ULSub m n) (s : USort m)
               → substSort σ (uSucSort s) ≡ uSucSort (substSort σ s)
uSucSort-subst _ (uSet _)     = refl
uSucSort-subst _ (uProp _)    = refl
uSucSort-subst _ (uInf _)     = refl
uSucSort-subst _ (uPropInf _) = refl

uFunSort-subst : ∀ {m n} (σ : ULSub m n) (k l : USort m)
               → substSort σ (uFunSort k l) ≡ uFunSort (substSort σ k) (substSort σ l)
uFunSort-subst _ (uSet _)     (uSet _)     = refl
uFunSort-subst _ (uProp _)    (uSet _)     = refl
uFunSort-subst _ (uSet _)     (uProp _)    = refl
uFunSort-subst _ (uProp _)    (uProp _)    = refl
uFunSort-subst _ (uInf _)     (uInf _)     = refl
uFunSort-subst _ (uPropInf _) (uInf _)     = refl
uFunSort-subst _ (uInf _)     (uPropInf _) = refl
uFunSort-subst _ (uPropInf _) (uPropInf _) = refl
uFunSort-subst _ (uInf _)     (uSet _)     = refl
uFunSort-subst _ (uInf _)     (uProp _)    = refl
uFunSort-subst _ (uPropInf _) (uSet _)     = refl
uFunSort-subst _ (uPropInf _) (uProp _)    = refl
uFunSort-subst _ (uSet _)     (uInf _)     = refl
uFunSort-subst _ (uProp _)    (uInf _)     = refl
uFunSort-subst _ (uSet _)     (uPropInf _) = refl
uFunSort-subst _ (uProp _)    (uPropInf _) = refl

-- Semantic evaluation of level expressions into natural numbers.
evalULevel : ∀ {n} → (Ix n → Nat) → ULevel n → Nat
evalULevel ρ (uVar i)   = ρ i
evalULevel _ uZero      = zero
evalULevel ρ (uSuc l)   = suc (evalULevel ρ l)
evalULevel ρ (uMax a b) = max (evalULevel ρ a) (evalULevel ρ b)

evalULevel-subst : ∀ {m n} (ρ : Ix n → Nat) (σ : ULSub m n) (l : ULevel m)
                 → evalULevel ρ (substLevel σ l) ≡ evalULevel (λ i → evalULevel ρ (σ i)) l
evalULevel-subst _ _ (uVar _)   = refl
evalULevel-subst _ _ uZero      = refl
evalULevel-subst ρ σ (uSuc l)   = cong suc (evalULevel-subst ρ σ l)
evalULevel-subst ρ σ (uMax a b) = cong₂ max (evalULevel-subst ρ σ a) (evalULevel-subst ρ σ b)

------------------------------------------------------------------------
-- 3. Commutation with intrinsically scoped Core `substTerm` / `substSort`

module ScopedSubstitution {{@0 globals : Globals}} where
  open import Agda.Core.Syntax.Term
  open import Agda.Core.Syntax.Weakening
  open import Agda.Core.Syntax.Substitute renaming (substSort to substSortCore)
  open Scoped
  open ScopedWeakening

  private variable
    @0 α β γ : Scope Name
    @0 x y   : Name

  -- A Core substitution `τ : α ⇒ β` is aligned with a level substitution `σ : ULSub m n`
  -- relative to scope environments `ρ₁`, `ρ₂` when variable lookup agrees with `levelToCore`.
  SubAligned : ∀ {m n} → ScopeEnv m α → ScopeEnv n β → ULSub m n → (α ⇒ β) → Set
  SubAligned ρ₁ ρ₂ σ τ =
    ∀ i → let (⟨ nm ⟩ k) = ρ₁ i in lookupSubst τ nm k ≡ levelToCore ρ₂ (σ i)

  levelToCore-subst : ∀ {m n} {ρ₁ : ScopeEnv m α} {ρ₂ : ScopeEnv n β}
                      {σ : ULSub m n} {τ : α ⇒ β}
                    → SubAligned ρ₁ ρ₂ σ τ
                    → (l : ULevel m)
                    → levelToCore ρ₂ (substLevel σ l) ≡ substTerm τ (levelToCore ρ₁ l)
  levelToCore-subst al (uVar i)   = sym (al i)
  levelToCore-subst _  uZero      = refl
  levelToCore-subst al (uSuc l)   = cong TLSuc (levelToCore-subst al l)
  levelToCore-subst al (uMax a b) =
    cong₂ TLMax (levelToCore-subst al a) (levelToCore-subst al b)

  sortToCore-subst : ∀ {m n} {ρ₁ : ScopeEnv m α} {ρ₂ : ScopeEnv n β}
                     {σ : ULSub m n} {τ : α ⇒ β}
                   → SubAligned ρ₁ ρ₂ σ τ
                   → (s : USort m)
                   → sortToCore ρ₂ (substSort σ s) ≡ substSortCore τ (sortToCore ρ₁ s)
  sortToCore-subst al (uSet l)     = cong STyp (levelToCore-subst al l)
  sortToCore-subst al (uProp l)    = cong SProp (levelToCore-subst al l)
  sortToCore-subst _  (uInf _)     = refl
  sortToCore-subst _  (uPropInf _) = refl

  private
    opaque
      unfolding ScopeThings subToSubst

      lookupSubst-cons-there : (τ : α ⇒ β) (u : Term β) (@0 w : Name) (k : w ∈ α)
                             → lookupSubst (τ ▹ x ↦ u) w (coerce (subBindDrop subRefl) k) ≡ lookupSubst τ w k
      lookupSubst-cons-there _ _ _ (Zero  ⟨ IsZero refl ⟩) = refl
      lookupSubst-cons-there _ _ _ (Suc _ ⟨ IsSuc _ ⟩)     = refl

      lookupSubst-weaken : (p : β ⊆ γ) (τ : α ⇒ β) (@0 nm : Name) (k : nm ∈ α)
                         → lookupSubst (weakenSubst p τ) nm k ≡ weakenTerm p (lookupSubst τ nm k)
      lookupSubst-weaken _ ⌈⌉ _ (_ ⟨ () ⟩)
      lookupSubst-weaken _ (τ ▹ _ ↦ _) _ (Zero ⟨ IsZero refl ⟩) = refl
      lookupSubst-weaken p (τ ▹ _ ↦ u) nm (Suc n ⟨ IsSuc k ⟩) =
        trans (lookupSubst-cons-there (weakenSubst p τ) (weakenTerm p u) nm (n ⟨ k ⟩))
              (trans (lookupSubst-weaken p τ nm (n ⟨ k ⟩))
                     (cong (weakenTerm p) (sym (lookupSubst-cons-there τ u nm (n ⟨ k ⟩)))))

      @0 coerce-joinSubLeft : ∀ {@0 y} {@0 α′ β′} (p : (α′ ▸ y) ⊆ β′) {@0 w : Name} (j : w ∈ α′)
                            → coerce (joinSubLeft (sing _) p) j ≡ coerce p (coerce (subBindDrop {y = y} subRefl) j)
      coerce-joinSubLeft < EmptyR >     _         = refl
      coerce-joinSubLeft < ConsR _ p >  j         = cong inThere (coerce-joinSubLeft < p > j)
      coerce-joinSubLeft < ConsL _ _ >  (_ ⟨ _ ⟩) = refl

      @0 coerce-subRefl : ∀ {@0 α′} {@0 w : Name} (j : w ∈ α′) → coerce subRefl j ≡ j
      coerce-subRefl {α′ = []} (_ ⟨ () ⟩)
      coerce-subRefl {α′ = Erased _ ∷ _} (Zero ⟨ IsZero refl ⟩) = refl
      coerce-subRefl {α′ = Erased _ ∷ α′} (Suc n ⟨ IsSuc j ⟩) =
        cong inThere (coerce-subRefl {α′ = α′} (n ⟨ j ⟩))

      @0 lookupSubst-subToSubst : ∀ {@0 α′ β′} (r′ : Singleton α′) (p : α′ ⊆ β′) (@0 w : Name) (j : w ∈ α′)
                                → lookupSubst (subToSubst r′ p) w j ≡ TVar (⟨ w ⟩ coerce p j)
      lookupSubst-subToSubst (sing []) _ _ (_ ⟨ () ⟩)
      lookupSubst-subToSubst (sing (Erased _ ∷ _)) _ _ (Zero ⟨ IsZero refl ⟩) = refl
      lookupSubst-subToSubst (sing (Erased y ∷ α′)) p w (Suc m ⟨ IsSuc j ⟩) =
        trans (lookupSubst-cons-there (subToSubst (sing α′) (joinSubLeft (sing _) p)) (TVar (⟨ y ⟩ coerce p inHere)) w (m ⟨ j ⟩))
              (trans (lookupSubst-subToSubst (sing α′) (joinSubLeft (sing _) p) w (m ⟨ j ⟩))
                     (cong (λ k → TVar (⟨ w ⟩ k)) (coerce-joinSubLeft {y = y} p (m ⟨ j ⟩))))

      @0 lookupSubst-idSubst : (r : Singleton α) (@0 nm : Name) (k : nm ∈ α)
                             → lookupSubst (idSubst r) nm k ≡ TVar (⟨ nm ⟩ k)
      lookupSubst-idSubst r nm k =
        trans (lookupSubst-subToSubst r subRefl nm k)
              (cong (λ j → TVar (⟨ nm ⟩ j)) (coerce-subRefl k))

      @0 lookupSubst-lift-here : (τ : α ⇒ β)
                               → lookupSubst (liftBindSubst {x = x} {y = y} τ) x inHere ≡ TVar (⟨ y ⟩ inHere)
      lookupSubst-lift-here _ = refl

      @0 lookupSubst-lift-there : (τ : α ⇒ β) (@0 nm : Name) (k : nm ∈ α)
                                → lookupSubst (liftBindSubst {x = x} {y = y} τ) nm (coerce (subBindDrop subRefl) k)
                                ≡ weakenTerm (subBindDrop subRefl) (lookupSubst τ nm k)
      lookupSubst-lift-there τ nm k =
        trans (lookupSubst-cons-there (weakenSubst (subBindDrop subRefl) τ) (TVar (⟨ _ ⟩ inHere)) nm k)
              (lookupSubst-weaken (subBindDrop subRefl) τ nm k)

      @0 lookupSubst-top-here : (r : Singleton α) (u : Term α)
                              → lookupSubst (idSubst r ▹ x ↦ u) x inHere ≡ u
      lookupSubst-top-here _ _ = refl

      @0 lookupSubst-top-there : (r : Singleton α) (u : Term α) (@0 nm : Name) (k : nm ∈ α)
                               → lookupSubst (idSubst r ▹ x ↦ u) nm (coerce (subBindDrop subRefl) k)
                               ≡ TVar (⟨ nm ⟩ k)
      lookupSubst-top-there r u nm k =
        trans (lookupSubst-cons-there (idSubst r) u nm k)
              (lookupSubst-idSubst r nm k)

  @0 subAligned-lift : ∀ {m n} {ρ₁ : ScopeEnv m α} {ρ₂ : ScopeEnv n β}
                       {σ : ULSub m n} {τ : α ⇒ β}
                     → SubAligned ρ₁ ρ₂ σ τ
                     → SubAligned (extScopeEnv x ρ₁) (extScopeEnv y ρ₂) (liftLSub σ) (liftBindSubst {x = x} {y = y} τ)
  subAligned-lift {x = x} {y = y} {τ = τ} _ iz = lookupSubst-lift-here {x = x} {y = y} τ
  subAligned-lift {x = x} {y = y} {ρ₁ = ρ₁} {ρ₂ = ρ₂} {σ = σ} {τ = τ} al (is i) with ρ₁ i in eq
  ... | ⟨ nm ⟩ k =
    trans (lookupSubst-lift-there {x = x} {y = y} τ nm k)
          (trans (cong (weakenTerm (subBindDrop subRefl)) (subst0 (λ where (⟨ nm′ ⟩ k′) → lookupSubst τ nm′ k′ ≡ levelToCore ρ₂ (σ i)) eq (al i)))
                 (sym (levelToCore-wkLevel {x = y} ρ₂ (σ i))))

  @0 subAligned-top : ∀ {n} (r : Singleton α) (ρ : ScopeEnv n α) (u : ULevel n)
                    → SubAligned (extScopeEnv x ρ) ρ (topLSub u) (idSubst r ▹ x ↦ levelToCore ρ u)
  subAligned-top {x = x} r ρ u iz = lookupSubst-top-here {x = x} r (levelToCore ρ u)
  subAligned-top {x = x} r ρ u (is i) with ρ i
  ... | ⟨ nm ⟩ k = lookupSubst-top-there {x = x} r (levelToCore ρ u) nm k

  @0 levelToCore-substTop : ∀ {n} (r : Singleton α) (ρ : ScopeEnv n α) (u : ULevel n) (l : ULevel (suc n))
                          → levelToCore ρ (substTopLevel u l)
                          ≡ substTop r (levelToCore ρ u) (levelToCore (extScopeEnv x ρ) l)
  levelToCore-substTop {x = x} r ρ u l =
    levelToCore-subst (subAligned-top {x = x} r ρ u) l

  @0 sortToCore-substTop : ∀ {n} (r : Singleton α) (ρ : ScopeEnv n α) (u : ULevel n) (s : USort (suc n))
                         → sortToCore ρ (substTopSort u s)
                         ≡ substTop r (levelToCore ρ u) (sortToCore (extScopeEnv x ρ) s)
  sortToCore-substTop {x = x} r ρ u s =
    sortToCore-subst (subAligned-top {x = x} r ρ u) s
