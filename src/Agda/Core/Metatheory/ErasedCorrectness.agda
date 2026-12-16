{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory for Agda Core's Erased Target Calculus `λ□` and Optimization Passes.
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}` — every theorem is proved
--   constructively and verified natively by Agda!
--
--   Contents:
--     Part 1. `λ□` Weakening & Substitution Algebra (`weakenETerm-id`, `weakenETerm-comp`,
--             `substETerm-ext`, `substETerm-wk`, `substETerm-id`, `weakenETerm-subst`,
--             `substETerm-comp`, `substETop-comm`).
--     Part 2. Dead-Variable Substitution Invariance (`isVarUsedE-irrel`, `deadLet-substETop`).
--     Part 3. Declarative Big-Step Semantics `EvalE`, Determinism (`EvalE-det`), and
--             Soundness of the Executable Evaluator (`evalEWhnf-sound`).
--     Part 4. Pass 1 Local Optimization Correctness (`OptRel`, `optETerm-rel`, `OptRel-subst`,
--             `OptRel-sim`, `optETerm-sound` — MetaRocq `EOptimizePropBoxes` analogue!).
--     Part 5. Pass 3 Constructor & Record Field-Stripping Correctness (`extESubstMask-correct`
--             & `remapProjIdx-correct` — MetaRocq `ERemoveParams` analogue!).
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Checkers.OptimizeErased

module Agda.Core.Metatheory.ErasedCorrectness
    {{@0 globals : Globals}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y    : Name
  @0 α β γ δ : Scope Name
  @0 rβ     : RScope Name
  @0 d      : NameData
  @0 c      : NameDataCon d
  @0 cs     : RScope (NameDataCon d)

---------------------------------------------------------------------------------------------------
                               {- Small Equality & Bool Helpers -}
---------------------------------------------------------------------------------------------------

@0 ⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

@0 ||-false-l : ∀ {a b : Bool} → (a || b) ≡ False → a ≡ False
||-false-l {False} refl = refl
||-false-l {True}  ()

@0 ||-false-r : ∀ {a b : Bool} → (a || b) ≡ False → b ≡ False
||-false-r {False} {False} refl = refl
||-false-r {False} {True}  ()
||-false-r {True}          ()

@0 eqIdx-refl : (k : Index) → eqIdx k k ≡ True
eqIdx-refl Zero    = refl
eqIdx-refl (Suc k) = eqIdx-refl k

@0 eqIdx-true : ∀ {m n : Index} → eqIdx m n ≡ True → m ≡ n
eqIdx-true {Zero}  {Zero}  refl = refl
eqIdx-true {Suc m} {Suc n} eq   = cong Suc (eqIdx-true eq)

@0 eqIdx-false-neq : ∀ {m n : Index} → eqIdx m n ≡ False → m ≡ n → ⊥
eqIdx-false-neq {m} eq refl with trans (sym (eqIdx-refl m)) eq
... | ()

---------------------------------------------------------------------------------------------------
                        {- Part 1: `λ□` Weakening & Substitution Algebra -}
---------------------------------------------------------------------------------------------------

opaque
  unfolding ScopeThings RScope rScopeLenIdx extESubstKeep extESubstList extESubstBoxes maskRScope maskSingRScope extESubstMask


  @0 coerce-subRefl : (p : x ∈ α) → coerce subRefl p ≡ p
  coerce-subRefl {α = []}              (_ ⟨ () ⟩)
  coerce-subRefl {α = Erased _ ∷ _}    (Zero  ⟨ IsZero refl ⟩) = refl
  coerce-subRefl {α = Erased _ ∷ α}    (Suc n ⟨ IsSuc p ⟩)     =
    cong (λ where (m ⟨ q ⟩) → Suc m ⟨ IsSuc q ⟩) (coerce-subRefl {α = α} (n ⟨ p ⟩))

  @0 coerce-subTrans : (p : α ⊆ β) (q : β ⊆ γ) (k : x ∈ α)
                     → coerce q (coerce p k) ≡ coerce (subTrans p q) k
  coerce-subTrans < EmptyL >     _             (_ ⟨ () ⟩)
  coerce-subTrans < EmptyR >     _             _                     = refl
  coerce-subTrans < ConsL _ _ >  < EmptyR >    _                     = refl
  coerce-subTrans < ConsR _ _ >  < EmptyR >    _                     = refl
  coerce-subTrans < ConsL _ _ >  < ConsL _ _ > (Zero  ⟨ IsZero refl ⟩) = refl
  coerce-subTrans < ConsL _ p >  < ConsL _ q > (Suc n ⟨ IsSuc k ⟩)   =
    cong inThere (coerce-subTrans < p > < q > (n ⟨ k ⟩))
  coerce-subTrans < ConsR _ p >  < ConsL _ q > k                     =
    cong inThere (coerce-subTrans < p > < q > k)
  coerce-subTrans < ConsL x p >  < ConsR _ q > k                     =
    cong inThere (coerce-subTrans < ConsL x p > < q > k)
  coerce-subTrans < ConsR x p >  < ConsR _ q > k                     =
    cong inThere (coerce-subTrans < ConsR x p > < q > k)

  @0 coerce-subBindDrop-subRefl : (k : x ∈ α) → coerce (subBindDrop {y = y} subRefl) k ≡ inThere k
  coerce-subBindDrop-subRefl (n ⟨ p ⟩) =
    cong (λ where (m ⟨ q ⟩) → Suc m ⟨ IsSuc q ⟩) (coerce-subRefl (n ⟨ p ⟩))

  @0 coerce-subBindKeep-here : (p : α ⊆ β) → coerce (subBindKeep {y = y} p) inHere ≡ inHere
  coerce-subBindKeep-here _ = refl

  @0 coerce-subBindKeep-there : (p : α ⊆ β) (k : x ∈ α) → coerce (subBindKeep {y = y} p) (inThere k) ≡ inThere (coerce p k)
  coerce-subBindKeep-there _ _ = refl

  @0 inBindCase-here : ∀ {A : Set} (g : x ∈ α → A) (f : @0 x ≡ x → A) → inBindCase (inHere {α = α}) g f ≡ f refl
  inBindCase-here _ _ = refl

  @0 inBindCase-there : ∀ {A : Set} (k : x ∈ α) (g : x ∈ α → A) (f : @0 x ≡ y → A) → inBindCase (inThere {y = y} k) g f ≡ g k
  inBindCase-there (Zero  ⟨ IsZero refl ⟩) _ _ = refl
  inBindCase-there (Suc _ ⟨ IsSuc _ ⟩)     _ _ = refl

  -- Pointwise weakening congruence on `ETerm`
  @0 weakenETerm-cong     : ∀ {p q : α ⊆ β} → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ coerce q k) → (t : ETerm α) → weakenETerm p t ≡ weakenETerm q t
  @0 weakenETermList-cong : ∀ {p q : α ⊆ β} → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ coerce q k) → (ts : List (ETerm α)) → weakenETermList p ts ≡ weakenETermList q ts
  @0 weakenEBranch-cong   : ∀ {p q : α ⊆ β} → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ coerce q k) → (b : EBranch α {d = d} c) → weakenEBranch p b ≡ weakenEBranch q b
  @0 weakenEBranches-cong : ∀ {p q : α ⊆ β} → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ coerce q k) → (bs : EBranches α d cs) → weakenEBranches p bs ≡ weakenEBranches q bs

  @0 coerce-subBindKeep-cong : ∀ {p q : α ⊆ β} → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ coerce q k)
                             → ∀ {@0 z} (k : z ∈ (α ▸ y)) → coerce (subBindKeep {y = y} p) k ≡ coerce (subBindKeep {y = y} q) k
  coerce-subBindKeep-cong h (Zero  ⟨ IsZero refl ⟩) = refl
  coerce-subBindKeep-cong h (Suc n ⟨ IsSuc k ⟩)     = cong inThere (h (n ⟨ k ⟩))

  @0 coerce-subExtScopeKeep-cong : ∀ {p q : α ⊆ β} (r : Singleton rβ)
                                 → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ coerce q k)
                                 → ∀ {@0 z} (k : z ∈ (α ◂▸ rβ)) → coerce (subExtScopeKeep r p) k ≡ coerce (subExtScopeKeep r q) k
  coerce-subExtScopeKeep-cong ([] ⟨ refl ⟩)             h k = h k
  coerce-subExtScopeKeep-cong ((Erased _ ∷ s) ⟨ refl ⟩) h k =
    coerce-subExtScopeKeep-cong (s ⟨ refl ⟩) (coerce-subBindKeep-cong h) k

  @0 coerce-subBindKeep-subTrans : (p : α ⊆ β) (q : β ⊆ γ) (@0 z : Name) (k : z ∈ (α ▸ y))
                                 → coerce (subTrans (subBindKeep {y = y} p) (subBindKeep {y = y} q)) k
                                   ≡ coerce (subBindKeep {y = y} (subTrans p q)) k
  coerce-subBindKeep-subTrans p q z (Zero  ⟨ IsZero refl ⟩) =
    sym (coerce-subTrans (subBindKeep p) (subBindKeep q) inHere)
  coerce-subBindKeep-subTrans p q z (Suc n ⟨ IsSuc k ⟩) =
    trans (sym (coerce-subTrans (subBindKeep p) (subBindKeep q) (inThere (n ⟨ k ⟩))))
          (cong inThere (coerce-subTrans p q (n ⟨ k ⟩)))

  @0 coerce-subExtScopeKeep-subTrans : (r : Singleton rβ) (p : α ⊆ β) (q : β ⊆ γ) (@0 z : Name) (k : z ∈ (α ◂▸ rβ))
                                     → coerce (subTrans (subExtScopeKeep r p) (subExtScopeKeep r q)) k
                                       ≡ coerce (subExtScopeKeep r (subTrans p q)) k
  coerce-subExtScopeKeep-subTrans ([] ⟨ refl ⟩)             _ _ _ _ = refl
  coerce-subExtScopeKeep-subTrans ((Erased _ ∷ s) ⟨ refl ⟩) p q z k =
    trans (coerce-subExtScopeKeep-subTrans (s ⟨ refl ⟩) (subBindKeep p) (subBindKeep q) z k)
          (coerce-subExtScopeKeep-cong (s ⟨ refl ⟩) (λ j → coerce-subBindKeep-subTrans p q _ j) k)

  weakenETerm-cong _ EBox             = refl
  weakenETerm-cong h (EVar (⟨ y ⟩ k)) = cong (λ k' → EVar (⟨ y ⟩ k')) (h k)
  weakenETerm-cong _ (EDef _)         = refl
  weakenETerm-cong h (ECon d c us)    = cong (ECon d c) (weakenETermList-cong h us)
  weakenETerm-cong h (ERecCon rn us)  = cong (ERecCon rn) (weakenETermList-cong h us)
  weakenETerm-cong h (ELam y b)       = cong (ELam y) (weakenETerm-cong (coerce-subBindKeep-cong h) b)
  weakenETerm-cong h (EApp u v)       = cong₂ EApp (weakenETerm-cong h u) (weakenETerm-cong h v)
  weakenETerm-cong h (EProj rn u f)   = cong (λ u' → EProj rn u' f) (weakenETerm-cong h u)
  weakenETerm-cong h (ECase d u bs)   = cong₂ (ECase d) (weakenETerm-cong h u) (weakenEBranches-cong h bs)
  weakenETerm-cong _ (ELit _)         = refl
  weakenETerm-cong h (ELet y u v)     = cong₂ (ELet y) (weakenETerm-cong h u) (weakenETerm-cong (coerce-subBindKeep-cong h) v)

  weakenETermList-cong _ []       = refl
  weakenETermList-cong h (u ∷ us) = cong₂ _∷_ (weakenETerm-cong h u) (weakenETermList-cong h us)

  weakenEBranch-cong h (EBBranch rc r b) = cong (EBBranch rc r) (weakenETerm-cong (coerce-subExtScopeKeep-cong r h) b)
  weakenEBranch-cong _ (EBAbsurd _ _)    = refl

  weakenEBranches-cong _ EBsNil         = refl
  weakenEBranches-cong h (EBsCons b bs) = cong₂ EBsCons (weakenEBranch-cong h b) (weakenEBranches-cong h bs)

  @0 coerce-subBindKeep-id : ∀ {p : α ⊆ α} → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ k)
                           → ∀ {@0 z} (k : z ∈ (α ▸ y)) → coerce (subBindKeep {y = y} p) k ≡ k
  coerce-subBindKeep-id _ (Zero  ⟨ IsZero refl ⟩) = refl
  coerce-subBindKeep-id h (Suc n ⟨ IsSuc k ⟩)     = cong inThere (h (n ⟨ k ⟩))

  @0 coerce-subExtScopeKeep-id : ∀ {p : α ⊆ α} (r : Singleton rβ) → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ k)
                               → ∀ {@0 z} (k : z ∈ (α ◂▸ rβ)) → coerce (subExtScopeKeep r p) k ≡ k
  coerce-subExtScopeKeep-id ([] ⟨ refl ⟩)             h k = h k
  coerce-subExtScopeKeep-id ((Erased _ ∷ s) ⟨ refl ⟩) h k =
    coerce-subExtScopeKeep-id (s ⟨ refl ⟩) (coerce-subBindKeep-id h) k

  -- | Theorem 1.1: Identity weakening on `ETerm`.
  @0 weakenETerm-id-gen     : ∀ {p : α ⊆ α} → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ k) → (t : ETerm α) → weakenETerm p t ≡ t
  @0 weakenETermList-id-gen : ∀ {p : α ⊆ α} → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ k) → (ts : List (ETerm α)) → weakenETermList p ts ≡ ts
  @0 weakenEBranch-id-gen   : ∀ {p : α ⊆ α} → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ k) → (b : EBranch α {d = d} c) → weakenEBranch p b ≡ b
  @0 weakenEBranches-id-gen : ∀ {p : α ⊆ α} → (∀ {@0 z} (k : z ∈ α) → coerce p k ≡ k) → (bs : EBranches α d cs) → weakenEBranches p bs ≡ bs

  weakenETerm-id-gen _ EBox             = refl
  weakenETerm-id-gen h (EVar (⟨ y ⟩ k)) = cong (λ k' → EVar (⟨ y ⟩ k')) (h k)
  weakenETerm-id-gen _ (EDef _)         = refl
  weakenETerm-id-gen h (ECon d c us)    = cong (ECon d c) (weakenETermList-id-gen h us)
  weakenETerm-id-gen h (ERecCon rn us)  = cong (ERecCon rn) (weakenETermList-id-gen h us)
  weakenETerm-id-gen h (ELam y b)       = cong (ELam y) (weakenETerm-id-gen (coerce-subBindKeep-id h) b)
  weakenETerm-id-gen h (EApp u v)       = cong₂ EApp (weakenETerm-id-gen h u) (weakenETerm-id-gen h v)
  weakenETerm-id-gen h (EProj rn u f)   = cong (λ u' → EProj rn u' f) (weakenETerm-id-gen h u)
  weakenETerm-id-gen h (ECase d u bs)   = cong₂ (ECase d) (weakenETerm-id-gen h u) (weakenEBranches-id-gen h bs)
  weakenETerm-id-gen _ (ELit _)         = refl
  weakenETerm-id-gen h (ELet y u v)     = cong₂ (ELet y) (weakenETerm-id-gen h u) (weakenETerm-id-gen (coerce-subBindKeep-id h) v)

  weakenETermList-id-gen _ []       = refl
  weakenETermList-id-gen h (u ∷ us) = cong₂ _∷_ (weakenETerm-id-gen h u) (weakenETermList-id-gen h us)

  weakenEBranch-id-gen h (EBBranch rc r b) = cong (EBBranch rc r) (weakenETerm-id-gen (coerce-subExtScopeKeep-id r h) b)
  weakenEBranch-id-gen _ (EBAbsurd _ _)    = refl

  weakenEBranches-id-gen _ EBsNil         = refl
  weakenEBranches-id-gen h (EBsCons b bs) = cong₂ EBsCons (weakenEBranch-id-gen h b) (weakenEBranches-id-gen h bs)

  @0 weakenETerm-id : (t : ETerm α) → weakenETerm subRefl t ≡ t
  weakenETerm-id = weakenETerm-id-gen coerce-subRefl

  -- | Theorem 1.2: Composition of weakenings on `ETerm`.
  @0 weakenETerm-comp     : (p : α ⊆ β) (q : β ⊆ γ) (t : ETerm α) → weakenETerm q (weakenETerm p t) ≡ weakenETerm (subTrans p q) t
  @0 weakenETermList-comp : (p : α ⊆ β) (q : β ⊆ γ) (ts : List (ETerm α)) → weakenETermList q (weakenETermList p ts) ≡ weakenETermList (subTrans p q) ts
  @0 weakenEBranch-comp   : (p : α ⊆ β) (q : β ⊆ γ) (b : EBranch α {d = d} c) → weakenEBranch q (weakenEBranch p b) ≡ weakenEBranch (subTrans p q) b
  @0 weakenEBranches-comp : (p : α ⊆ β) (q : β ⊆ γ) (bs : EBranches α d cs) → weakenEBranches q (weakenEBranches p bs) ≡ weakenEBranches (subTrans p q) bs

  weakenETerm-comp _ _ EBox             = refl
  weakenETerm-comp p q (EVar (⟨ y ⟩ k)) = cong (λ k' → EVar (⟨ y ⟩ k')) (coerce-subTrans p q k)
  weakenETerm-comp _ _ (EDef _)         = refl
  weakenETerm-comp p q (ECon d c us)    = cong (ECon d c) (weakenETermList-comp p q us)
  weakenETerm-comp p q (ERecCon rn us)  = cong (ERecCon rn) (weakenETermList-comp p q us)
  weakenETerm-comp p q (ELam y b)       =
    cong (ELam y) (trans (weakenETerm-comp (subBindKeep p) (subBindKeep q) b)
                         (weakenETerm-cong (λ j → coerce-subBindKeep-subTrans p q _ j) b))
  weakenETerm-comp p q (EApp u v)       = cong₂ EApp (weakenETerm-comp p q u) (weakenETerm-comp p q v)
  weakenETerm-comp p q (EProj rn u f)   = cong (λ u' → EProj rn u' f) (weakenETerm-comp p q u)
  weakenETerm-comp p q (ECase d u bs)   = cong₂ (ECase d) (weakenETerm-comp p q u) (weakenEBranches-comp p q bs)
  weakenETerm-comp _ _ (ELit _)         = refl
  weakenETerm-comp p q (ELet y u v)     =
    cong₂ (ELet y) (weakenETerm-comp p q u)
                   (trans (weakenETerm-comp (subBindKeep p) (subBindKeep q) v)
                          (weakenETerm-cong (λ j → coerce-subBindKeep-subTrans p q _ j) v))

  weakenETermList-comp _ _ []       = refl
  weakenETermList-comp p q (u ∷ us) = cong₂ _∷_ (weakenETerm-comp p q u) (weakenETermList-comp p q us)

  weakenEBranch-comp p q (EBBranch rc r b) =
    cong (EBBranch rc r) (trans (weakenETerm-comp (subExtScopeKeep r p) (subExtScopeKeep r q) b)
                                (weakenETerm-cong (λ j → coerce-subExtScopeKeep-subTrans r p q _ j) b))
  weakenEBranch-comp _ _ (EBAbsurd _ _)    = refl

  weakenEBranches-comp _ _ EBsNil         = refl
  weakenEBranches-comp p q (EBsCons b bs) = cong₂ EBsCons (weakenEBranch-comp p q b) (weakenEBranches-comp p q bs)

  ---------------------------------------------------------------------------------------------------
                       {- Substitution Extensionality, Weakening & Composition -}
  ---------------------------------------------------------------------------------------------------

  -- Pointwise equivalence of erased substitutions
  @0 _≈ES_ : ESubst α β → ESubst α β → Set
  _≈ES_ {α = α} σ₁ σ₂ = ∀ (@0 z : Name) (k : z ∈ α) → lookupESubst σ₁ z k ≡ lookupESubst σ₂ z k

  @0 lookupESubst-cons-there : (σ : ESubst α β) (u : ETerm β) (@0 z : Name) (k : z ∈ α)
                             → lookupESubst (ESCons {x = y} σ u) z (inThere k) ≡ lookupESubst σ z k
  lookupESubst-cons-there _ _ _ (Zero  ⟨ IsZero refl ⟩) = refl
  lookupESubst-cons-there _ _ _ (Suc _ ⟨ IsSuc _ ⟩)     = refl

  @0 lookupESubst-weaken : (p : β ⊆ γ) (σ : ESubst α β) (@0 z : Name) (k : z ∈ α)
                      → lookupESubst (weakenESubst p σ) z k ≡ weakenETerm p (lookupESubst σ z k)
  lookupESubst-weaken _ ESNil        _ (_ ⟨ () ⟩)
  lookupESubst-weaken p (ESWk q)     z k =
    cong (λ k' → EVar (⟨ z ⟩ k')) (sym (coerce-subTrans q p k))
  lookupESubst-weaken p (ESCons σ u) z (Zero  ⟨ IsZero refl ⟩) = refl
  lookupESubst-weaken p (ESCons σ u) z (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupESubst-cons-there (weakenESubst p σ) (weakenETerm p u) z (n ⟨ k ⟩))
          (trans (lookupESubst-weaken p σ z (n ⟨ k ⟩))
                 (sym (cong (weakenETerm p) (lookupESubst-cons-there σ u z (n ⟨ k ⟩)))))

  @0 liftBindESubst-ext : {σ₁ σ₂ : ESubst α β} → σ₁ ≈ES σ₂ → liftBindESubst {x = y} σ₁ ≈ES liftBindESubst {x = y} σ₂
  liftBindESubst-ext h z (Zero  ⟨ IsZero refl ⟩) = refl
  liftBindESubst-ext {y = y} {σ₁ = σ₁} {σ₂ = σ₂} h z (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₁) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
          (trans (lookupESubst-weaken (subBindDrop subRefl) σ₁ z (n ⟨ k ⟩))
                 (trans (cong (weakenETerm (subBindDrop subRefl)) (h z (n ⟨ k ⟩)))
                        (trans (sym (lookupESubst-weaken (subBindDrop subRefl) σ₂ z (n ⟨ k ⟩)))
                               (sym (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₂) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))))))


  @0 extESubstKeep-ext : (r : Singleton rβ) {σ₁ σ₂ : ESubst α β} → σ₁ ≈ES σ₂
                    → extESubstKeep r σ₁ ≈ES extESubstKeep r σ₂
  extESubstKeep-ext ([] ⟨ refl ⟩)             h = h
  extESubstKeep-ext ((Erased _ ∷ s) ⟨ refl ⟩) {σ₁} {σ₂} h = extESubstKeep-ext (s ⟨ refl ⟩) (liftBindESubst-ext {σ₁ = σ₁} {σ₂ = σ₂} h)

  -- | Theorem 1.3: Pointwise extensionality of `substETerm`.
  @0 substETerm-ext     : {σ₁ σ₂ : ESubst α β} → σ₁ ≈ES σ₂ → (t : ETerm α) → substETerm σ₁ t ≡ substETerm σ₂ t
  @0 substETermList-ext : {σ₁ σ₂ : ESubst α β} → σ₁ ≈ES σ₂ → (ts : List (ETerm α)) → substETermList σ₁ ts ≡ substETermList σ₂ ts
  @0 substEBranch-ext   : {σ₁ σ₂ : ESubst α β} → σ₁ ≈ES σ₂ → (b : EBranch α {d = d} c) → substEBranch σ₁ b ≡ substEBranch σ₂ b
  @0 substEBranches-ext : {σ₁ σ₂ : ESubst α β} → σ₁ ≈ES σ₂ → (bs : EBranches α d cs) → substEBranches σ₁ bs ≡ substEBranches σ₂ bs

  substETerm-ext _ EBox             = refl
  substETerm-ext h (EVar (⟨ y ⟩ k)) = h y k
  substETerm-ext _ (EDef _)         = refl
  substETerm-ext h (ECon d c us)    = cong (ECon d c) (substETermList-ext h us)
  substETerm-ext h (ERecCon rn us)  = cong (ERecCon rn) (substETermList-ext h us)
  substETerm-ext {σ₁ = σ₁} {σ₂ = σ₂} h (ELam y b)       = cong (ELam y) (substETerm-ext (liftBindESubst-ext {σ₁ = σ₁} {σ₂ = σ₂} h) b)
  substETerm-ext h (EApp u v)       = cong₂ EApp (substETerm-ext h u) (substETerm-ext h v)
  substETerm-ext h (EProj rn u f)   = cong (λ u' → EProj rn u' f) (substETerm-ext h u)
  substETerm-ext h (ECase d u bs)   = cong₂ (ECase d) (substETerm-ext h u) (substEBranches-ext h bs)
  substETerm-ext _ (ELit _)         = refl
  substETerm-ext {σ₁ = σ₁} {σ₂ = σ₂} h (ELet y u v)     = cong₂ (ELet y) (substETerm-ext h u) (substETerm-ext (liftBindESubst-ext {σ₁ = σ₁} {σ₂ = σ₂} h) v)

  substETermList-ext _ []       = refl
  substETermList-ext h (u ∷ us) = cong₂ _∷_ (substETerm-ext h u) (substETermList-ext h us)

  substEBranch-ext h (EBBranch rc r b) = cong (EBBranch rc r) (substETerm-ext (extESubstKeep-ext r h) b)
  substEBranch-ext _ (EBAbsurd _ _)    = refl

  substEBranches-ext _ EBsNil         = refl
  substEBranches-ext h (EBsCons b bs) = cong₂ EBsCons (substEBranch-ext h b) (substEBranches-ext h bs)

  -- | Theorem 1.4: `ESWk p` acts identically to `weakenETerm p` (and `ESWk subRefl` is identity!).
  @0 liftBindESubst-wk : (p : α ⊆ β) → liftBindESubst {x = y} (ESWk p) ≈ES ESWk (subBindKeep {y = y} p)
  liftBindESubst-wk p z (Zero  ⟨ IsZero refl ⟩) =
    cong (λ k → EVar (⟨ z ⟩ k)) (sym (coerce-subBindKeep-here p))
  liftBindESubst-wk {y = y} p z (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) (ESWk p)) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
          (trans (lookupESubst-weaken (subBindDrop subRefl) (ESWk p) z (n ⟨ k ⟩))
                 (cong (λ k' → EVar (⟨ z ⟩ k'))
                       (trans (coerce-subBindDrop-subRefl (coerce p (n ⟨ k ⟩)))
                              (sym (coerce-subBindKeep-there p (n ⟨ k ⟩))))))


  @0 extESubstKeep-wk : (r : Singleton rβ) (p : α ⊆ β) → extESubstKeep r (ESWk p) ≈ES ESWk (subExtScopeKeep r p)
  extESubstKeep-wk ([] ⟨ refl ⟩)             _ _ _ = refl
  extESubstKeep-wk ((Erased _ ∷ s) ⟨ refl ⟩) p z k =
    trans (extESubstKeep-ext (s ⟨ refl ⟩) (liftBindESubst-wk p) z k)
          (extESubstKeep-wk (s ⟨ refl ⟩) (subBindKeep p) z k)

  @0 substETerm-wk     : (p : α ⊆ β) (t : ETerm α) → substETerm (ESWk p) t ≡ weakenETerm p t
  @0 substETermList-wk : (p : α ⊆ β) (ts : List (ETerm α)) → substETermList (ESWk p) ts ≡ weakenETermList p ts
  @0 substEBranch-wk   : (p : α ⊆ β) (b : EBranch α {d = d} c) → substEBranch (ESWk p) b ≡ weakenEBranch p b
  @0 substEBranches-wk : (p : α ⊆ β) (bs : EBranches α d cs) → substEBranches (ESWk p) bs ≡ weakenEBranches p bs

  substETerm-wk _ EBox             = refl
  substETerm-wk _ (EVar _)         = refl
  substETerm-wk _ (EDef _)         = refl
  substETerm-wk p (ECon d c us)    = cong (ECon d c) (substETermList-wk p us)
  substETerm-wk p (ERecCon rn us)  = cong (ERecCon rn) (substETermList-wk p us)
  substETerm-wk p (ELam y b)       =
    cong (ELam y) (trans (substETerm-ext (liftBindESubst-wk p) b) (substETerm-wk (subBindKeep p) b))
  substETerm-wk p (EApp u v)       = cong₂ EApp (substETerm-wk p u) (substETerm-wk p v)
  substETerm-wk p (EProj rn u f)   = cong (λ u' → EProj rn u' f) (substETerm-wk p u)
  substETerm-wk p (ECase d u bs)   = cong₂ (ECase d) (substETerm-wk p u) (substEBranches-wk p bs)
  substETerm-wk _ (ELit _)         = refl
  substETerm-wk p (ELet y u v)     =
    cong₂ (ELet y) (substETerm-wk p u)
                   (trans (substETerm-ext (liftBindESubst-wk p) v) (substETerm-wk (subBindKeep p) v))

  substETermList-wk _ []       = refl
  substETermList-wk p (u ∷ us) = cong₂ _∷_ (substETerm-wk p u) (substETermList-wk p us)

  substEBranch-wk p (EBBranch rc r b) =
    cong (EBBranch rc r) (trans (substETerm-ext (extESubstKeep-wk r p) b) (substETerm-wk (subExtScopeKeep r p) b))
  substEBranch-wk _ (EBAbsurd _ _)    = refl

  substEBranches-wk _ EBsNil         = refl
  substEBranches-wk p (EBsCons b bs) = cong₂ EBsCons (substEBranch-wk p b) (substEBranches-wk p bs)

  @0 substETerm-id : (t : ETerm α) → substETerm (ESWk subRefl) t ≡ t
  substETerm-id t = trans (substETerm-wk subRefl t) (weakenETerm-id t)

  -- | Theorem 1.5: Weakening commutes with substitution (`weakenETerm p (substETerm σ t) ≡ substETerm (weakenESubst p σ) t`).
  @0 weakenESubst-liftBind : (p : β ⊆ γ) (σ : ESubst α β)
                        → weakenESubst (subBindKeep {y = y} p) (liftBindESubst {x = y} σ)
                          ≈ES liftBindESubst {x = y} (weakenESubst p σ)
  weakenESubst-liftBind p σ z (Zero  ⟨ IsZero refl ⟩) =
    trans (lookupESubst-weaken (subBindKeep p) (liftBindESubst σ) z inHere)
          (cong (λ k → EVar (⟨ z ⟩ k)) (coerce-subBindKeep-here p))
  weakenESubst-liftBind {y = y} p σ z (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupESubst-weaken (subBindKeep p) (liftBindESubst σ) z (inThere (n ⟨ k ⟩)))
          (trans (cong (weakenETerm (subBindKeep p)) (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
                                                           (lookupESubst-weaken (subBindDrop subRefl) σ z (n ⟨ k ⟩))))
                 (trans (weakenETerm-comp (subBindDrop subRefl) (subBindKeep p) (lookupESubst σ z (n ⟨ k ⟩)))
                        (trans (weakenETerm-cong (λ j → trans (sym (coerce-subTrans (subBindDrop subRefl) (subBindKeep p) j))
                                                              (trans (cong (coerce (subBindKeep p)) (coerce-subBindDrop-subRefl j))
                                                                     (trans (coerce-subBindKeep-there p j)
                                                                            (trans (sym (coerce-subBindDrop-subRefl (coerce p j)))
                                                                                   (coerce-subTrans p (subBindDrop subRefl) j)))))
                                                 (lookupESubst σ z (n ⟨ k ⟩)))
                               (trans (sym (weakenETerm-comp p (subBindDrop subRefl) (lookupESubst σ z (n ⟨ k ⟩))))
                                      (trans (cong (weakenETerm (subBindDrop subRefl)) (sym (lookupESubst-weaken p σ z (n ⟨ k ⟩))))
                                             (trans (sym (lookupESubst-weaken (subBindDrop subRefl) (weakenESubst p σ) z (n ⟨ k ⟩)))
                                                    (sym (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) (weakenESubst p σ)) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩)))))))))


  @0 weakenESubst-extKeep : (r : Singleton rβ) (p : β ⊆ γ) (σ : ESubst α β)
                       → weakenESubst (subExtScopeKeep r p) (extESubstKeep r σ)
                         ≈ES extESubstKeep r (weakenESubst p σ)
  weakenESubst-extKeep ([] ⟨ refl ⟩)             _ _ _ _ = refl
  weakenESubst-extKeep ((Erased _ ∷ s) ⟨ refl ⟩) p σ z k =
    trans (weakenESubst-extKeep (s ⟨ refl ⟩) (subBindKeep p) (liftBindESubst σ) z k)
          (extESubstKeep-ext (s ⟨ refl ⟩) (weakenESubst-liftBind p σ) z k)

  @0 weakenETerm-subst     : (p : β ⊆ γ) (σ : ESubst α β) (t : ETerm α) → weakenETerm p (substETerm σ t) ≡ substETerm (weakenESubst p σ) t
  @0 weakenETermList-subst : (p : β ⊆ γ) (σ : ESubst α β) (ts : List (ETerm α)) → weakenETermList p (substETermList σ ts) ≡ substETermList (weakenESubst p σ) ts
  @0 weakenEBranch-subst   : (p : β ⊆ γ) (σ : ESubst α β) (b : EBranch α {d = d} c) → weakenEBranch p (substEBranch σ b) ≡ substEBranch (weakenESubst p σ) b
  @0 weakenEBranches-subst : (p : β ⊆ γ) (σ : ESubst α β) (bs : EBranches α d cs) → weakenEBranches p (substEBranches σ bs) ≡ substEBranches (weakenESubst p σ) bs

  weakenETerm-subst _ _ EBox             = refl
  weakenETerm-subst p σ (EVar (⟨ y ⟩ k)) = sym (lookupESubst-weaken p σ y k)
  weakenETerm-subst _ _ (EDef _)         = refl
  weakenETerm-subst p σ (ECon d c us)    = cong (ECon d c) (weakenETermList-subst p σ us)
  weakenETerm-subst p σ (ERecCon rn us)  = cong (ERecCon rn) (weakenETermList-subst p σ us)
  weakenETerm-subst p σ (ELam y b)       =
    cong (ELam y) (trans (weakenETerm-subst (subBindKeep p) (liftBindESubst σ) b)
                         (substETerm-ext (weakenESubst-liftBind p σ) b))
  weakenETerm-subst p σ (EApp u v)       = cong₂ EApp (weakenETerm-subst p σ u) (weakenETerm-subst p σ v)
  weakenETerm-subst p σ (EProj rn u f)   = cong (λ u' → EProj rn u' f) (weakenETerm-subst p σ u)
  weakenETerm-subst p σ (ECase d u bs)   = cong₂ (ECase d) (weakenETerm-subst p σ u) (weakenEBranches-subst p σ bs)
  weakenETerm-subst _ _ (ELit _)         = refl
  weakenETerm-subst p σ (ELet y u v)     =
    cong₂ (ELet y) (weakenETerm-subst p σ u)
                   (trans (weakenETerm-subst (subBindKeep p) (liftBindESubst σ) v)
                          (substETerm-ext (weakenESubst-liftBind p σ) v))

  weakenETermList-subst _ _ []       = refl
  weakenETermList-subst p σ (u ∷ us) = cong₂ _∷_ (weakenETerm-subst p σ u) (weakenETermList-subst p σ us)

  weakenEBranch-subst p σ (EBBranch rc r b) =
    cong (EBBranch rc r) (trans (weakenETerm-subst (subExtScopeKeep r p) (extESubstKeep r σ) b)
                                (substETerm-ext (weakenESubst-extKeep r p σ) b))
  weakenEBranch-subst _ _ (EBAbsurd _ _)    = refl

  weakenEBranches-subst _ _ EBsNil         = refl
  weakenEBranches-subst p σ (EBsCons b bs) = cong₂ EBsCons (weakenEBranch-subst p σ b) (weakenEBranches-subst p σ bs)

  -- | Theorem 1.6: Substitution over Weakening (`substETerm σ (weakenETerm p t)`) and Full Substitution Composition!

  @0 compESub : ESubst β γ → α ⊆ β → ESubst α γ
  compESub {α = []}           _ _ = ESNil
  compESub {α = Erased x ∷ α} σ p =
    ESCons (compESub σ (subTrans (subBindDrop subRefl) p)) (lookupESubst σ x (coerce p inHere))

  @0 lookup-compESub : (σ : ESubst β γ) (p : α ⊆ β) (@0 z : Name) (k : z ∈ α)
                     → lookupESubst (compESub σ p) z k ≡ lookupESubst σ z (coerce p k)
  lookup-compESub {α = []}           _ _ _ (_ ⟨ () ⟩)
  lookup-compESub {α = Erased x ∷ α} σ p z (Zero  ⟨ IsZero refl ⟩) = refl
  lookup-compESub {α = Erased x ∷ α} σ p z (Suc n ⟨ IsSuc k ⟩)     =
    trans (lookupESubst-cons-there (compESub σ (subTrans (subBindDrop subRefl) p)) (lookupESubst σ x (coerce p inHere)) z (n ⟨ k ⟩))
          (trans (lookup-compESub σ (subTrans (subBindDrop subRefl) p) z (n ⟨ k ⟩))
                 (cong (lookupESubst σ z)
                       (trans (sym (coerce-subTrans (subBindDrop subRefl) p (n ⟨ k ⟩)))
                              (cong (coerce p) (coerce-subBindDrop-subRefl (n ⟨ k ⟩))))))

  @0 compESub-liftBind : (σ : ESubst β γ) (p : α ⊆ β)
                    → compESub (liftBindESubst {x = y} σ) (subBindKeep {y = y} p)
                      ≈ES liftBindESubst {x = y} (compESub σ p)
  compESub-liftBind σ p z (Zero  ⟨ IsZero refl ⟩) =
    trans (lookup-compESub (liftBindESubst σ) (subBindKeep p) z inHere)
          (cong (lookupESubst (liftBindESubst σ) z) (coerce-subBindKeep-here p))
  compESub-liftBind {y = y} σ p z (Suc n ⟨ IsSuc k ⟩) =
    trans (lookup-compESub (liftBindESubst σ) (subBindKeep p) z (inThere (n ⟨ k ⟩)))
          (trans (cong (lookupESubst (liftBindESubst σ) z) (coerce-subBindKeep-there p (n ⟨ k ⟩)))
                 (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ y ⟩ inHere)) z (coerce p (n ⟨ k ⟩)))
                        (trans (lookupESubst-weaken (subBindDrop subRefl) σ z (coerce p (n ⟨ k ⟩)))
                               (trans (cong (weakenETerm (subBindDrop subRefl)) (sym (lookup-compESub σ p z (n ⟨ k ⟩))))
                                      (trans (sym (lookupESubst-weaken (subBindDrop subRefl) (compESub σ p) z (n ⟨ k ⟩)))
                                             (sym (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) (compESub σ p)) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))))))))


  @0 compESub-extKeep : (r : Singleton rβ) (σ : ESubst β γ) (p : α ⊆ β)
                   → compESub (extESubstKeep r σ) (subExtScopeKeep r p)
                     ≈ES extESubstKeep r (compESub σ p)
  compESub-extKeep ([] ⟨ refl ⟩)             _ _ _ _ = refl
  compESub-extKeep ((Erased _ ∷ s) ⟨ refl ⟩) σ p z k =
    trans (compESub-extKeep (s ⟨ refl ⟩) (liftBindESubst σ) (subBindKeep p) z k)
          (extESubstKeep-ext (s ⟨ refl ⟩) (compESub-liftBind σ p) z k)

  @0 substETerm-weaken     : (σ : ESubst β γ) (p : α ⊆ β) (t : ETerm α) → substETerm σ (weakenETerm p t) ≡ substETerm (compESub σ p) t
  @0 substETermList-weaken : (σ : ESubst β γ) (p : α ⊆ β) (ts : List (ETerm α)) → substETermList σ (weakenETermList p ts) ≡ substETermList (compESub σ p) ts
  @0 substEBranch-weaken   : (σ : ESubst β γ) (p : α ⊆ β) (b : EBranch α {d = d} c) → substEBranch σ (weakenEBranch p b) ≡ substEBranch (compESub σ p) b
  @0 substEBranches-weaken : (σ : ESubst β γ) (p : α ⊆ β) (bs : EBranches α d cs) → substEBranches σ (weakenEBranches p bs) ≡ substEBranches (compESub σ p) bs

  substETerm-weaken _ _ EBox             = refl
  substETerm-weaken σ p (EVar (⟨ y ⟩ k)) = sym (lookup-compESub σ p y k)
  substETerm-weaken _ _ (EDef _)         = refl
  substETerm-weaken σ p (ECon d c us)    = cong (ECon d c) (substETermList-weaken σ p us)
  substETerm-weaken σ p (ERecCon rn us)  = cong (ERecCon rn) (substETermList-weaken σ p us)
  substETerm-weaken σ p (ELam y b)       =
    cong (ELam y) (trans (substETerm-weaken (liftBindESubst σ) (subBindKeep p) b)
                         (substETerm-ext (compESub-liftBind σ p) b))
  substETerm-weaken σ p (EApp u v)       = cong₂ EApp (substETerm-weaken σ p u) (substETerm-weaken σ p v)
  substETerm-weaken σ p (EProj rn u f)   = cong (λ u' → EProj rn u' f) (substETerm-weaken σ p u)
  substETerm-weaken σ p (ECase d u bs)   = cong₂ (ECase d) (substETerm-weaken σ p u) (substEBranches-weaken σ p bs)
  substETerm-weaken _ _ (ELit _)         = refl
  substETerm-weaken σ p (ELet y u v)     =
    cong₂ (ELet y) (substETerm-weaken σ p u)
                   (trans (substETerm-weaken (liftBindESubst σ) (subBindKeep p) v)
                          (substETerm-ext (compESub-liftBind σ p) v))

  substETermList-weaken _ _ []       = refl
  substETermList-weaken σ p (u ∷ us) = cong₂ _∷_ (substETerm-weaken σ p u) (substETermList-weaken σ p us)

  substEBranch-weaken σ p (EBBranch rc r b) =
    cong (EBBranch rc r) (trans (substETerm-weaken (extESubstKeep r σ) (subExtScopeKeep r p) b)
                                (substETerm-ext (compESub-extKeep r σ p) b))
  substEBranch-weaken _ _ (EBAbsurd _ _)    = refl

  substEBranches-weaken _ _ EBsNil         = refl
  substEBranches-weaken σ p (EBsCons b bs) = cong₂ EBsCons (substEBranch-weaken σ p b) (substEBranches-weaken σ p bs)

  -- Full substitution composition
  @0 compESubst : ESubst β γ → ESubst α β → ESubst α γ
  compESubst _ ESNil        = ESNil
  compESubst τ (ESWk p)     = compESub τ p
  compESubst τ (ESCons σ u) = ESCons (compESubst τ σ) (substETerm τ u)

  @0 lookup-compESubst : (τ : ESubst β γ) (σ : ESubst α β) (@0 z : Name) (k : z ∈ α)
                    → lookupESubst (compESubst τ σ) z k ≡ substETerm τ (lookupESubst σ z k)
  lookup-compESubst _ ESNil        _ (_ ⟨ () ⟩)
  lookup-compESubst τ (ESWk p)     z k = lookup-compESub τ p z k
  lookup-compESubst τ (ESCons σ u) z (Zero  ⟨ IsZero refl ⟩) = refl
  lookup-compESubst τ (ESCons σ u) z (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupESubst-cons-there (compESubst τ σ) (substETerm τ u) z (n ⟨ k ⟩))
          (trans (lookup-compESubst τ σ z (n ⟨ k ⟩))
                 (sym (cong (substETerm τ) (lookupESubst-cons-there σ u z (n ⟨ k ⟩)))))

  @0 compESubst-liftBind : (τ : ESubst β γ) (σ : ESubst α β)
                      → compESubst (liftBindESubst {x = y} τ) (liftBindESubst {x = y} σ)
                        ≈ES liftBindESubst {x = y} (compESubst τ σ)
  compESubst-liftBind τ σ z (Zero  ⟨ IsZero refl ⟩) = refl
  compESubst-liftBind {y = y} τ σ z (Suc n ⟨ IsSuc k ⟩) =
    trans (lookup-compESubst (liftBindESubst τ) (liftBindESubst σ) z (inThere (n ⟨ k ⟩)))
          (trans (cong (substETerm (liftBindESubst τ))
                       (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
                              (lookupESubst-weaken (subBindDrop subRefl) σ z (n ⟨ k ⟩))))
                 (trans (substETerm-weaken (liftBindESubst τ) (subBindDrop subRefl) (lookupESubst σ z (n ⟨ k ⟩)))
                        (trans (substETerm-ext (λ w j →
                                 trans (lookup-compESub (liftBindESubst τ) (subBindDrop subRefl) w j)
                                       (trans (cong (lookupESubst (liftBindESubst τ) w) (coerce-subBindDrop-subRefl j))
                                              (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) τ) (EVar (⟨ y ⟩ inHere)) w j)))
                                               (lookupESubst σ z (n ⟨ k ⟩)))
                               (trans (sym (weakenETerm-subst (subBindDrop subRefl) τ (lookupESubst σ z (n ⟨ k ⟩))))
                                      (trans (cong (weakenETerm (subBindDrop subRefl)) (sym (lookup-compESubst τ σ z (n ⟨ k ⟩))))
                                             (trans (sym (lookupESubst-weaken (subBindDrop subRefl) (compESubst τ σ) z (n ⟨ k ⟩)))
                                                    (sym (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) (compESubst τ σ)) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩)))))))))


  @0 compESubst-extKeep : (r : Singleton rβ) (τ : ESubst β γ) (σ : ESubst α β)
                     → compESubst (extESubstKeep r τ) (extESubstKeep r σ)
                       ≈ES extESubstKeep r (compESubst τ σ)
  compESubst-extKeep ([] ⟨ refl ⟩)             _ _ _ _ = refl
  compESubst-extKeep ((Erased _ ∷ s) ⟨ refl ⟩) τ σ z k =
    trans (compESubst-extKeep (s ⟨ refl ⟩) (liftBindESubst τ) (liftBindESubst σ) z k)
          (extESubstKeep-ext (s ⟨ refl ⟩) (compESubst-liftBind τ σ) z k)

  -- | Theorem 1.7: Full Substitution Composition Law for `λ□`!
  @0 substETerm-comp     : (τ : ESubst β γ) (σ : ESubst α β) (t : ETerm α) → substETerm τ (substETerm σ t) ≡ substETerm (compESubst τ σ) t
  @0 substETermList-comp : (τ : ESubst β γ) (σ : ESubst α β) (ts : List (ETerm α)) → substETermList τ (substETermList σ ts) ≡ substETermList (compESubst τ σ) ts
  @0 substEBranch-comp   : (τ : ESubst β γ) (σ : ESubst α β) (b : EBranch α {d = d} c) → substEBranch τ (substEBranch σ b) ≡ substEBranch (compESubst τ σ) b
  @0 substEBranches-comp : (τ : ESubst β γ) (σ : ESubst α β) (bs : EBranches α d cs) → substEBranches τ (substEBranches σ bs) ≡ substEBranches (compESubst τ σ) bs

  substETerm-comp _ _ EBox             = refl
  substETerm-comp τ σ (EVar (⟨ y ⟩ k)) = sym (lookup-compESubst τ σ y k)
  substETerm-comp _ _ (EDef _)         = refl
  substETerm-comp τ σ (ECon d c us)    = cong (ECon d c) (substETermList-comp τ σ us)
  substETerm-comp τ σ (ERecCon rn us)  = cong (ERecCon rn) (substETermList-comp τ σ us)
  substETerm-comp τ σ (ELam y b)       =
    cong (ELam y) (trans (substETerm-comp (liftBindESubst τ) (liftBindESubst σ) b)
                         (substETerm-ext (compESubst-liftBind τ σ) b))
  substETerm-comp τ σ (EApp u v)       = cong₂ EApp (substETerm-comp τ σ u) (substETerm-comp τ σ v)
  substETerm-comp τ σ (EProj rn u f)   = cong (λ u' → EProj rn u' f) (substETerm-comp τ σ u)
  substETerm-comp τ σ (ECase d u bs)   = cong₂ (ECase d) (substETerm-comp τ σ u) (substEBranches-comp τ σ bs)
  substETerm-comp _ _ (ELit _)         = refl
  substETerm-comp τ σ (ELet y u v)     =
    cong₂ (ELet y) (substETerm-comp τ σ u)
                   (trans (substETerm-comp (liftBindESubst τ) (liftBindESubst σ) v)
                          (substETerm-ext (compESubst-liftBind τ σ) v))

  substETermList-comp _ _ []       = refl
  substETermList-comp τ σ (u ∷ us) = cong₂ _∷_ (substETerm-comp τ σ u) (substETermList-comp τ σ us)

  substEBranch-comp τ σ (EBBranch rc r b) =
    cong (EBBranch rc r) (trans (substETerm-comp (extESubstKeep r τ) (extESubstKeep r σ) b)
                                (substETerm-ext (compESubst-extKeep r τ σ) b))
  substEBranch-comp _ _ (EBAbsurd _ _)    = refl

  substEBranches-comp _ _ EBsNil         = refl
  substEBranches-comp τ σ (EBsCons b bs) = cong₂ EBsCons (substEBranch-comp τ σ b) (substEBranches-comp τ σ bs)

  -- | Corollary 1.8: Commutation of `substETop` with arbitrary substitution `σ`!
  --   `(b[u/x])[σ] ≡ (b[lift σ])[u[σ]/x]`
  @0 substETop-comm : (σ : ESubst α β) (u : ETerm α) (b : ETerm (α ▸ x))
                 → substETerm σ (substETop u b) ≡ substETop (substETerm σ u) (substETerm (liftBindESubst σ) b)
  substETop-comm {x = x} σ u b =
    trans (substETerm-comp σ (ESCons {x = x} (ESWk subRefl) u) b)
          (trans (substETerm-ext agree b)
                 (sym (substETerm-comp (ESCons {x = x} (ESWk subRefl) (substETerm σ u)) (liftBindESubst {x = x} σ) b)))
    where
      @0 agree : compESubst σ (ESCons {x = x} (ESWk subRefl) u)
              ≈ES compESubst (ESCons {x = x} (ESWk subRefl) (substETerm σ u)) (liftBindESubst {x = x} σ)
      agree z (Zero  ⟨ IsZero refl ⟩) = refl
      agree z (Suc n ⟨ IsSuc k ⟩) =
        trans (lookupESubst-cons-there (compESub σ subRefl) (substETerm σ u) z (n ⟨ k ⟩))
              (trans (lookup-compESub σ subRefl z (n ⟨ k ⟩))
                     (trans (cong (lookupESubst σ z) (coerce-subRefl (n ⟨ k ⟩)))
                            (sym (trans (lookup-compESubst (ESCons {x = x} (ESWk subRefl) (substETerm σ u)) (liftBindESubst {x = x} σ) z (inThere (n ⟨ k ⟩)))
                                        (trans (cong (substETerm (ESCons {x = x} (ESWk subRefl) (substETerm σ u)))
                                                     (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ x ⟩ inHere)) z (n ⟨ k ⟩))
                                                            (lookupESubst-weaken (subBindDrop subRefl) σ z (n ⟨ k ⟩))))
                                               (trans (substETerm-weaken (ESCons {x = x} (ESWk subRefl) (substETerm σ u)) (subBindDrop subRefl) (lookupESubst σ z (n ⟨ k ⟩)))
                                                      (trans (substETerm-ext (λ w j →
                                                               trans (lookup-compESub (ESCons {x = x} (ESWk subRefl) (substETerm σ u)) (subBindDrop subRefl) w j)
                                                                     (trans (cong (lookupESubst (ESCons {x = x} (ESWk subRefl) (substETerm σ u)) w) (coerce-subBindDrop-subRefl j))
                                                                            (lookupESubst-cons-there (ESWk subRefl) (substETerm σ u) w j)))
                                                                             (lookupESubst σ z (n ⟨ k ⟩)))
                                                             (substETerm-id (lookupESubst σ z (n ⟨ k ⟩))))))))))

  ---------------------------------------------------------------------------------------------------
                   {- Part 2: Dead-Variable Substitution Invariance (`isVarUsedE`) -}
  ---------------------------------------------------------------------------------------------------

  -- Substitutions `σ₁, σ₂` agree everywhere except possibly at de Bruijn index `k`.
  @0 AgreeExcept : Index → ESubst α β → ESubst α β → Set
  AgreeExcept {α = α} k σ₁ σ₂ = ∀ (@0 z : Name) (p : z ∈ α) → (value p ≡ k → ⊥) → lookupESubst σ₁ z p ≡ lookupESubst σ₂ z p

  @0 agreeExcept-liftBind : ∀ {k} {σ₁ σ₂ : ESubst α β}
                       → AgreeExcept k σ₁ σ₂
                       → AgreeExcept (Suc k) (liftBindESubst {x = y} σ₁) (liftBindESubst {x = y} σ₂)
  agreeExcept-liftBind _ z (Zero ⟨ IsZero refl ⟩) _ = refl
  agreeExcept-liftBind {y = y} {σ₁ = σ₁} {σ₂ = σ₂} h z (Suc n ⟨ IsSuc p ⟩) neq =
    trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₁) (EVar (⟨ y ⟩ inHere)) z (n ⟨ p ⟩))
          (trans (lookupESubst-weaken (subBindDrop subRefl) σ₁ z (n ⟨ p ⟩))
                 (trans (cong (weakenETerm (subBindDrop subRefl)) (h z (n ⟨ p ⟩) (λ eq → neq (cong Suc eq))))
                        (trans (sym (lookupESubst-weaken (subBindDrop subRefl) σ₂ z (n ⟨ p ⟩)))
                               (sym (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₂) (EVar (⟨ y ⟩ inHere)) z (n ⟨ p ⟩))))))


  @0 agreeExcept-extKeep : (r : Singleton rβ) {k : Index} {σ₁ σ₂ : ESubst α β}
                      → AgreeExcept k σ₁ σ₂
                      → AgreeExcept (addIdx (rScopeLenIdx r) k) (extESubstKeep r σ₁) (extESubstKeep r σ₂)
  agreeExcept-extKeep ([] ⟨ refl ⟩) h = h
  agreeExcept-extKeep ((Erased y ∷ s) ⟨ refl ⟩) {k} {σ₁} {σ₂} h =
    subst0 (λ idx → AgreeExcept idx (extESubstKeep (s ⟨ refl ⟩) (liftBindESubst {x = y} σ₁))
                                    (extESubstKeep (s ⟨ refl ⟩) (liftBindESubst {x = y} σ₂)))
           (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) k)
           (agreeExcept-extKeep (s ⟨ refl ⟩) (agreeExcept-liftBind {σ₁ = σ₁} {σ₂ = σ₂} h))
    where
      @0 addIdx-suc : (m n : Index) → addIdx m (Suc n) ≡ Suc (addIdx m n)
      addIdx-suc Zero    _ = refl
      addIdx-suc (Suc m) n = cong Suc (addIdx-suc m n)

  -- | Theorem 2.1: If `isVarUsedE k t ≡ False`, substituting different terms at `k` produces the EXACT same result!
  @0 isVarUsedE-irrel         : ∀ {k} {σ₁ σ₂ : ESubst α β} → AgreeExcept k σ₁ σ₂ → (t : ETerm α) → isVarUsedE k t ≡ False → substETerm σ₁ t ≡ substETerm σ₂ t
  @0 isVarUsedEList-irrel     : ∀ {k} {σ₁ σ₂ : ESubst α β} → AgreeExcept k σ₁ σ₂ → (ts : List (ETerm α)) → isVarUsedEList k ts ≡ False → substETermList σ₁ ts ≡ substETermList σ₂ ts
  @0 isVarUsedEBranch-irrel   : ∀ {k} {σ₁ σ₂ : ESubst α β} → AgreeExcept k σ₁ σ₂ → (b : EBranch α {d = d} c) → isVarUsedEBranch k b ≡ False → substEBranch σ₁ b ≡ substEBranch σ₂ b
  @0 isVarUsedEBranches-irrel : ∀ {k} {σ₁ σ₂ : ESubst α β} → AgreeExcept k σ₁ σ₂ → (bs : EBranches α d cs) → isVarUsedEBranches k bs ≡ False → substEBranches σ₁ bs ≡ substEBranches σ₂ bs

  isVarUsedE-irrel _ EBox             _  = refl
  isVarUsedE-irrel h (EVar (⟨ y ⟩ p)) eq = h y p (eqIdx-false-neq eq)
  isVarUsedE-irrel _ (EDef _)         _  = refl
  isVarUsedE-irrel h (ECon d c us)    eq = cong (ECon d c) (isVarUsedEList-irrel h us eq)
  isVarUsedE-irrel h (ERecCon rn us)  eq = cong (ERecCon rn) (isVarUsedEList-irrel h us eq)
  isVarUsedE-irrel {σ₁ = σ₁} {σ₂ = σ₂} h (ELam y b) eq = cong (ELam y) (isVarUsedE-irrel (agreeExcept-liftBind {σ₁ = σ₁} {σ₂ = σ₂} h) b eq)
  isVarUsedE-irrel h (EApp u v)       eq = cong₂ EApp (isVarUsedE-irrel h u (||-false-l eq)) (isVarUsedE-irrel h v (||-false-r eq))
  isVarUsedE-irrel h (EProj rn u f)   eq = cong (λ u' → EProj rn u' f) (isVarUsedE-irrel h u eq)
  isVarUsedE-irrel h (ECase d u bs)   eq = cong₂ (ECase d) (isVarUsedE-irrel h u (||-false-l eq)) (isVarUsedEBranches-irrel h bs (||-false-r eq))
  isVarUsedE-irrel _ (ELit _)         _  = refl
  isVarUsedE-irrel {σ₁ = σ₁} {σ₂ = σ₂} h (ELet y u v) eq = cong₂ (ELet y) (isVarUsedE-irrel h u (||-false-l eq)) (isVarUsedE-irrel (agreeExcept-liftBind {σ₁ = σ₁} {σ₂ = σ₂} h) v (||-false-r eq))

  isVarUsedEList-irrel _ []       _  = refl
  isVarUsedEList-irrel h (u ∷ us) eq = cong₂ _∷_ (isVarUsedE-irrel h u (||-false-l eq)) (isVarUsedEList-irrel h us (||-false-r eq))

  isVarUsedEBranch-irrel h (EBBranch rc r b) eq = cong (EBBranch rc r) (isVarUsedE-irrel (agreeExcept-extKeep r h) b eq)
  isVarUsedEBranch-irrel _ (EBAbsurd _ _)    _  = refl

  isVarUsedEBranches-irrel _ EBsNil         _  = refl
  isVarUsedEBranches-irrel h (EBsCons b bs) eq = cong₂ EBsCons (isVarUsedEBranch-irrel h b (||-false-l eq)) (isVarUsedEBranches-irrel h bs (||-false-r eq))

  -- | Corollary 2.2: Dead-Let & Dead-Binder Soundness!
  --   If `isVarUsedE Zero v ≡ False`, then `substETop u v ≡ substETop w v` for ANY `u, w`!
  @0 deadLet-substETop : (u w : ETerm α) (v : ETerm (α ▸ x)) → isVarUsedE Zero v ≡ False → substETop u v ≡ substETop w v
  deadLet-substETop {x = x} u w v unused = isVarUsedE-irrel agree v unused
    where
      @0 agree : AgreeExcept Zero (ESCons {x = x} (ESWk subRefl) u) (ESCons {x = x} (ESWk subRefl) w)
      agree _ (Zero  ⟨ IsZero _ ⟩) neq = ⊥-elim (neq refl)
      agree z (Suc n ⟨ IsSuc p ⟩)  _   =
        trans (lookupESubst-cons-there (ESWk subRefl) u z (n ⟨ p ⟩))
              (sym (lookupESubst-cons-there (ESWk subRefl) w z (n ⟨ p ⟩)))

  -- | Lemma 2.3: Weakening & substitution preserve unused-variable facts (needed for `ORLetDead`!).
  @0 AvoidsIdx : Index → α ⊆ β → Set
  AvoidsIdx {α = α} k p = ∀ (@0 z : Name) (j : z ∈ α) → (value (coerce p j) ≡ k → ⊥)

  @0 avoidsIdx-drop : AvoidsIdx Zero (subBindDrop {α = α} {y = y} subRefl)
  avoidsIdx-drop {y = y} z j eq with trans (sym (cong value (coerce-subBindDrop-subRefl {y = y} j))) eq
  ... | ()

  @0 avoidsIdx-keep : ∀ {k} {p : α ⊆ β} → AvoidsIdx k p → AvoidsIdx (Suc k) (subBindKeep {y = y} p)
  avoidsIdx-keep _ _ (Zero  ⟨ IsZero refl ⟩) ()
  avoidsIdx-keep h z (Suc n ⟨ IsSuc j ⟩) eq = h z (n ⟨ j ⟩) (suc-inj eq)
    where
      @0 suc-inj : ∀ {m n : Index} → Suc m ≡ Suc n → m ≡ n
      suc-inj refl = refl

  @0 avoidsIdx-extKeep : (r : Singleton rβ) {k : Index} {p : α ⊆ β} → AvoidsIdx k p
                       → AvoidsIdx (addIdx (rScopeLenIdx r) k) (subExtScopeKeep r p)
  avoidsIdx-extKeep ([] ⟨ refl ⟩) h = h
  avoidsIdx-extKeep ((Erased y ∷ s) ⟨ refl ⟩) {k} {p} h =
    subst0 (λ idx → AvoidsIdx idx (subExtScopeKeep (s ⟨ refl ⟩) (subBindKeep {y = y} p)))
           (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) k)
           (avoidsIdx-extKeep (s ⟨ refl ⟩) (avoidsIdx-keep h))
    where
      @0 addIdx-suc : (m n : Index) → addIdx m (Suc n) ≡ Suc (addIdx m n)
      addIdx-suc Zero    _ = refl
      addIdx-suc (Suc m) n = cong Suc (addIdx-suc m n)

  @0 eqIdx-neq-false : ∀ {m n : Index} → (m ≡ n → ⊥) → eqIdx m n ≡ False
  eqIdx-neq-false {Zero}  {Zero}  neq = ⊥-elim (neq refl)
  eqIdx-neq-false {Zero}  {Suc _} _   = refl
  eqIdx-neq-false {Suc _} {Zero}  _   = refl
  eqIdx-neq-false {Suc m} {Suc n} neq = eqIdx-neq-false (λ eq → neq (cong Suc eq))

  @0 isVarUsedE-weaken-avoid     : ∀ {k} {p : α ⊆ β} → AvoidsIdx k p → (t : ETerm α) → isVarUsedE k (weakenETerm p t) ≡ False
  @0 isVarUsedEList-weaken-avoid : ∀ {k} {p : α ⊆ β} → AvoidsIdx k p → (ts : List (ETerm α)) → isVarUsedEList k (weakenETermList p ts) ≡ False
  @0 isVarUsedEBr-weaken-avoid   : ∀ {k} {p : α ⊆ β} → AvoidsIdx k p → (b : EBranch α {d = d} c) → isVarUsedEBranch k (weakenEBranch p b) ≡ False
  @0 isVarUsedEBrs-weaken-avoid  : ∀ {k} {p : α ⊆ β} → AvoidsIdx k p → (bs : EBranches α d cs) → isVarUsedEBranches k (weakenEBranches p bs) ≡ False

  isVarUsedE-weaken-avoid _ EBox             = refl
  isVarUsedE-weaken-avoid h (EVar (⟨ z ⟩ j)) = eqIdx-neq-false (h z j)
  isVarUsedE-weaken-avoid _ (EDef _)         = refl
  isVarUsedE-weaken-avoid h (ECon _ _ us)    = isVarUsedEList-weaken-avoid h us
  isVarUsedE-weaken-avoid h (ERecCon _ us)   = isVarUsedEList-weaken-avoid h us
  isVarUsedE-weaken-avoid h (ELam _ b)       = isVarUsedE-weaken-avoid (avoidsIdx-keep h) b
  isVarUsedE-weaken-avoid h (EApp u v)       = cong₂ _||_ (isVarUsedE-weaken-avoid h u) (isVarUsedE-weaken-avoid h v)
  isVarUsedE-weaken-avoid h (EProj _ u _)    = isVarUsedE-weaken-avoid h u
  isVarUsedE-weaken-avoid h (ECase _ u bs)   = cong₂ _||_ (isVarUsedE-weaken-avoid h u) (isVarUsedEBrs-weaken-avoid h bs)
  isVarUsedE-weaken-avoid _ (ELit _)         = refl
  isVarUsedE-weaken-avoid h (ELet _ u v)     = cong₂ _||_ (isVarUsedE-weaken-avoid h u) (isVarUsedE-weaken-avoid (avoidsIdx-keep h) v)

  isVarUsedEList-weaken-avoid _ []       = refl
  isVarUsedEList-weaken-avoid h (u ∷ us) = cong₂ _||_ (isVarUsedE-weaken-avoid h u) (isVarUsedEList-weaken-avoid h us)

  isVarUsedEBr-weaken-avoid h (EBBranch _ r b) = isVarUsedE-weaken-avoid (avoidsIdx-extKeep r h) b
  isVarUsedEBr-weaken-avoid _ (EBAbsurd _ _)   = refl

  isVarUsedEBrs-weaken-avoid _ EBsNil         = refl
  isVarUsedEBrs-weaken-avoid h (EBsCons b bs) = cong₂ _||_ (isVarUsedEBr-weaken-avoid h b) (isVarUsedEBrs-weaken-avoid h bs)

  -- Substitution `σ` preserves unusedness of index `k` whenever every variable `j ≢ k` maps to a term not using `k`.
  @0 PresUnused : Index → ESubst α β → Set
  PresUnused {α = α} k σ = ∀ (@0 z : Name) (j : z ∈ α) → (value j ≡ k → ⊥) → isVarUsedE k (lookupESubst σ z j) ≡ False

  @0 presUnused-liftBind-zero : (σ : ESubst α β) → PresUnused Zero (liftBindESubst {x = y} σ)
  presUnused-liftBind-zero _ _ (Zero  ⟨ IsZero refl ⟩) neq = ⊥-elim (neq refl)
  presUnused-liftBind-zero {y = y} σ z (Suc n ⟨ IsSuc j ⟩) _ =
    trans (cong (isVarUsedE Zero)
                (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ y ⟩ inHere)) z (n ⟨ j ⟩))
                       (lookupESubst-weaken (subBindDrop subRefl) σ z (n ⟨ j ⟩))))
          (isVarUsedE-weaken-avoid (avoidsIdx-drop {y = y}) (lookupESubst σ z (n ⟨ j ⟩)))

  @0 presUnused-liftBind : ∀ {k} {σ : ESubst α β} → PresUnused k σ → PresUnused (Suc k) (liftBindESubst {x = y} σ)
  presUnused-liftBind _ _ (Zero  ⟨ IsZero refl ⟩) _ = refl
  presUnused-liftBind {y = y} {k = k} {σ = σ} h z (Suc n ⟨ IsSuc j ⟩) neq =
    trans (cong (isVarUsedE (Suc k))
                (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ y ⟩ inHere)) z (n ⟨ j ⟩))
                       (lookupESubst-weaken (subBindDrop subRefl) σ z (n ⟨ j ⟩))))
          (isVarUsedE-weaken-drop-suc k (lookupESubst σ z (n ⟨ j ⟩)) (h z (n ⟨ j ⟩) (λ eq → neq (cong Suc eq))))
    where
      @0 isVarUsedE-weaken-shift     : ∀ {@0 α β} (p : α ⊆ β) (f : Index → Index) → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                                     → (k : Index) → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                                     → (t : ETerm α) → isVarUsedE (f k) (weakenETerm p t) ≡ isVarUsedE k t
      @0 isVarUsedEList-weaken-shift : ∀ {@0 α β} (p : α ⊆ β) (f : Index → Index) → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                                     → (k : Index) → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                                     → (ts : List (ETerm α)) → isVarUsedEList (f k) (weakenETermList p ts) ≡ isVarUsedEList k ts
      @0 isVarUsedEBr-weaken-shift   : ∀ {@0 α β} (p : α ⊆ β) (f : Index → Index) → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                                     → (k : Index) → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                                     → (b : EBranch α {d = d} c) → isVarUsedEBranch (f k) (weakenEBranch p b) ≡ isVarUsedEBranch k b
      @0 isVarUsedEBrs-weaken-shift  : ∀ {@0 α β} (p : α ⊆ β) (f : Index → Index) → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                                     → (k : Index) → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                                     → (bs : EBranches α d cs) → isVarUsedEBranches (f k) (weakenEBranches p bs) ≡ isVarUsedEBranches k bs

      @0 liftIdxFn : (Index → Index) → Index → Index
      liftIdxFn _ Zero    = Zero
      liftIdxFn f (Suc m) = Suc (f m)

      @0 suc-shift : ∀ {@0 α β : Scope Name} {@0 y' : Name} {p : α ⊆ β} {f : Index → Index}
                   → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                   → ∀ {@0 w} (i : w ∈ (α ▸ y')) → value (coerce (subBindKeep {y = y'} p) i) ≡ liftIdxFn f (value i)
      suc-shift _ (Zero  ⟨ IsZero refl ⟩) = refl
      suc-shift g (Suc n ⟨ IsSuc i ⟩)     = cong Suc (g (n ⟨ i ⟩))

      @0 suc-eq : ∀ (f : Index → Index) {k : Index} → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                → ∀ m → eqIdx (liftIdxFn f m) (Suc (f k)) ≡ eqIdx m (Suc k)
      suc-eq _ _ Zero    = refl
      suc-eq _ e (Suc m) = e m

      @0 ext-shift : ∀ {@0 α β : Scope Name} {@0 rγ : RScope Name} (r : Singleton rγ) (p : α ⊆ β) (f : Index → Index)
                   → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                   → (k : Index) → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                   → (b : ETerm (α ◂▸ rγ))
                   → isVarUsedE (addIdx (rScopeLenIdx r) (f k)) (weakenETerm (subExtScopeKeep r p) b) ≡ isVarUsedE (addIdx (rScopeLenIdx r) k) b
      ext-shift ([] ⟨ refl ⟩) p f g k e b = isVarUsedE-weaken-shift p f g k e b
      ext-shift ((Erased y' ∷ s) ⟨ refl ⟩) p f g k e b =
        trans (cong (λ idx → isVarUsedE idx (weakenETerm (subExtScopeKeep (s ⟨ refl ⟩) (subBindKeep {y = y'} p)) b)) (sym (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) (f k))))
              (trans (ext-shift (s ⟨ refl ⟩) (subBindKeep {y = y'} p) (liftIdxFn f) (suc-shift {y' = y'} g) (Suc k) (suc-eq f e) b)
                     (cong (λ idx → isVarUsedE idx b) (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) k)))
        where
          @0 addIdx-suc : (m n : Index) → addIdx m (Suc n) ≡ Suc (addIdx m n)
          addIdx-suc Zero    _ = refl
          addIdx-suc (Suc m) n = cong Suc (addIdx-suc m n)

      isVarUsedE-weaken-shift _ _ _ _ _ EBox             = refl
      isVarUsedE-weaken-shift _ f g k e (EVar (⟨ _ ⟩ i)) = trans (cong (λ idx → eqIdx idx (f k)) (g i)) (e (value i))
      isVarUsedE-weaken-shift _ _ _ _ _ (EDef _)         = refl
      isVarUsedE-weaken-shift p f g k e (ECon _ _ us)    = isVarUsedEList-weaken-shift p f g k e us
      isVarUsedE-weaken-shift p f g k e (ERecCon _ us)   = isVarUsedEList-weaken-shift p f g k e us
      isVarUsedE-weaken-shift p f g k e (ELam y' b)      = isVarUsedE-weaken-shift (subBindKeep {y = y'} p) (liftIdxFn f) (suc-shift {y' = y'} g) (Suc k) (suc-eq f e) b
      isVarUsedE-weaken-shift p f g k e (EApp u v)       = cong₂ _||_ (isVarUsedE-weaken-shift p f g k e u) (isVarUsedE-weaken-shift p f g k e v)
      isVarUsedE-weaken-shift p f g k e (EProj _ u _)    = isVarUsedE-weaken-shift p f g k e u
      isVarUsedE-weaken-shift p f g k e (ECase _ u bs)   = cong₂ _||_ (isVarUsedE-weaken-shift p f g k e u) (isVarUsedEBrs-weaken-shift p f g k e bs)
      isVarUsedE-weaken-shift _ _ _ _ _ (ELit _)         = refl
      isVarUsedE-weaken-shift p f g k e (ELet y' u v)    = cong₂ _||_ (isVarUsedE-weaken-shift p f g k e u) (isVarUsedE-weaken-shift (subBindKeep {y = y'} p) (liftIdxFn f) (suc-shift {y' = y'} g) (Suc k) (suc-eq f e) v)

      isVarUsedEList-weaken-shift _ _ _ _ _ []       = refl
      isVarUsedEList-weaken-shift p f g k e (u ∷ us) = cong₂ _||_ (isVarUsedE-weaken-shift p f g k e u) (isVarUsedEList-weaken-shift p f g k e us)

      isVarUsedEBr-weaken-shift p f g k e (EBBranch _ r b) = ext-shift r p f g k e b
      isVarUsedEBr-weaken-shift _ _ _ _ _ (EBAbsurd _ _)   = refl

      isVarUsedEBrs-weaken-shift _ _ _ _ _ EBsNil         = refl
      isVarUsedEBrs-weaken-shift p f g k e (EBsCons b bs) = cong₂ _||_ (isVarUsedEBr-weaken-shift p f g k e b) (isVarUsedEBrs-weaken-shift p f g k e bs)

      @0 isVarUsedE-weaken-drop-suc : ∀ {@0 α : Scope Name} {@0 y' : Name} (k : Index) (w : ETerm α) → isVarUsedE k w ≡ False
                                    → isVarUsedE (Suc k) (weakenETerm (subBindDrop {y = y'} subRefl) w) ≡ False
      isVarUsedE-weaken-drop-suc {y' = y'} k w eq =
        trans (isVarUsedE-weaken-shift (subBindDrop {y = y'} subRefl) Suc (λ i → cong value (coerce-subBindDrop-subRefl {y = y'} i)) k (λ _ → refl) w) eq

  @0 presUnused-extKeep : (r : Singleton rβ) {k : Index} {σ : ESubst α β}
                        → PresUnused k σ → PresUnused (addIdx (rScopeLenIdx r) k) (extESubstKeep r σ)
  presUnused-extKeep ([] ⟨ refl ⟩) h = h
  presUnused-extKeep ((Erased y ∷ s) ⟨ refl ⟩) {k} {σ} h =
    subst0 (λ idx → PresUnused idx (extESubstKeep (s ⟨ refl ⟩) (liftBindESubst {x = y} σ)))
           (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) k)
           (presUnused-extKeep (s ⟨ refl ⟩) (presUnused-liftBind {σ = σ} h))
    where
      @0 addIdx-suc : (m n : Index) → addIdx m (Suc n) ≡ Suc (addIdx m n)
      addIdx-suc Zero    _ = refl
      addIdx-suc (Suc m) n = cong Suc (addIdx-suc m n)

  @0 isVarUsedE-subst-unused     : ∀ {k} {σ : ESubst α β} → PresUnused k σ → (t : ETerm α) → isVarUsedE k t ≡ False → isVarUsedE k (substETerm σ t) ≡ False
  @0 isVarUsedEList-subst-unused : ∀ {k} {σ : ESubst α β} → PresUnused k σ → (ts : List (ETerm α)) → isVarUsedEList k ts ≡ False → isVarUsedEList k (substETermList σ ts) ≡ False
  @0 isVarUsedEBr-subst-unused   : ∀ {k} {σ : ESubst α β} → PresUnused k σ → (b : EBranch α {d = d} c) → isVarUsedEBranch k b ≡ False → isVarUsedEBranch k (substEBranch σ b) ≡ False
  @0 isVarUsedEBrs-subst-unused  : ∀ {k} {σ : ESubst α β} → PresUnused k σ → (bs : EBranches α d cs) → isVarUsedEBranches k bs ≡ False → isVarUsedEBranches k (substEBranches σ bs) ≡ False

  isVarUsedE-subst-unused _ EBox             _  = refl
  isVarUsedE-subst-unused h (EVar (⟨ z ⟩ j)) eq = h z j (eqIdx-false-neq eq)
  isVarUsedE-subst-unused _ (EDef _)         _  = refl
  isVarUsedE-subst-unused h (ECon _ _ us)    eq = isVarUsedEList-subst-unused h us eq
  isVarUsedE-subst-unused h (ERecCon _ us)   eq = isVarUsedEList-subst-unused h us eq
  isVarUsedE-subst-unused {σ = σ} h (ELam _ b) eq = isVarUsedE-subst-unused (presUnused-liftBind {σ = σ} h) b eq
  isVarUsedE-subst-unused h (EApp u v)       eq = cong₂ _||_ (isVarUsedE-subst-unused h u (||-false-l eq)) (isVarUsedE-subst-unused h v (||-false-r eq))
  isVarUsedE-subst-unused h (EProj _ u _)    eq = isVarUsedE-subst-unused h u eq
  isVarUsedE-subst-unused h (ECase _ u bs)   eq = cong₂ _||_ (isVarUsedE-subst-unused h u (||-false-l eq)) (isVarUsedEBrs-subst-unused h bs (||-false-r eq))
  isVarUsedE-subst-unused _ (ELit _)         _  = refl
  isVarUsedE-subst-unused {σ = σ} h (ELet _ u v) eq = cong₂ _||_ (isVarUsedE-subst-unused h u (||-false-l eq)) (isVarUsedE-subst-unused (presUnused-liftBind {σ = σ} h) v (||-false-r eq))

  isVarUsedEList-subst-unused _ []       _  = refl
  isVarUsedEList-subst-unused h (u ∷ us) eq = cong₂ _||_ (isVarUsedE-subst-unused h u (||-false-l eq)) (isVarUsedEList-subst-unused h us (||-false-r eq))

  isVarUsedEBr-subst-unused {σ = σ} h (EBBranch _ r b) eq = isVarUsedE-subst-unused (presUnused-extKeep r {σ = σ} h) b eq
  isVarUsedEBr-subst-unused _ (EBAbsurd _ _)           _  = refl

  isVarUsedEBrs-subst-unused _ EBsNil         _  = refl
  isVarUsedEBrs-subst-unused h (EBsCons b bs) eq = cong₂ _||_ (isVarUsedEBr-subst-unused h b (||-false-l eq)) (isVarUsedEBrs-subst-unused h bs (||-false-r eq))

  @0 isVarUsedE-liftBind-zero : (σ : ESubst α β) (v : ETerm (α ▸ x)) → isVarUsedE Zero v ≡ False
                              → isVarUsedE Zero (substETerm (liftBindESubst {x = x} σ) v) ≡ False
  isVarUsedE-liftBind-zero σ v = isVarUsedE-subst-unused (presUnused-liftBind-zero σ) v

  @0 substESNil-eq-substETop : (u : ETerm mempty) (b : ETerm (mempty ▸ x))
                             → substETerm (ESCons {x = x} ESNil u) b ≡ substETop u b
  substESNil-eq-substETop {x = x} u b = substETerm-ext agree b
    where
      @0 agree : ESCons {x = x} ESNil u ≈ES ESCons {x = x} (ESWk subRefl) u
      agree _ (Zero  ⟨ IsZero refl ⟩) = refl
      agree _ (Suc _ ⟨ IsSuc () ⟩)

---------------------------------------------------------------------------------------------------
      {- Part 3: Declarative Big-Step Semantics `EvalE`, Determinism & `evalEWhnf` Soundness -}
---------------------------------------------------------------------------------------------------

-- | Declarative fuel-free lazy WHNF big-step semantics for closed `λ□` terms (`ETerm mempty`),
--   including MetaRocq's exact `EBox` absorption laws (`□ v ↦ □`, `□ .f ↦ □`, `case □ ↦ □`).
data EvalE (esig : ESignature) : ETerm mempty → ETerm mempty → Set where
  EvBox    : EvalE esig EBox EBox
  EvCon    : ∀ {d c us} → EvalE esig (ECon d c us) (ECon d c us)
  EvRecCon : ∀ {rn us} → EvalE esig (ERecCon rn us) (ERecCon rn us)
  EvLam    : ∀ {@0 y b} → EvalE esig (ELam y b) (ELam y b)
  EvLit    : ∀ {lit} → EvalE esig (ELit lit) (ELit lit)
  EvDefSome : ∀ {f body v}
            → esig f ≡ Just body
            → EvalE esig body v
            → EvalE esig (EDef f) v
  EvDefNone : ∀ {f}
            → esig f ≡ Nothing
            → EvalE esig (EDef f) (EDef f)
  EvLet     : ∀ {@0 y} {u : ETerm mempty} {b : ETerm (mempty ▸ y)} {v}
            → EvalE esig (substETop u b) v
            → EvalE esig (ELet y u b) v
  EvAppBox  : ∀ {u arg}
            → EvalE esig u EBox
            → EvalE esig (EApp u arg) EBox
  EvAppBeta : ∀ {@0 y} {u arg : ETerm mempty} {b : ETerm (mempty ▸ y)} {v}
            → EvalE esig u (ELam y b)
            → EvalE esig (substETop arg b) v
            → EvalE esig (EApp u arg) v
  EvAppNeut : ∀ {u u' arg}
            → EvalE esig u u'
            → (u' ≡ EBox → ⊥)
            → (∀ {@0 y} {b} → u' ≡ ELam y b → ⊥)
            → EvalE esig (EApp u arg) (EApp u' arg)
  EvProjBox : ∀ {rn u f}
            → EvalE esig u EBox
            → EvalE esig (EProj rn u f) EBox
  EvProjRec : ∀ {rn u fs f fld v}
            → EvalE esig u (ERecCon rn fs)
            → lookupEListIdx fs f ≡ Just fld
            → EvalE esig fld v
            → EvalE esig (EProj rn u f) v
  EvProjNeut : ∀ {rn u u' f}
             → EvalE esig u u'
             → (u' ≡ EBox → ⊥)
             → (∀ {rn' fs} → u' ≡ ERecCon rn' fs → ⊥)
             → EvalE esig (EProj rn u f) (EProj rn u' f)
  EvCaseBox  : ∀ {d u bs}
             → EvalE esig u EBox
             → EvalE esig (ECase d u bs) EBox
  EvCaseBranch : ∀ {d c} {@0 rF : RScope Name} {u args bs r body σ v}
               → EvalE esig u (ECon d c args)
               → lookupEBranch c bs ≡ Just (EBBranch {rF = rF} (sing c) r body)
               → extESubstList r ESNil args ≡ Just σ
               → EvalE esig (substETerm σ body) v
               → EvalE esig (ECase d u bs) v
  EvCaseAbsurd : ∀ {d c u args bs r}
               → EvalE esig u (ECon d c args)
               → lookupEBranch c bs ≡ Just (EBAbsurd (sing c) r)
               → EvalE esig (ECase d u bs) EBox
  EvCaseNeut   : ∀ {d u u' bs}
               → EvalE esig u u'
               → (u' ≡ EBox → ⊥)
               → (∀ {d' c args} → u' ≡ ECon d' c args → ⊥)
               → EvalE esig (ECase d u bs) (ECase d u' bs)

opaque
  unfolding RScope

  @0 just-inj : ∀ {A : Set} {a b : A} → Just a ≡ Just b → a ≡ b
  just-inj refl = refl

  -- | Theorem 3.1: Determinism of `λ□` WHNF evaluation!
  @0 EvalE-det : ∀ {esig t v₁ v₂} → EvalE esig t v₁ → EvalE esig t v₂ → v₁ ≡ v₂
  EvalE-det EvBox    EvBox    = refl
  EvalE-det EvCon    EvCon    = refl
  EvalE-det EvRecCon EvRecCon = refl
  EvalE-det EvLam    EvLam    = refl
  EvalE-det EvLit    EvLit    = refl
  EvalE-det (EvDefSome e1 d1) (EvDefSome e2 d2) with just-inj (trans (sym e1) e2)
  ... | refl = EvalE-det d1 d2
  EvalE-det (EvDefSome e1 _) (EvDefNone e2) with trans (sym e1) e2
  ... | ()
  EvalE-det (EvDefNone e1) (EvDefSome e2 _) with trans (sym e1) e2
  ... | ()
  EvalE-det (EvDefNone _) (EvDefNone _) = refl
  EvalE-det (EvLet d1) (EvLet d2) = EvalE-det d1 d2
  EvalE-det (EvAppBox _) (EvAppBox _) = refl
  EvalE-det (EvAppBox d1) (EvAppBeta d2 _) with EvalE-det d1 d2
  ... | ()
  EvalE-det (EvAppBox d1) (EvAppNeut d2 nb _) = ⊥-elim (nb (sym (EvalE-det d1 d2)))
  EvalE-det (EvAppBeta d1 _) (EvAppBox d2) with EvalE-det d1 d2
  ... | ()
  EvalE-det (EvAppBeta d1 b1) (EvAppBeta d2 b2) with EvalE-det d1 d2
  ... | refl = EvalE-det b1 b2
  EvalE-det (EvAppBeta d1 _) (EvAppNeut d2 _ nl) = ⊥-elim (nl (sym (EvalE-det d1 d2)))
  EvalE-det (EvAppNeut d1 nb _) (EvAppBox d2) = ⊥-elim (nb (EvalE-det d1 d2))
  EvalE-det (EvAppNeut d1 _ nl) (EvAppBeta d2 _) = ⊥-elim (nl (EvalE-det d1 d2))
  EvalE-det (EvAppNeut d1 _ _) (EvAppNeut d2 _ _) = cong (λ u' → EApp u' _) (EvalE-det d1 d2)
  EvalE-det (EvProjBox _) (EvProjBox _) = refl
  EvalE-det (EvProjBox d1) (EvProjRec d2 _ _) with EvalE-det d1 d2
  ... | ()
  EvalE-det (EvProjBox d1) (EvProjNeut d2 nb _) = ⊥-elim (nb (sym (EvalE-det d1 d2)))
  EvalE-det (EvProjRec d1 _ _) (EvProjBox d2) with EvalE-det d1 d2
  ... | ()
  EvalE-det (EvProjRec d1 l1 v1) (EvProjRec d2 l2 v2) with EvalE-det d1 d2
  ... | refl with just-inj (trans (sym l1) l2)
  ...   | refl = EvalE-det v1 v2
  EvalE-det (EvProjRec d1 _ _) (EvProjNeut d2 _ nr) = ⊥-elim (nr (sym (EvalE-det d1 d2)))
  EvalE-det (EvProjNeut d1 nb _) (EvProjBox d2) = ⊥-elim (nb (EvalE-det d1 d2))
  EvalE-det (EvProjNeut d1 _ nr) (EvProjRec d2 _ _) = ⊥-elim (nr (EvalE-det d1 d2))
  EvalE-det (EvProjNeut d1 _ _) (EvProjNeut d2 _ _) = cong (λ u' → EProj _ u' _) (EvalE-det d1 d2)
  EvalE-det (EvCaseBox _) (EvCaseBox _) = refl
  EvalE-det (EvCaseBox d1) (EvCaseBranch d2 _ _ _) with EvalE-det d1 d2
  ... | ()
  EvalE-det (EvCaseBox d1) (EvCaseAbsurd d2 _) with EvalE-det d1 d2
  ... | ()
  EvalE-det (EvCaseBox d1) (EvCaseNeut d2 nb _) = ⊥-elim (nb (sym (EvalE-det d1 d2)))
  EvalE-det (EvCaseBranch d1 _ _ _) (EvCaseBox d2) with EvalE-det d1 d2
  ... | ()
  EvalE-det (EvCaseBranch d1 lb1 ex1 ev1) (EvCaseBranch d2 lb2 ex2 ev2) with EvalE-det d1 d2
  ... | refl with just-inj (trans (sym lb1) lb2)
  ...   | refl with just-inj (trans (sym ex1) ex2)
  ...     | refl = EvalE-det ev1 ev2
  EvalE-det (EvCaseBranch d1 lb1 _ _) (EvCaseAbsurd d2 lb2) with EvalE-det d1 d2
  ... | refl with just-inj (trans (sym lb1) lb2)
  ...   | ()
  EvalE-det (EvCaseBranch d1 _ _ _) (EvCaseNeut d2 _ nc) = ⊥-elim (nc (sym (EvalE-det d1 d2)))
  EvalE-det (EvCaseAbsurd d1 _) (EvCaseBox d2) with EvalE-det d1 d2
  ... | ()
  EvalE-det (EvCaseAbsurd d1 lb1) (EvCaseBranch d2 lb2 _ _) with EvalE-det d1 d2
  ... | refl with just-inj (trans (sym lb1) lb2)
  ...   | ()
  EvalE-det (EvCaseAbsurd _ _) (EvCaseAbsurd _ _) = refl
  EvalE-det (EvCaseAbsurd d1 _) (EvCaseNeut d2 _ nc) = ⊥-elim (nc (sym (EvalE-det d1 d2)))
  EvalE-det (EvCaseNeut d1 nb _) (EvCaseBox d2) = ⊥-elim (nb (EvalE-det d1 d2))
  EvalE-det (EvCaseNeut d1 _ nc) (EvCaseBranch d2 _ _ _) = ⊥-elim (nc (EvalE-det d1 d2))
  EvalE-det (EvCaseNeut d1 _ nc) (EvCaseAbsurd d2 _) = ⊥-elim (nc (EvalE-det d1 d2))
  EvalE-det (EvCaseNeut d1 _ _) (EvCaseNeut d2 _ _) = cong (λ u' → ECase _ u' _) (EvalE-det d1 d2)

  -- | Theorem 3.2: Soundness of the executable fuel-indexed `evalEWhnf` evaluator!
  --   Whenever `evalEWhnf {{fl = fl}} esig t ≡ Just v`, `EvalE esig t v` holds!
  @0 evalEWhnf-sound : (fl : Fuel) (esig : ESignature) (t v : ETerm mempty)
                     → evalEWhnf {{fl = fl}} esig t ≡ Just v → EvalE esig t v
  evalEWhnf-sound None _ _ _ ()
  evalEWhnf-sound (More {{fl}}) _ EBox _ eq with just-inj eq
  ... | refl = EvBox
  evalEWhnf-sound (More {{fl}}) _ (EVar (⟨ _ ⟩ p)) _ _ = ⊥-elim (inEmptyToBot p)
  evalEWhnf-sound (More {{fl}}) _ (ECon _ _ _) _ eq with just-inj eq
  ... | refl = EvCon
  evalEWhnf-sound (More {{fl}}) _ (ERecCon _ _) _ eq with just-inj eq
  ... | refl = EvRecCon
  evalEWhnf-sound (More {{fl}}) _ (ELam _ _) _ eq with just-inj eq
  ... | refl = EvLam
  evalEWhnf-sound (More {{fl}}) _ (ELit _) _ eq with just-inj eq
  ... | refl = EvLit
  evalEWhnf-sound (More {{fl}}) esig (EDef f) v eq = go (esig f) refl eq
    where
      @0 go : (m : Maybe (ETerm mempty)) → esig f ≡ m → evalEDef {{fl = fl}} esig f m ≡ Just v → EvalE esig (EDef f) v
      go (Just body) ef eq' = EvDefSome ef (evalEWhnf-sound fl esig body v eq')
      go Nothing     ef eq' with just-inj eq'
      ... | refl = EvDefNone ef
  evalEWhnf-sound (More {{fl}}) esig (ELet y u b) v eq =
    EvLet (transport (λ t' → EvalE esig t' v) (substESNil-eq-substETop u b)
                     (evalEWhnf-sound fl esig (substETerm (ESCons {x = y} ESNil u) b) v eq))
  evalEWhnf-sound (More {{fl}}) esig (EApp u arg) v eq = go (evalEWhnf {{fl = fl}} esig u) refl eq
    where
      @0 go : (m : Maybe (ETerm mempty)) → evalEWhnf {{fl = fl}} esig u ≡ m → evalEApp {{fl = fl}} esig arg m ≡ Just v → EvalE esig (EApp u arg) v
      go Nothing _ ()
      go (Just EBox) eu eq' with just-inj eq'
      ... | refl = EvAppBox (evalEWhnf-sound fl esig u EBox eu)
      go (Just (ELam y b)) eu eq' =
        EvAppBeta (evalEWhnf-sound fl esig u (ELam y b) eu)
                  (transport (λ t' → EvalE esig t' v) (substESNil-eq-substETop arg b)
                             (evalEWhnf-sound fl esig (substETerm (ESCons {x = y} ESNil arg) b) v eq'))
      go (Just u'@(EVar _))      eu eq' with just-inj eq'
      ... | refl = EvAppNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(EDef _))      eu eq' with just-inj eq'
      ... | refl = EvAppNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ECon _ _ _))  eu eq' with just-inj eq'
      ... | refl = EvAppNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ERecCon _ _)) eu eq' with just-inj eq'
      ... | refl = EvAppNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(EApp _ _))    eu eq' with just-inj eq'
      ... | refl = EvAppNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(EProj _ _ _)) eu eq' with just-inj eq'
      ... | refl = EvAppNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ECase _ _ _)) eu eq' with just-inj eq'
      ... | refl = EvAppNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ELit _))      eu eq' with just-inj eq'
      ... | refl = EvAppNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ELet _ _ _))  eu eq' with just-inj eq'
      ... | refl = EvAppNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
  evalEWhnf-sound (More {{fl}}) esig (EProj rn u f) v eq = go (evalEWhnf {{fl = fl}} esig u) refl eq
    where
      @0 goFld : ∀ {fs} → EvalE esig u (ERecCon rn fs)
               → (m : Maybe (ETerm mempty)) → lookupEListIdx fs f ≡ m
               → evalEProjFld {{fl = fl}} esig m ≡ Just v
               → EvalE esig (EProj rn u f) v
      goFld _  Nothing    _  ()
      goFld du (Just fld) lf eq' = EvProjRec du lf (evalEWhnf-sound fl esig fld v eq')

      @0 go : (m : Maybe (ETerm mempty)) → evalEWhnf {{fl = fl}} esig u ≡ m → evalEProj {{fl = fl}} esig rn f m ≡ Just v → EvalE esig (EProj rn u f) v
      go Nothing _ ()
      go (Just EBox) eu eq' with just-inj eq'
      ... | refl = EvProjBox (evalEWhnf-sound fl esig u EBox eu)
      go (Just (ERecCon rn' fs)) eu eq' with decNamesIn rn rn'
      ... | (True  ⟨ refl ⟩) = goFld (evalEWhnf-sound fl esig u (ERecCon rn fs) eu) (lookupEListIdx fs f) refl eq'
      ... | (False ⟨ _ ⟩)    with eq'
      ...   | ()
      go (Just u'@(EVar _))      eu eq' with just-inj eq'
      ... | refl = EvProjNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(EDef _))      eu eq' with just-inj eq'
      ... | refl = EvProjNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ECon _ _ _))  eu eq' with just-inj eq'
      ... | refl = EvProjNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ELam _ _))    eu eq' with just-inj eq'
      ... | refl = EvProjNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(EApp _ _))    eu eq' with just-inj eq'
      ... | refl = EvProjNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(EProj _ _ _)) eu eq' with just-inj eq'
      ... | refl = EvProjNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ECase _ _ _)) eu eq' with just-inj eq'
      ... | refl = EvProjNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ELit _))      eu eq' with just-inj eq'
      ... | refl = EvProjNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ELet _ _ _))  eu eq' with just-inj eq'
      ... | refl = EvProjNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
  evalEWhnf-sound (More {{fl}}) esig (ECase d u bs) v eq = go (evalEWhnf {{fl = fl}} esig u) refl eq
    where
      @0 goSubst : ∀ {c} {@0 rF : RScope Name} {args} {r : Singleton rF} {body : ETerm (mempty ◂▸ rF)}
                 → EvalE esig u (ECon d c args)
                 → lookupEBranch c bs ≡ Just (EBBranch (sing c) r body)
                 → (m : Maybe (ESubst (mempty ◂▸ rF) mempty)) → extESubstList r ESNil args ≡ m
                 → evalECaseSubst {{fl = fl}} esig body m ≡ Just v
                 → EvalE esig (ECase d u bs) v
      goSubst _ _ Nothing  _  ()
      goSubst {body = body} du lb (Just σ) ex eq' =
        EvCaseBranch du lb ex (evalEWhnf-sound fl esig (substETerm σ body) v eq')

      @0 goBr : ∀ {c args} → EvalE esig u (ECon d c args)
              → (m : Maybe (EBranch mempty c)) → lookupEBranch c bs ≡ m
              → evalECaseBr {{fl = fl}} esig args m ≡ Just v
              → EvalE esig (ECase d u bs) v
      goBr _  Nothing _ ()
      goBr du (Just (EBAbsurd (sing _) _)) lb eq' with just-inj eq'
      ... | refl = EvCaseAbsurd du lb
      goBr {args = args} du (Just (EBBranch (sing _) r body)) lb eq' =
        goSubst du lb (extESubstList r ESNil args) refl eq'

      @0 go : (m : Maybe (ETerm mempty)) → evalEWhnf {{fl = fl}} esig u ≡ m → evalECase {{fl = fl}} esig d bs m ≡ Just v → EvalE esig (ECase d u bs) v
      go Nothing _ ()
      go (Just EBox) eu eq' with just-inj eq'
      ... | refl = EvCaseBox (evalEWhnf-sound fl esig u EBox eu)
      go (Just (ECon d' c args)) eu eq' with decNamesIn d d'
      ... | False ⟨ _ ⟩  with eq'
      ...   | ()
      go (Just (ECon d' c args)) eu eq' | True ⟨ refl ⟩ = goBr (evalEWhnf-sound fl esig u (ECon d c args) eu) (lookupEBranch c bs) refl eq'
      go (Just u'@(EVar _))      eu eq' with just-inj eq'
      ... | refl = EvCaseNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(EDef _))      eu eq' with just-inj eq'
      ... | refl = EvCaseNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ERecCon _ _)) eu eq' with just-inj eq'
      ... | refl = EvCaseNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ELam _ _))    eu eq' with just-inj eq'
      ... | refl = EvCaseNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(EApp _ _))    eu eq' with just-inj eq'
      ... | refl = EvCaseNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(EProj _ _ _)) eu eq' with just-inj eq'
      ... | refl = EvCaseNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ECase _ _ _)) eu eq' with just-inj eq'
      ... | refl = EvCaseNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ELit _))      eu eq' with just-inj eq'
      ... | refl = EvCaseNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())
      go (Just u'@(ELet _ _ _))  eu eq' with just-inj eq'
      ... | refl = EvCaseNeut (evalEWhnf-sound fl esig u u' eu) (λ ()) (λ ())

---------------------------------------------------------------------------------------------------
      {- Part 4: Pass 1 Local Optimization Soundness (MetaRocq `EOptimizePropBoxes` Analogue!) -}
---------------------------------------------------------------------------------------------------

data OptRel     : ETerm α → ETerm α → Set
data OptRelList : List (ETerm α) → List (ETerm α) → Set
data OptRelBr   : EBranch α {d = d} c → EBranch α {d = d} c → Set
data OptRelBrs  : EBranches α d cs → EBranches α d cs → Set

data OptRel where
  ORBox       : OptRel {α = α} EBox EBox
  ORVar       : ∀ {y} → OptRel {α = α} (EVar y) (EVar y)
  ORDef       : ∀ {f} → OptRel {α = α} (EDef f) (EDef f)
  ORCon       : ∀ {d c us us'} → OptRelList us us' → OptRel {α = α} (ECon d c us) (ECon d c us')
  ORRecCon    : ∀ {rn us us'} → OptRelList us us' → OptRel {α = α} (ERecCon rn us) (ERecCon rn us')
  ORLam       : ∀ {@0 y} {b b' : ETerm (α ▸ y)} → OptRel b b' → OptRel (ELam y b) (ELam y b')
  ORApp       : ∀ {u u' v v'} → OptRel u u' → OptRel v v' → OptRel {α = α} (EApp u v) (EApp u' v')
  ORProj      : ∀ {rn f u u'} → OptRel u u' → OptRel {α = α} (EProj rn u f) (EProj rn u' f)
  ORCase      : ∀ {d u u' bs bs'} → OptRel u u' → OptRelBrs bs bs' → OptRel {α = α} (ECase d u bs) (ECase d u' bs')
  ORLit       : ∀ {lit} → OptRel {α = α} (ELit lit) (ELit lit)
  ORLet       : ∀ {@0 y} {u u' : ETerm α} {v v' : ETerm (α ▸ y)} → OptRel u u' → OptRel v v' → OptRel (ELet y u v) (ELet y u' v')
  -- The 6 local `optETerm` box-absorption / erased-β / dead-let rewrites:
  ORAppBox    : ∀ {u v} → OptRel {α = α} u EBox → OptRel (EApp u v) EBox
  ORAppLamBox : ∀ {@0 y} {u v : ETerm α} {b : ETerm (α ▸ y)} → OptRel u (ELam y b) → OptRel v EBox → OptRel (EApp u v) (substETop EBox b)
  ORProjBox   : ∀ {rn f u} → OptRel {α = α} u EBox → OptRel (EProj rn u f) EBox
  ORCaseBox   : ∀ {d u bs} → OptRel {α = α} u EBox → OptRel (ECase d u bs) EBox
  ORLetBox    : ∀ {@0 y} {u : ETerm α} {v v' : ETerm (α ▸ y)} → OptRel u EBox → OptRel v v' → OptRel (ELet y u v) (substETop EBox v')
  ORLetDead   : ∀ {@0 y} {u : ETerm α} {v v' : ETerm (α ▸ y)} → OptRel v v' → isVarUsedE Zero v' ≡ False → OptRel (ELet y u v) (substETop EBox v')

data OptRelList where
  ORNil  : OptRelList {α = α} [] []
  ORCons : ∀ {u u' us us'} → OptRel u u' → OptRelList us us' → OptRelList {α = α} (u ∷ us) (u' ∷ us')

data OptRelBr where
  ORBranch : ∀ {@0 rF} {rc : Singleton c} {r : Singleton rF} {b b' : ETerm (α ◂▸ rF)}
           → OptRel b b' → OptRelBr (EBBranch rc r b) (EBBranch rc r b')
  ORAbsurd : ∀ {rc : Singleton c} {r : Singleton (dataFieldScope c)}
           → OptRelBr {α = α} (EBAbsurd rc r) (EBAbsurd rc r)

data OptRelBrs where
  ORBsNil  : OptRelBrs {α = α} {d = d} EBsNil EBsNil
  ORBsCons : ∀ {@0 c cs} {b b' : EBranch α c} {bs bs' : EBranches α d cs}
           → OptRelBr b b' → OptRelBrs bs bs' → OptRelBrs (EBsCons b bs) (EBsCons b' bs')

data OptRelMaybe : Maybe (ETerm mempty) → Maybe (ETerm mempty) → Set where
  ORMNothing : OptRelMaybe Nothing Nothing
  ORMJust    : ∀ {e e'} → OptRel e e' → OptRelMaybe (Just e) (Just e')

-- Neutral WHNF shape invariant: if `EvalE esig t v`, then `v` is never an `ELet` and any `EApp`/`EProj`/`ECase`
-- head in `v` is itself a non-box, non-reducible WHNF — so `OptRel` can NEVER turn a neutral into `EBox`/`ELam`/`ERecCon`/`ECon`!
data IsEWhnf : ETerm mempty → Set where
  WBox  : IsEWhnf EBox
  WDef  : ∀ {f} → IsEWhnf (EDef f)
  WCon  : ∀ {d c us} → IsEWhnf (ECon d c us)
  WRec  : ∀ {rn us} → IsEWhnf (ERecCon rn us)
  WLam  : ∀ {@0 y} {b : ETerm (mempty ▸ y)} → IsEWhnf (ELam y b)
  WLit  : ∀ {lit} → IsEWhnf (ELit lit)
  WApp  : ∀ {u v} → IsEWhnf u → (u ≡ EBox → ⊥) → (∀ {@0 y} {b : ETerm (mempty ▸ y)} → u ≡ ELam y b → ⊥) → IsEWhnf (EApp u v)
  WProj : ∀ {rn u f} → IsEWhnf u → (u ≡ EBox → ⊥) → (∀ {rn' fs} → u ≡ ERecCon rn' fs → ⊥) → IsEWhnf (EProj rn u f)
  WCase : ∀ {d u bs} → IsEWhnf u → (u ≡ EBox → ⊥) → (∀ {d' c args} → u ≡ ECon d' c args → ⊥) → IsEWhnf (ECase d u bs)

opaque
  unfolding ScopeThings RScope rScopeLenIdx extESubstKeep extESubstList

  -- | Lemma 4.1: Reflexivity of `OptRel`.
  @0 OptRel-refl     : (t : ETerm α) → OptRel t t
  @0 OptRelList-refl : (ts : List (ETerm α)) → OptRelList ts ts
  @0 OptRelBr-refl   : (b : EBranch α {d = d} c) → OptRelBr b b
  @0 OptRelBrs-refl  : (bs : EBranches α d cs) → OptRelBrs bs bs

  OptRel-refl EBox           = ORBox
  OptRel-refl (EVar _)       = ORVar
  OptRel-refl (EDef _)       = ORDef
  OptRel-refl (ECon _ _ us)  = ORCon (OptRelList-refl us)
  OptRel-refl (ERecCon _ us) = ORRecCon (OptRelList-refl us)
  OptRel-refl (ELam _ b)     = ORLam (OptRel-refl b)
  OptRel-refl (EApp u v)     = ORApp (OptRel-refl u) (OptRel-refl v)
  OptRel-refl (EProj _ u _)  = ORProj (OptRel-refl u)
  OptRel-refl (ECase _ u bs) = ORCase (OptRel-refl u) (OptRelBrs-refl bs)
  OptRel-refl (ELit _)       = ORLit
  OptRel-refl (ELet _ u v)   = ORLet (OptRel-refl u) (OptRel-refl v)

  OptRelList-refl []       = ORNil
  OptRelList-refl (u ∷ us) = ORCons (OptRel-refl u) (OptRelList-refl us)

  OptRelBr-refl (EBBranch _ _ b) = ORBranch (OptRel-refl b)
  OptRelBr-refl (EBAbsurd _ _)   = ORAbsurd

  OptRelBrs-refl EBsNil         = ORBsNil
  OptRelBrs-refl (EBsCons b bs) = ORBsCons (OptRelBr-refl b) (OptRelBrs-refl bs)

  -- | Theorem 4.2: `optETerm` produces a valid `OptRel` refinement!
  @0 optEApp-rel : {u u' v v' : ETerm α} → OptRel u u' → OptRel v v' → OptRel (EApp u v) (optEApp u' v')
  optEApp-rel {u' = EBox}               ru _  = ORAppBox ru
  optEApp-rel {u' = ELam _ _} {v' = EBox} ru rv = ORAppLamBox ru rv
  optEApp-rel {u' = ELam _ _} {v' = EVar _} ru rv = ORApp ru rv
  optEApp-rel {u' = ELam _ _} {v' = EDef _} ru rv = ORApp ru rv
  optEApp-rel {u' = ELam _ _} {v' = ECon _ _ _} ru rv = ORApp ru rv
  optEApp-rel {u' = ELam _ _} {v' = ERecCon _ _} ru rv = ORApp ru rv
  optEApp-rel {u' = ELam _ _} {v' = ELam _ _} ru rv = ORApp ru rv
  optEApp-rel {u' = ELam _ _} {v' = EApp _ _} ru rv = ORApp ru rv
  optEApp-rel {u' = ELam _ _} {v' = EProj _ _ _} ru rv = ORApp ru rv
  optEApp-rel {u' = ELam _ _} {v' = ECase _ _ _} ru rv = ORApp ru rv
  optEApp-rel {u' = ELam _ _} {v' = ELit _} ru rv = ORApp ru rv
  optEApp-rel {u' = ELam _ _} {v' = ELet _ _ _} ru rv = ORApp ru rv
  optEApp-rel {u' = EVar _}             ru rv = ORApp ru rv
  optEApp-rel {u' = EDef _}             ru rv = ORApp ru rv
  optEApp-rel {u' = ECon _ _ _}         ru rv = ORApp ru rv
  optEApp-rel {u' = ERecCon _ _}        ru rv = ORApp ru rv
  optEApp-rel {u' = EApp _ _}           ru rv = ORApp ru rv
  optEApp-rel {u' = EProj _ _ _}        ru rv = ORApp ru rv
  optEApp-rel {u' = ECase _ _ _}        ru rv = ORApp ru rv
  optEApp-rel {u' = ELit _}             ru rv = ORApp ru rv
  optEApp-rel {u' = ELet _ _ _}         ru rv = ORApp ru rv

  @0 optEProj-rel : (rn : NameRec) (f : Index) {u u' : ETerm α} → OptRel u u' → OptRel (EProj rn u f) (optEProj rn f u')
  optEProj-rel _ _ {u' = EBox}       ru = ORProjBox ru
  optEProj-rel _ _ {u' = EVar _}     ru = ORProj ru
  optEProj-rel _ _ {u' = EDef _}     ru = ORProj ru
  optEProj-rel _ _ {u' = ECon _ _ _} ru = ORProj ru
  optEProj-rel _ _ {u' = ERecCon _ _} ru = ORProj ru
  optEProj-rel _ _ {u' = ELam _ _}   ru = ORProj ru
  optEProj-rel _ _ {u' = EApp _ _}   ru = ORProj ru
  optEProj-rel _ _ {u' = EProj _ _ _} ru = ORProj ru
  optEProj-rel _ _ {u' = ECase _ _ _} ru = ORProj ru
  optEProj-rel _ _ {u' = ELit _}     ru = ORProj ru
  optEProj-rel _ _ {u' = ELet _ _ _} ru = ORProj ru

  @0 optECase-rel : (d : NameData) {u u' : ETerm α} {bs bs' : EBranches α d (AllNameCon d)}
                  → OptRel u u' → OptRelBrs bs bs' → OptRel (ECase d u bs) (optECase d bs' u')
  optECase-rel _ {u' = EBox}       ru _   = ORCaseBox ru
  optECase-rel _ {u' = EVar _}     ru rbs = ORCase ru rbs
  optECase-rel _ {u' = EDef _}     ru rbs = ORCase ru rbs
  optECase-rel _ {u' = ECon _ _ _} ru rbs = ORCase ru rbs
  optECase-rel _ {u' = ERecCon _ _} ru rbs = ORCase ru rbs
  optECase-rel _ {u' = ELam _ _}   ru rbs = ORCase ru rbs
  optECase-rel _ {u' = EApp _ _}   ru rbs = ORCase ru rbs
  optECase-rel _ {u' = EProj _ _ _} ru rbs = ORCase ru rbs
  optECase-rel _ {u' = ECase _ _ _} ru rbs = ORCase ru rbs
  optECase-rel _ {u' = ELit _}     ru rbs = ORCase ru rbs
  optECase-rel _ {u' = ELet _ _ _} ru rbs = ORCase ru rbs

  @0 optELetBool-rel : ∀ {@0 y} (b : Bool) {u u' : ETerm α} {v v' : ETerm (α ▸ y)}
                     → isVarUsedE Zero v' ≡ b → OptRel u u' → OptRel v v' → OptRel (ELet y u v) (optELetBool b y u' v')
  optELetBool-rel True  _  ru rv = ORLet ru rv
  optELetBool-rel False eq _  rv = ORLetDead rv eq

  @0 optELet-rel : ∀ {@0 y} {u u' : ETerm α} {v v' : ETerm (α ▸ y)}
                 → OptRel u u' → OptRel v v' → OptRel (ELet y u v) (optELet y u' v')
  optELet-rel {u' = EBox}          ru rv = ORLetBox ru rv
  optELet-rel {u' = EVar _}        {v' = v'} ru rv = optELetBool-rel (isVarUsedE Zero v') refl ru rv
  optELet-rel {u' = EDef _}        {v' = v'} ru rv = optELetBool-rel (isVarUsedE Zero v') refl ru rv
  optELet-rel {u' = ECon _ _ _}    {v' = v'} ru rv = optELetBool-rel (isVarUsedE Zero v') refl ru rv
  optELet-rel {u' = ERecCon _ _}   {v' = v'} ru rv = optELetBool-rel (isVarUsedE Zero v') refl ru rv
  optELet-rel {u' = ELam _ _}      {v' = v'} ru rv = optELetBool-rel (isVarUsedE Zero v') refl ru rv
  optELet-rel {u' = EApp _ _}      {v' = v'} ru rv = optELetBool-rel (isVarUsedE Zero v') refl ru rv
  optELet-rel {u' = EProj _ _ _}   {v' = v'} ru rv = optELetBool-rel (isVarUsedE Zero v') refl ru rv
  optELet-rel {u' = ECase _ _ _}   {v' = v'} ru rv = optELetBool-rel (isVarUsedE Zero v') refl ru rv
  optELet-rel {u' = ELit _}        {v' = v'} ru rv = optELetBool-rel (isVarUsedE Zero v') refl ru rv
  optELet-rel {u' = ELet _ _ _}    {v' = v'} ru rv = optELetBool-rel (isVarUsedE Zero v') refl ru rv

  @0 optETerm-rel     : (t : ETerm α) → OptRel t (optETerm t)
  @0 optETermList-rel : (ts : List (ETerm α)) → OptRelList ts (optETermList ts)
  @0 optEBranch-rel   : (b : EBranch α {d = d} c) → OptRelBr b (optEBranch b)
  @0 optEBranches-rel : (bs : EBranches α d cs) → OptRelBrs bs (optEBranches bs)

  optETerm-rel EBox           = ORBox
  optETerm-rel (EVar _)       = ORVar
  optETerm-rel (EDef _)       = ORDef
  optETerm-rel (ECon _ _ us)  = ORCon (optETermList-rel us)
  optETerm-rel (ERecCon _ us) = ORRecCon (optETermList-rel us)
  optETerm-rel (ELam _ b)     = ORLam (optETerm-rel b)
  optETerm-rel (EApp u v)     = optEApp-rel (optETerm-rel u) (optETerm-rel v)
  optETerm-rel (EProj rn u f) = optEProj-rel rn f (optETerm-rel u)
  optETerm-rel (ECase d u bs) = optECase-rel d (optETerm-rel u) (optEBranches-rel bs)
  optETerm-rel (ELit _)       = ORLit
  optETerm-rel (ELet _ u v)   = optELet-rel (optETerm-rel u) (optETerm-rel v)

  optETermList-rel []       = ORNil
  optETermList-rel (u ∷ us) = ORCons (optETerm-rel u) (optETermList-rel us)

  optEBranch-rel (EBBranch _ _ b) = ORBranch (optETerm-rel b)
  optEBranch-rel (EBAbsurd _ _)   = ORAbsurd

  optEBranches-rel EBsNil         = ORBsNil
  optEBranches-rel (EBsCons b bs) = ORBsCons (optEBranch-rel b) (optEBranches-rel bs)

  -- | Lemma 4.3: Weakening & Substitution Closure of `OptRel`!
  @0 weakenETerm-substETop : (p : α ⊆ β) (u : ETerm α) (b : ETerm (α ▸ x))
                           → weakenETerm p (substETop u b) ≡ substETop (weakenETerm p u) (weakenETerm (subBindKeep {y = x} p) b)
  weakenETerm-substETop {x = x} p u b =
    trans (sym (substETerm-wk p (substETop u b)))
          (trans (substETop-comm (ESWk p) u b)
                 (cong₂ substETop (substETerm-wk p u)
                                  (trans (substETerm-ext (liftBindESubst-wk {y = x} p) b)
                                         (substETerm-wk (subBindKeep {y = x} p) b))))

  @0 isVarUsedE-weaken-keep-zero : (p : α ⊆ β) (v : ETerm (α ▸ x)) → isVarUsedE Zero v ≡ False
                                 → isVarUsedE Zero (weakenETerm (subBindKeep {y = x} p) v) ≡ False
  isVarUsedE-weaken-keep-zero {x = x} p v unused =
    trans (cong (isVarUsedE Zero)
                (sym (trans (substETerm-ext (liftBindESubst-wk {y = x} p) v)
                            (substETerm-wk (subBindKeep {y = x} p) v))))
          (isVarUsedE-liftBind-zero (ESWk p) v unused)

  @0 OptRel-weaken     : (p : α ⊆ β) {t t' : ETerm α} → OptRel t t' → OptRel (weakenETerm p t) (weakenETerm p t')
  @0 OptRelList-weaken : (p : α ⊆ β) {ts ts' : List (ETerm α)} → OptRelList ts ts' → OptRelList (weakenETermList p ts) (weakenETermList p ts')
  @0 OptRelBr-weaken   : (p : α ⊆ β) {b b' : EBranch α {d = d} c} → OptRelBr b b' → OptRelBr (weakenEBranch p b) (weakenEBranch p b')
  @0 OptRelBrs-weaken  : (p : α ⊆ β) {bs bs' : EBranches α d cs} → OptRelBrs bs bs' → OptRelBrs (weakenEBranches p bs) (weakenEBranches p bs')

  OptRel-weaken _ ORBox            = ORBox
  OptRel-weaken _ ORVar            = ORVar
  OptRel-weaken _ ORDef            = ORDef
  OptRel-weaken p (ORCon rs)       = ORCon (OptRelList-weaken p rs)
  OptRel-weaken p (ORRecCon rs)    = ORRecCon (OptRelList-weaken p rs)
  OptRel-weaken p (ORLam r)        = ORLam (OptRel-weaken (subBindKeep p) r)
  OptRel-weaken p (ORApp r1 r2)    = ORApp (OptRel-weaken p r1) (OptRel-weaken p r2)
  OptRel-weaken p (ORProj r)       = ORProj (OptRel-weaken p r)
  OptRel-weaken p (ORCase r rs)    = ORCase (OptRel-weaken p r) (OptRelBrs-weaken p rs)
  OptRel-weaken _ ORLit            = ORLit
  OptRel-weaken p (ORLet r1 r2)    = ORLet (OptRel-weaken p r1) (OptRel-weaken (subBindKeep p) r2)
  OptRel-weaken p (ORAppBox r)     = ORAppBox (OptRel-weaken p r)
  OptRel-weaken p (ORAppLamBox {b = b} ru rv) =
    transport (OptRel _) (sym (weakenETerm-substETop p EBox b))
              (ORAppLamBox (OptRel-weaken p ru) (OptRel-weaken p rv))
  OptRel-weaken p (ORProjBox r)    = ORProjBox (OptRel-weaken p r)
  OptRel-weaken p (ORCaseBox r)    = ORCaseBox (OptRel-weaken p r)
  OptRel-weaken p (ORLetBox {v' = v'} ru rv) =
    transport (OptRel _) (sym (weakenETerm-substETop p EBox v'))
              (ORLetBox (OptRel-weaken p ru) (OptRel-weaken (subBindKeep p) rv))
  OptRel-weaken p (ORLetDead {v' = v'} rv unused) =
    transport (OptRel _) (sym (weakenETerm-substETop p EBox v'))
              (ORLetDead (OptRel-weaken (subBindKeep p) rv) (isVarUsedE-weaken-keep-zero p v' unused))

  OptRelList-weaken _ ORNil         = ORNil
  OptRelList-weaken p (ORCons r rs) = ORCons (OptRel-weaken p r) (OptRelList-weaken p rs)

  OptRelBr-weaken p (ORBranch {r = rF} rb) = ORBranch (OptRel-weaken (subExtScopeKeep rF p) rb)
  OptRelBr-weaken _ ORAbsurd     = ORAbsurd

  OptRelBrs-weaken _ ORBsNil         = ORBsNil
  OptRelBrs-weaken p (ORBsCons r rs) = ORBsCons (OptRelBr-weaken p r) (OptRelBrs-weaken p rs)

  @0 OptRelSubst : ESubst α β → ESubst α β → Set
  OptRelSubst {α = α} σ₁ σ₂ = ∀ (@0 z : Name) (k : z ∈ α) → OptRel (lookupESubst σ₁ z k) (lookupESubst σ₂ z k)

  @0 optRelSubst-lift : {σ₁ σ₂ : ESubst α β} → OptRelSubst σ₁ σ₂ → OptRelSubst (liftBindESubst {x = y} σ₁) (liftBindESubst {x = y} σ₂)
  optRelSubst-lift _ _ (Zero  ⟨ IsZero refl ⟩) = ORVar
  optRelSubst-lift {y = y} {σ₁ = σ₁} {σ₂ = σ₂} h z (Suc n ⟨ IsSuc k ⟩) =
    transport (λ a → OptRel a _)
              (sym (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₁) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
                          (lookupESubst-weaken (subBindDrop subRefl) σ₁ z (n ⟨ k ⟩))))
              (transport (λ b → OptRel _ b)
                         (sym (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₂) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
                                     (lookupESubst-weaken (subBindDrop subRefl) σ₂ z (n ⟨ k ⟩))))
                         (OptRel-weaken (subBindDrop subRefl) (h z (n ⟨ k ⟩))))

  @0 optRelSubst-extKeep : (r : Singleton rβ) {σ₁ σ₂ : ESubst α β} → OptRelSubst σ₁ σ₂
                         → OptRelSubst (extESubstKeep r σ₁) (extESubstKeep r σ₂)
  optRelSubst-extKeep ([] ⟨ refl ⟩) h = h
  optRelSubst-extKeep ((Erased _ ∷ s) ⟨ refl ⟩) {σ₁} {σ₂} h =
    optRelSubst-extKeep (s ⟨ refl ⟩) (optRelSubst-lift {σ₁ = σ₁} {σ₂ = σ₂} h)

  @0 OptRel-subst     : {σ₁ σ₂ : ESubst α β} → OptRelSubst σ₁ σ₂ → {t t' : ETerm α} → OptRel t t' → OptRel (substETerm σ₁ t) (substETerm σ₂ t')
  @0 OptRelList-subst : {σ₁ σ₂ : ESubst α β} → OptRelSubst σ₁ σ₂ → {ts ts' : List (ETerm α)} → OptRelList ts ts' → OptRelList (substETermList σ₁ ts) (substETermList σ₂ ts')
  @0 OptRelBr-subst   : {σ₁ σ₂ : ESubst α β} → OptRelSubst σ₁ σ₂ → {b b' : EBranch α {d = d} c} → OptRelBr b b' → OptRelBr (substEBranch σ₁ b) (substEBranch σ₂ b')
  @0 OptRelBrs-subst  : {σ₁ σ₂ : ESubst α β} → OptRelSubst σ₁ σ₂ → {bs bs' : EBranches α d cs} → OptRelBrs bs bs' → OptRelBrs (substEBranches σ₁ bs) (substEBranches σ₂ bs')

  OptRel-subst _ ORBox           = ORBox
  OptRel-subst h (ORVar {y = ⟨ z ⟩ k}) = h z k
  OptRel-subst _ ORDef           = ORDef
  OptRel-subst h (ORCon rs)      = ORCon (OptRelList-subst h rs)
  OptRel-subst h (ORRecCon rs)   = ORRecCon (OptRelList-subst h rs)
  OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (ORLam r) = ORLam (OptRel-subst (optRelSubst-lift {σ₁ = σ₁} {σ₂ = σ₂} h) r)
  OptRel-subst h (ORApp r1 r2)   = ORApp (OptRel-subst h r1) (OptRel-subst h r2)
  OptRel-subst h (ORProj r)      = ORProj (OptRel-subst h r)
  OptRel-subst h (ORCase r rs)   = ORCase (OptRel-subst h r) (OptRelBrs-subst h rs)
  OptRel-subst _ ORLit           = ORLit
  OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (ORLet r1 r2) = ORLet (OptRel-subst h r1) (OptRel-subst (optRelSubst-lift {σ₁ = σ₁} {σ₂ = σ₂} h) r2)
  OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (ORAppBox r) = ORAppBox (OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h r)
  OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (ORAppLamBox {b = b} ru rv) =
    transport (OptRel _) (sym (substETop-comm σ₂ EBox b))
              (ORAppLamBox (OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h ru) (OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h rv))
  OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (ORProjBox r) = ORProjBox (OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h r)
  OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (ORCaseBox r) = ORCaseBox (OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h r)
  OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (ORLetBox {v' = v'} ru rv) =
    transport (OptRel _) (sym (substETop-comm σ₂ EBox v'))
              (ORLetBox (OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h ru) (OptRel-subst (optRelSubst-lift {σ₁ = σ₁} {σ₂ = σ₂} h) rv))
  OptRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (ORLetDead {v' = v'} rv unused) =
    transport (OptRel _) (sym (substETop-comm σ₂ EBox v'))
              (ORLetDead (OptRel-subst (optRelSubst-lift {σ₁ = σ₁} {σ₂ = σ₂} h) rv)
                         (isVarUsedE-liftBind-zero σ₂ v' unused))

  OptRelList-subst _ ORNil         = ORNil
  OptRelList-subst h (ORCons r rs) = ORCons (OptRel-subst h r) (OptRelList-subst h rs)

  OptRelBr-subst {σ₁ = σ₁} {σ₂ = σ₂} h (ORBranch {r = r} rb) =
    ORBranch (OptRel-subst (optRelSubst-extKeep r {σ₁ = σ₁} {σ₂ = σ₂} h) rb)
  OptRelBr-subst _ ORAbsurd = ORAbsurd

  OptRelBrs-subst _ ORBsNil         = ORBsNil
  OptRelBrs-subst h (ORBsCons r rs) = ORBsCons (OptRelBr-subst h r) (OptRelBrs-subst h rs)

  -- Direct helper: `OptRel` on top-variable substitution!
  @0 OptRel-substETop : ∀ {u u' : ETerm α} {b b' : ETerm (α ▸ x)}
                      → OptRel u u' → OptRel b b' → OptRel (substETop u b) (substETop u' b')
  OptRel-substETop {x = x} {u = u} {u' = u'} ru rb = OptRel-subst agree rb
    where
      @0 agree : OptRelSubst (ESCons {x = x} (ESWk subRefl) u) (ESCons {x = x} (ESWk subRefl) u')
      agree _ (Zero  ⟨ IsZero refl ⟩) = ru
      agree z (Suc n ⟨ IsSuc k ⟩) =
        transport (λ a → OptRel a _) (sym (lookupESubst-cons-there (ESWk subRefl) u z (n ⟨ k ⟩)))
                  (transport (λ b → OptRel _ b) (sym (lookupESubst-cons-there (ESWk subRefl) u' z (n ⟨ k ⟩))) ORVar)

  @0 OptRel-lookupIdx : ∀ {us us' : List (ETerm α)} {f : Index} {fld : ETerm α}
                      → OptRelList us us' → lookupEListIdx us f ≡ Just fld
                      → Σ[ fld' ∈ ETerm α ] ((lookupEListIdx us' f ≡ Just fld') × OptRel fld fld')
  OptRel-lookupIdx ORNil ()
  OptRel-lookupIdx {f = Zero}  (ORCons r _)  refl = _ , (refl , r)
  OptRel-lookupIdx {f = Suc _} (ORCons _ rs) eq   = OptRel-lookupIdx rs eq

  @0 OptRel-lookupBranch : ∀ {c} {bs bs' : EBranches α d cs} {br : EBranch α c}
                         → OptRelBrs bs bs' → lookupEBranch c bs ≡ Just br
                         → Σ[ br' ∈ EBranch α c ] ((lookupEBranch c bs' ≡ Just br') × OptRelBr br br')
  OptRel-lookupBranch ORBsNil ()
  OptRel-lookupBranch {c = c} (ORBsCons (ORBranch {rc = sing c'} r) rs) eq with decNamesInR c c'
  ... | True  ⟨ refl ⟩ with just-inj eq
  ...   | refl = _ , (refl , ORBranch r)
  OptRel-lookupBranch {c = c} (ORBsCons (ORBranch {rc = sing c'} _) rs) eq | False ⟨ _ ⟩ = OptRel-lookupBranch rs eq
  OptRel-lookupBranch {c = c} (ORBsCons (ORAbsurd {rc = sing c'}) rs) eq with decNamesInR c c'
  ... | True  ⟨ refl ⟩ with just-inj eq
  ...   | refl = _ , (refl , ORAbsurd)
  OptRel-lookupBranch {c = c} (ORBsCons (ORAbsurd {rc = sing c'}) rs) eq | False ⟨ _ ⟩ = OptRel-lookupBranch rs eq

  @0 OptRel-extESubstList : (r : Singleton rβ) {σ₁ σ₂ : ESubst α mempty} {args args' : List (ETerm mempty)} {σ₁' : ESubst (α ◂▸ rβ) mempty}
                          → OptRelSubst σ₁ σ₂ → OptRelList args args'
                          → extESubstList r σ₁ args ≡ Just σ₁'
                          → Σ[ σ₂' ∈ ESubst (α ◂▸ rβ) mempty ] ((extESubstList r σ₂ args' ≡ Just σ₂') × OptRelSubst σ₁' σ₂')
  OptRel-extESubstList ([] ⟨ refl ⟩) h ORNil eq with just-inj eq
  ... | refl = _ , (refl , h)
  OptRel-extESubstList ([] ⟨ refl ⟩) _ (ORCons _ _) ()
  OptRel-extESubstList ((Erased _ ∷ _) ⟨ refl ⟩) _ ORNil ()
  OptRel-extESubstList ((Erased y ∷ s) ⟨ refl ⟩) {σ₁} {σ₂} h (ORCons {u = u} {u' = u'} r rs) eq =
    OptRel-extESubstList (s ⟨ refl ⟩) agree rs eq
    where
      @0 agree : OptRelSubst (ESCons {x = y} σ₁ u) (ESCons {x = y} σ₂ u')
      agree _ (Zero  ⟨ IsZero refl ⟩) = r
      agree z (Suc n ⟨ IsSuc k ⟩) =
        transport (λ a → OptRel a _) (sym (lookupESubst-cons-there σ₁ u z (n ⟨ k ⟩)))
                  (transport (λ b → OptRel _ b) (sym (lookupESubst-cons-there σ₂ u' z (n ⟨ k ⟩))) (h z (n ⟨ k ⟩)))

  @0 EvalE-isWhnf : ∀ {esig t v} → EvalE esig t v → IsEWhnf v
  EvalE-isWhnf EvBox                = WBox
  EvalE-isWhnf EvCon                = WCon
  EvalE-isWhnf EvRecCon             = WRec
  EvalE-isWhnf EvLam                = WLam
  EvalE-isWhnf EvLit                = WLit
  EvalE-isWhnf (EvDefSome _ d)      = EvalE-isWhnf d
  EvalE-isWhnf (EvDefNone _)        = WDef
  EvalE-isWhnf (EvLet d)            = EvalE-isWhnf d
  EvalE-isWhnf (EvAppBox _)         = WBox
  EvalE-isWhnf (EvAppBeta _ d)      = EvalE-isWhnf d
  EvalE-isWhnf (EvAppNeut d nb nl)  = WApp (EvalE-isWhnf d) nb nl
  EvalE-isWhnf (EvProjBox _)        = WBox
  EvalE-isWhnf (EvProjRec _ _ d)    = EvalE-isWhnf d
  EvalE-isWhnf (EvProjNeut d nb nr) = WProj (EvalE-isWhnf d) nb nr
  EvalE-isWhnf (EvCaseBox _)        = WBox
  EvalE-isWhnf (EvCaseBranch _ _ _ d) = EvalE-isWhnf d
  EvalE-isWhnf (EvCaseAbsurd _ _)   = WBox
  EvalE-isWhnf (EvCaseNeut d nb nc) = WCase (EvalE-isWhnf d) nb nc

  @0 OptRel-whnf-box : ∀ {u w} → IsEWhnf u → (u ≡ EBox → ⊥) → OptRel u w → w ≡ EBox → ⊥
  @0 OptRel-whnf-lam : ∀ {u w} {@0 y b} → IsEWhnf u → (∀ {@0 y' b'} → u ≡ ELam y' b' → ⊥) → OptRel u w → w ≡ ELam y b → ⊥
  @0 OptRel-whnf-rec : ∀ {u w rn fs} → IsEWhnf u → (∀ {rn' fs'} → u ≡ ERecCon rn' fs' → ⊥) → OptRel u w → w ≡ ERecCon rn fs → ⊥
  @0 OptRel-whnf-con : ∀ {u w d c args} → IsEWhnf u → (∀ {d' c' args'} → u ≡ ECon d' c' args' → ⊥) → OptRel u w → w ≡ ECon d c args → ⊥

  OptRel-whnf-box WBox            nb ORBox            _    = nb refl
  OptRel-whnf-box WDef            _  ORDef            ()
  OptRel-whnf-box WCon            _  (ORCon _)        ()
  OptRel-whnf-box WRec            _  (ORRecCon _)     ()
  OptRel-whnf-box WLam            _  (ORLam _)        ()
  OptRel-whnf-box WLit            _  ORLit            ()
  OptRel-whnf-box (WApp _ _ _)    _  (ORApp _ _)      ()
  OptRel-whnf-box (WApp wu nb _)  _  (ORAppBox r)     _    = OptRel-whnf-box wu nb r refl
  OptRel-whnf-box (WApp wu _ nl)  _  (ORAppLamBox r _) _   = OptRel-whnf-lam wu nl r refl
  OptRel-whnf-box (WProj _ _ _)   _  (ORProj _)       ()
  OptRel-whnf-box (WProj wu nb _) _  (ORProjBox r)    _    = OptRel-whnf-box wu nb r refl
  OptRel-whnf-box (WCase _ _ _)   _  (ORCase _ _)     ()
  OptRel-whnf-box (WCase wu nb _) _  (ORCaseBox r)    _    = OptRel-whnf-box wu nb r refl

  OptRel-whnf-lam WBox            _  ORBox            ()
  OptRel-whnf-lam WDef            _  ORDef            ()
  OptRel-whnf-lam WCon            _  (ORCon _)        ()
  OptRel-whnf-lam WRec            _  (ORRecCon _)     ()
  OptRel-whnf-lam WLam            nl (ORLam _)        _    = nl refl
  OptRel-whnf-lam WLit            _  ORLit            ()
  OptRel-whnf-lam (WApp _ _ _)    _  (ORApp _ _)      ()
  OptRel-whnf-lam (WApp _ _ _)    _  (ORAppBox _)     ()
  OptRel-whnf-lam (WApp wu _ nl)  _  (ORAppLamBox r _) _   = OptRel-whnf-lam wu nl r refl
  OptRel-whnf-lam (WProj _ _ _)   _  (ORProj _)       ()
  OptRel-whnf-lam (WProj _ _ _)   _  (ORProjBox _)    ()
  OptRel-whnf-lam (WCase _ _ _)   _  (ORCase _ _)     ()
  OptRel-whnf-lam (WCase _ _ _)   _  (ORCaseBox _)    ()

  OptRel-whnf-rec WBox            _  ORBox            ()
  OptRel-whnf-rec WDef            _  ORDef            ()
  OptRel-whnf-rec WCon            _  (ORCon _)        ()
  OptRel-whnf-rec WRec            nr (ORRecCon _)     _    = nr refl
  OptRel-whnf-rec WLam            _  (ORLam _)        ()
  OptRel-whnf-rec WLit            _  ORLit            ()
  OptRel-whnf-rec (WApp _ _ _)    _  (ORApp _ _)      ()
  OptRel-whnf-rec (WApp _ _ _)    _  (ORAppBox _)     ()
  OptRel-whnf-rec (WApp wu _ nl)  _  (ORAppLamBox r _) _   = OptRel-whnf-lam wu nl r refl
  OptRel-whnf-rec (WProj _ _ _)   _  (ORProj _)       ()
  OptRel-whnf-rec (WProj _ _ _)   _  (ORProjBox _)    ()
  OptRel-whnf-rec (WCase _ _ _)   _  (ORCase _ _)     ()
  OptRel-whnf-rec (WCase _ _ _)   _  (ORCaseBox _)    ()

  OptRel-whnf-con WBox            _  ORBox            ()
  OptRel-whnf-con WDef            _  ORDef            ()
  OptRel-whnf-con WCon            nc (ORCon _)        _    = nc refl
  OptRel-whnf-con WRec            _  (ORRecCon _)     ()
  OptRel-whnf-con WLam            _  (ORLam _)        ()
  OptRel-whnf-con WLit            _  ORLit            ()
  OptRel-whnf-con (WApp _ _ _)    _  (ORApp _ _)      ()
  OptRel-whnf-con (WApp _ _ _)    _  (ORAppBox _)     ()
  OptRel-whnf-con (WApp wu _ nl)  _  (ORAppLamBox r _) _   = OptRel-whnf-lam wu nl r refl
  OptRel-whnf-con (WProj _ _ _)   _  (ORProj _)       ()
  OptRel-whnf-con (WProj _ _ _)   _  (ORProjBox _)    ()
  OptRel-whnf-con (WCase _ _ _)   _  (ORCase _ _)     ()
  OptRel-whnf-con (WCase _ _ _)   _  (ORCaseBox _)    ()

  @0 OptRelMaybe-just : ∀ {m₁ m₂ : Maybe (ETerm mempty)} {b₁}
                      → OptRelMaybe m₁ m₂ → m₁ ≡ Just b₁
                      → Σ[ b₂ ∈ ETerm mempty ] (m₂ ≡ Just b₂ × OptRel b₁ b₂)
  OptRelMaybe-just (ORMJust rb) refl = _ , (refl , rb)

  @0 OptRelMaybe-nothing : ∀ {m₁ m₂ : Maybe (ETerm mempty)}
                         → OptRelMaybe m₁ m₂ → m₁ ≡ Nothing → m₂ ≡ Nothing
  OptRelMaybe-nothing ORMNothing refl = refl

  -- | Theorem 4.4: Pass 1 Optimization Simulation Theorem (`EOptimizePropBoxes` Correctness)!
  --   For ANY two related signatures (`esig₁`, `esig₂`) and any `OptRel t₁ t₂`:
  --   if `t₁` evaluates to `v₁`, then `t₂` evaluates to `v₂` with `OptRel v₁ v₂`!
  @0 OptRel-sim : ∀ {esig₁ esig₂ : ESignature}
                → (∀ f → OptRelMaybe (esig₁ f) (esig₂ f))
                → ∀ {t₁ t₂ v₁} → EvalE esig₁ t₁ v₁ → OptRel t₁ t₂
                → Σ[ v₂ ∈ ETerm mempty ] (EvalE esig₂ t₂ v₂ × OptRel v₁ v₂)
  OptRel-sim _ EvBox    ORBox         = EBox , (EvBox , ORBox)
  OptRel-sim _ EvCon    (ORCon rs)    = _ , (EvCon , ORCon rs)
  OptRel-sim _ EvRecCon (ORRecCon rs) = _ , (EvRecCon , ORRecCon rs)
  OptRel-sim _ EvLam    (ORLam rb)    = _ , (EvLam , ORLam rb)
  OptRel-sim _ EvLit    ORLit         = _ , (EvLit , ORLit)
  OptRel-sim hs (EvDefSome {f = f} ef d) ORDef =
    let (b₂ , ef₂ , rb) = OptRelMaybe-just (hs f) ef
        (v₂ , ev₂ , rv) = OptRel-sim hs d rb
    in v₂ , (EvDefSome ef₂ ev₂ , rv)
  OptRel-sim hs (EvDefNone {f = f} ef) ORDef =
    EDef f , (EvDefNone (OptRelMaybe-nothing (hs f) ef) , ORDef)
  OptRel-sim hs (EvLet d) (ORLet ru rv) =
    let (v₂ , ev₂ , rr) = OptRel-sim hs d (OptRel-substETop ru rv)
    in v₂ , (EvLet ev₂ , rr)
  OptRel-sim hs (EvLet d) (ORLetBox ru rv) =
    OptRel-sim hs d (OptRel-substETop ru rv)
  OptRel-sim hs (EvLet {u = u} d) (ORLetDead {v' = v'} rv unused) =
    OptRel-sim hs d (transport (OptRel _) (deadLet-substETop u EBox v' unused)
                               (OptRel-substETop (OptRel-refl u) rv))
  OptRel-sim hs (EvAppBox du) (ORApp ru _) with OptRel-sim hs du ru
  ... | (EBox , evu , ORBox) = EBox , (EvAppBox evu , ORBox)
  OptRel-sim _ (EvAppBox _) (ORAppBox _) = EBox , (EvBox , ORBox)
  OptRel-sim hs (EvAppBox du) (ORAppLamBox ru _) with OptRel-sim hs du ru
  ... | (_ , EvLam , ())
  OptRel-sim hs (EvAppBeta du db) (ORApp ru rv) with OptRel-sim hs du ru
  ... | (ELam _ b₂ , evu , ORLam rb) =
    let (v₂ , ev₂ , rr) = OptRel-sim hs db (OptRel-substETop rv rb)
    in v₂ , (EvAppBeta evu ev₂ , rr)
  OptRel-sim hs (EvAppBeta du _) (ORAppBox ru) with OptRel-sim hs du ru
  ... | (_ , EvBox , ())
  OptRel-sim hs (EvAppBeta du db) (ORAppLamBox ru rv) with OptRel-sim hs du ru
  ... | (ELam _ b₂ , EvLam , ORLam rb) =
    OptRel-sim hs db (OptRel-substETop rv rb)
  OptRel-sim hs (EvAppNeut du nb nl) (ORApp ru rv) with OptRel-sim hs du ru
  ... | (u₂' , evu , ru') =
    EApp u₂' _ , (EvAppNeut evu (λ eq → OptRel-whnf-box (EvalE-isWhnf du) nb ru' eq)
                                (λ eq → OptRel-whnf-lam (EvalE-isWhnf du) nl ru' eq)
                 , ORApp ru' rv)
  OptRel-sim hs (EvAppNeut du nb _) (ORAppBox ru) with OptRel-sim hs du ru
  ... | (EBox , EvBox , ru') = ⊥-elim (OptRel-whnf-box (EvalE-isWhnf du) nb ru' refl)
  OptRel-sim hs (EvAppNeut du _ nl) (ORAppLamBox ru _) with OptRel-sim hs du ru
  ... | (ELam _ _ , EvLam , ru') = ⊥-elim (OptRel-whnf-lam (EvalE-isWhnf du) nl ru' refl)
  OptRel-sim hs (EvProjBox du) (ORProj ru) with OptRel-sim hs du ru
  ... | (EBox , evu , ORBox) = EBox , (EvProjBox evu , ORBox)
  OptRel-sim _ (EvProjBox _) (ORProjBox _) = EBox , (EvBox , ORBox)
  OptRel-sim hs (EvProjRec du lf df) (ORProj ru) with OptRel-sim hs du ru
  ... | (ERecCon _ fs₂ , evu , ORRecCon rfs) with OptRel-lookupIdx rfs lf
  ...   | (fld₂ , lf₂ , rfld) with OptRel-sim hs df rfld
  ...     | (v₂ , ev₂ , rv) = v₂ , (EvProjRec evu lf₂ ev₂ , rv)
  OptRel-sim hs (EvProjRec du _ _) (ORProjBox ru) with OptRel-sim hs du ru
  ... | (_ , EvBox , ())
  OptRel-sim hs (EvProjNeut du nb nr) (ORProj ru) with OptRel-sim hs du ru
  ... | (u₂' , evu , ru') =
    EProj _ u₂' _ , (EvProjNeut evu (λ eq → OptRel-whnf-box (EvalE-isWhnf du) nb ru' eq)
                                    (λ eq → OptRel-whnf-rec (EvalE-isWhnf du) nr ru' eq)
                    , ORProj ru')
  OptRel-sim hs (EvProjNeut du nb _) (ORProjBox ru) with OptRel-sim hs du ru
  ... | (EBox , EvBox , ru') = ⊥-elim (OptRel-whnf-box (EvalE-isWhnf du) nb ru' refl)
  OptRel-sim hs (EvCaseBox du) (ORCase ru _) with OptRel-sim hs du ru
  ... | (EBox , evu , ORBox) = EBox , (EvCaseBox evu , ORBox)
  OptRel-sim _ (EvCaseBox _) (ORCaseBox _) = EBox , (EvBox , ORBox)
  OptRel-sim hs (EvCaseBranch du lb ex db) (ORCase ru rbs) with OptRel-sim hs du ru
  ... | (ECon _ _ args₂ , evu , ORCon rargs) with OptRel-lookupBranch rbs lb
  ...   | (EBBranch _ r body₂ , lb₂ , ORBranch rbody) with OptRel-extESubstList r (λ where _ (_ ⟨ () ⟩)) rargs ex
  ...     | (σ₂ , ex₂ , rσ) with OptRel-sim hs db (OptRel-subst rσ rbody)
  ...       | (v₂ , ev₂ , rv) = v₂ , (EvCaseBranch evu lb₂ ex₂ ev₂ , rv)
  OptRel-sim hs (EvCaseBranch du _ _ _) (ORCaseBox ru) with OptRel-sim hs du ru
  ... | (_ , EvBox , ())
  OptRel-sim hs (EvCaseAbsurd du lb) (ORCase ru rbs) with OptRel-sim hs du ru
  ... | (ECon _ _ _ , evu , ORCon _) with OptRel-lookupBranch rbs lb
  ...   | (EBAbsurd _ _ , lb₂ , ORAbsurd) = EBox , (EvCaseAbsurd evu lb₂ , ORBox)
  OptRel-sim hs (EvCaseAbsurd du _) (ORCaseBox ru) with OptRel-sim hs du ru
  ... | (_ , EvBox , ())
  OptRel-sim hs (EvCaseNeut du nb nc) (ORCase ru rbs) with OptRel-sim hs du ru
  ... | (u₂' , evu , ru') =
    ECase _ u₂' _ , (EvCaseNeut evu (λ eq → OptRel-whnf-box (EvalE-isWhnf du) nb ru' eq)
                                    (λ eq → OptRel-whnf-con (EvalE-isWhnf du) nc ru' eq)
                    , ORCase ru' rbs)
  OptRel-sim hs (EvCaseNeut du nb _) (ORCaseBox ru) with OptRel-sim hs du ru
  ... | (EBox , EvBox , ru') = ⊥-elim (OptRel-whnf-box (EvalE-isWhnf du) nb ru' refl)

  -- | Corollary 4.5: Applying `optETerm` to every definition in a signature preserves exact literal & nullary-ctor outputs!
  @0 optMaybe : Maybe (ETerm mempty) → Maybe (ETerm mempty)
  optMaybe Nothing  = Nothing
  optMaybe (Just e) = Just (optETerm e)

  @0 optSig : ESignature → ESignature
  optSig esig f = optMaybe (esig f)

  @0 optSig-rel : (esig : ESignature) (f : NameIn defScope) → OptRelMaybe (esig f) (optSig esig f)
  optSig-rel esig f with esig f
  ... | Nothing = ORMNothing
  ... | Just e  = ORMJust (optETerm-rel e)

  @0 optETerm-preserves-lit : (esig : ESignature) (t : ETerm mempty) (lit : Literal)
                            → EvalE esig t (ELit lit) → EvalE (optSig esig) (optETerm t) (ELit lit)
  optETerm-preserves-lit esig t lit ev with OptRel-sim (optSig-rel esig) ev (optETerm-rel t)
  ... | (ELit .lit , ev' , ORLit) = ev'

  @0 optETerm-preserves-nullary : (esig : ESignature) (t : ETerm mempty) (d : NameData) (c : NameDataCon d)
                                → EvalE esig t (ECon d c []) → EvalE (optSig esig) (optETerm t) (ECon d c [])
  optETerm-preserves-nullary esig t d c ev with OptRel-sim (optSig-rel esig) ev (optETerm-rel t)
  ... | (ECon .d .c .[] , ev' , ORCon ORNil) = ev'

---------------------------------------------------------------------------------------------------
   {- Part 5: Pass 3 Constructor & Record Field-Stripping Soundness (MetaRocq `ERemoveParams`) -}
---------------------------------------------------------------------------------------------------

lookupBoolAt : List Bool → Index → Bool
lookupBoolAt []       _       = True
lookupBoolAt (b ∷ _)  Zero    = b
lookupBoolAt (_ ∷ bs) (Suc i) = lookupBoolAt bs i

boxMasked : List Bool → List (ETerm α) → List (ETerm α)
boxMasked []           args     = args
boxMasked _            []       = []
boxMasked (True  ∷ ms) (a ∷ as) = a ∷ boxMasked ms as
boxMasked (False ∷ ms) (_ ∷ as) = EBox ∷ boxMasked ms as

opaque
  unfolding ScopeThings RScope _≈ES_ extESubstKeep extESubstList maskRScope maskSingRScope extESubstMask

  -- | Theorem 5.1: Pass 3 Record Projection Remapping Soundness!
  --   For any record field mask `ms` and any kept field index `i` (`lookupBoolAt ms i ≡ True`),
  --   projecting `remapProjIdx ms i` from the stripped record `filterByMask ms fs` returns
  --   the EXACT same field as projecting `i` from the unstripped record `fs`!
  @0 remapProjIdx-correct : (ms : List Bool) (i : Index) (fs : List (ETerm α))
                          → lookupBoolAt ms i ≡ True
                          → lookupEListIdx (filterByMask ms fs) (remapProjIdx ms i) ≡ lookupEListIdx fs i
  remapProjIdx-correct []           _       _        _    = refl
  remapProjIdx-correct (True  ∷ _)  Zero    []       _    = refl
  remapProjIdx-correct (True  ∷ _)  Zero    (_ ∷ _)  _    = refl
  remapProjIdx-correct (False ∷ _)  Zero    _        ()
  remapProjIdx-correct (True  ∷ _)  (Suc _) []       _    = refl
  remapProjIdx-correct (True  ∷ ms) (Suc i) (_ ∷ fs) keep = remapProjIdx-correct ms i fs keep
  remapProjIdx-correct (False ∷ _)  (Suc _) []       _    = refl
  remapProjIdx-correct (False ∷ ms) (Suc i) (_ ∷ fs) keep = remapProjIdx-correct ms i fs keep

  @0 compESubst-cons-lift : (τ : ESubst γ δ) (σ : ESubst α γ) (ρ : ESubst α δ) (a : ETerm δ)
                          → compESubst τ σ ≈ES ρ
                          → compESubst (ESCons {x = y} τ a) (liftBindESubst {x = y} σ) ≈ES ESCons {x = y} ρ a
  compESubst-cons-lift _ _ _ _ _ _ (Zero ⟨ IsZero refl ⟩) = refl
  compESubst-cons-lift {y = y} τ σ ρ a h z (Suc n ⟨ IsSuc k ⟩) =
    trans (lookup-compESubst (ESCons {x = y} τ a) (liftBindESubst {x = y} σ) z (inThere (n ⟨ k ⟩)))
          (trans (cong (substETerm (ESCons {x = y} τ a))
                       (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
                              (lookupESubst-weaken (subBindDrop subRefl) σ z (n ⟨ k ⟩))))
                 (trans (substETerm-weaken (ESCons {x = y} τ a) (subBindDrop subRefl) (lookupESubst σ z (n ⟨ k ⟩)))
                        (trans (substETerm-ext (λ w j →
                                 trans (lookup-compESub (ESCons {x = y} τ a) (subBindDrop subRefl) w j)
                                       (trans (cong (lookupESubst (ESCons {x = y} τ a) w) (coerce-subBindDrop-subRefl j))
                                              (lookupESubst-cons-there τ a w j)))
                                               (lookupESubst σ z (n ⟨ k ⟩)))
                               (trans (sym (lookup-compESubst τ σ z (n ⟨ k ⟩)))
                                      (trans (h z (n ⟨ k ⟩))
                                             (sym (lookupESubst-cons-there ρ a z (n ⟨ k ⟩))))))))

  @0 compESubst-cons-box : (τ : ESubst γ δ) (σ : ESubst α γ) (ρ : ESubst α δ)
                         → compESubst τ σ ≈ES ρ
                         → compESubst τ (ESCons {x = y} σ EBox) ≈ES ESCons {x = y} ρ EBox
  compESubst-cons-box _ _ _ _ _ (Zero ⟨ IsZero refl ⟩) = refl
  compESubst-cons-box {y = y} τ σ ρ h z (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupESubst-cons-there (compESubst τ σ) EBox z (n ⟨ k ⟩))
          (trans (h z (n ⟨ k ⟩))
                 (sym (lookupESubst-cons-there ρ EBox z (n ⟨ k ⟩))))

  @0 extESubstKeep-list-comp :
      (r : Singleton rβ) (τ : ESubst γ δ) (σ : ESubst α γ) (ρ : ESubst α δ) (args : List (ETerm δ))
      (τ' : ESubst (γ ◂▸ rβ) δ) (σ0 : ESubst (α ◂▸ rβ) δ)
    → compESubst τ σ ≈ES ρ
    → extESubstList r τ args ≡ Just τ'
    → extESubstList r ρ args ≡ Just σ0
    → compESubst τ' (extESubstKeep r σ) ≈ES σ0
  extESubstKeep-list-comp ([] ⟨ refl ⟩) _ _ _ [] _ _ h e1 e2 with just-inj e1 | just-inj e2
  ... | refl | refl = h
  extESubstKeep-list-comp ([] ⟨ refl ⟩) _ _ _ (_ ∷ _) _ _ _ () _
  extESubstKeep-list-comp ((Erased _ ∷ _) ⟨ refl ⟩) _ _ _ [] _ _ _ () _
  extESubstKeep-list-comp ((Erased y ∷ s) ⟨ refl ⟩) τ σ ρ (a ∷ as) τ' σ0 h e1 e2 =
    extESubstKeep-list-comp (s ⟨ refl ⟩) (ESCons {x = y} τ a) (liftBindESubst {x = y} σ) (ESCons {x = y} ρ a) as τ' σ0
      (compESubst-cons-lift τ σ ρ a h) e1 e2

  @0 extESubstMask-list-comp :
      (rF : Singleton rβ) (ms : List Bool) (τ : ESubst γ δ) (σ : ESubst α γ) (ρ : ESubst α δ) (args : List (ETerm δ))
      (τ' : ESubst (γ ◂▸ maskRScope ms rβ) δ) (σ0 : ESubst (α ◂▸ rβ) δ)
    → compESubst τ σ ≈ES ρ
    → extESubstList (maskSingRScope ms rF) τ (filterByMask ms args) ≡ Just τ'
    → extESubstList rF ρ (boxMasked ms args) ≡ Just σ0
    → compESubst τ' (extESubstMask rF ms σ) ≈ES σ0
  extESubstMask-list-comp ([] ⟨ refl ⟩) [] _ _ _ [] _ _ h e1 e2 with just-inj e1 | just-inj e2
  ... | refl | refl = h
  extESubstMask-list-comp ([] ⟨ refl ⟩) [] _ _ _ (_ ∷ _) _ _ _ () _
  extESubstMask-list-comp ([] ⟨ refl ⟩) (True ∷ _) _ _ _ [] _ _ h e1 e2 with just-inj e1 | just-inj e2
  ... | refl | refl = h
  extESubstMask-list-comp ([] ⟨ refl ⟩) (True ∷ _) _ _ _ (_ ∷ _) _ _ _ () _
  extESubstMask-list-comp ([] ⟨ refl ⟩) (False ∷ _) _ _ _ [] _ _ h e1 e2 with just-inj e1 | just-inj e2
  ... | refl | refl = h
  extESubstMask-list-comp ([] ⟨ refl ⟩) (False ∷ _) _ _ _ (_ ∷ _) _ _ _ _ ()
  extESubstMask-list-comp ((Erased y ∷ s) ⟨ refl ⟩) [] τ σ ρ args τ' σ0 h e1 e2 =
    extESubstKeep-list-comp ((Erased y ∷ s) ⟨ refl ⟩) τ σ ρ args τ' σ0 h e1 e2
  extESubstMask-list-comp ((Erased _ ∷ _) ⟨ refl ⟩) (True ∷ _) _ _ _ [] _ _ _ () _
  extESubstMask-list-comp ((Erased y ∷ s) ⟨ refl ⟩) (True ∷ ms) τ σ ρ (a ∷ as) τ' σ0 h e1 e2 =
    extESubstMask-list-comp (s ⟨ refl ⟩) ms (ESCons {x = y} τ a) (liftBindESubst {x = y} σ) (ESCons {x = y} ρ a) as τ' σ0
      (compESubst-cons-lift τ σ ρ a h) e1 e2
  extESubstMask-list-comp ((Erased _ ∷ _) ⟨ refl ⟩) (False ∷ _) _ _ _ [] _ _ _ _ ()
  extESubstMask-list-comp ((Erased y ∷ s) ⟨ refl ⟩) (False ∷ ms) τ σ ρ (_ ∷ as) τ' σ0 h e1 e2 =
    extESubstMask-list-comp (s ⟨ refl ⟩) ms τ (ESCons {x = y} σ EBox) (ESCons {x = y} ρ EBox) as τ' σ0
      (compESubst-cons-box τ σ ρ h) e1 e2

  -- | Theorem 5.2: Pass 3 Constructor Field-Stripping Substitution Correctness (`ERemoveParams` analogue)!
  --   Matching a stripped constructor `filterByMask ms args` against a compacted `EBBranch`
  --   produces the EXACT same substituted branch body as matching the unstripped constructor
  --   whose erased fields hold `EBox`!
  @0 extESubstMask-correct :
      (rF : Singleton rβ) (ms : List Bool) (args : List (ETerm mempty))
      (τ' : ESubst (mempty ◂▸ maskRScope ms rβ) mempty)
      (σ0 : ESubst (mempty ◂▸ rβ) mempty)
    → extESubstList (maskSingRScope ms rF) ESNil (filterByMask ms args) ≡ Just τ'
    → extESubstList rF ESNil (boxMasked ms args) ≡ Just σ0
    → (body : ETerm (mempty ◂▸ rβ))
    → substETerm τ' (substETerm (extESubstMask rF ms (ESWk subRefl)) body) ≡ substETerm σ0 body
  extESubstMask-correct rF ms args τ' σ0 e1 e2 body =
    trans (substETerm-comp τ' (extESubstMask rF ms (ESWk subRefl)) body)
          (substETerm-ext (extESubstMask-list-comp rF ms ESNil (ESWk subRefl) ESNil args τ' σ0 (λ where _ (_ ⟨ () ⟩)) e1 e2) body)
