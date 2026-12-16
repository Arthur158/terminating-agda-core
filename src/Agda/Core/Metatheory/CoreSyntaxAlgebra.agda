{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory Stage 3A (Part 1): Complete Agda Core Weakening & Substitution Algebra.
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}` — every theorem is proved
--   constructively and verified natively by Agda!
--
--   Covers ALL 7 mutually-defined Core syntactic classes (`Term`, `TermS`, `Sort`, `Type`,
--   `Branch`, `Branches`, `Telescope`):
--     Theorem 1.1: `weakenTerm-id`        (`weakenTerm subRefl t ≡ t`)
--     Theorem 1.2: `weakenTerm-comp`      (`weakenTerm q (weakenTerm p t) ≡ weakenTerm (subTrans p q) t`)
--     Theorem 1.3: `substTerm-ext`        (`σ₁ ≈S σ₂ → substTerm σ₁ t ≡ substTerm σ₂ t`)
--     Theorem 1.4: `substTerm-subToSubst` (`substTerm (subToSubst r p) t ≡ weakenTerm p t`)
--                  & `substTerm-id`       (`substTerm (idSubst r) t ≡ t`)
--     Theorem 1.5: `weakenTerm-subst`     (`weakenTerm p (substTerm σ t) ≡ substTerm (weakenSubst p σ) t`)
--     Theorem 1.6: `substTerm-weaken`     (`substTerm σ (weakenTerm p t) ≡ substTerm (compSubSubst r p σ) t`)
--     Theorem 1.7: `substTerm-comp`       (`substTerm τ (substTerm σ t) ≡ substTerm (composeSubst σ τ) t`)
--     Corollary 1.8: `substTop-comm`      (`substTerm σ (substTop r u b) ≡ substTop r' (substTerm σ u) (substTerm (liftBindSubst σ) b)`)
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.ErasedCorrectness

module Agda.Core.Metatheory.CoreSyntaxAlgebra
    {{@0 globals : Globals}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z   : Name
  @0 α β γ δ : Scope Name
  @0 rβ rγ   : RScope Name
  @0 d       : NameData
  @0 c       : NameDataCon d
  @0 cs      : RScope (NameDataCon d)

opaque
  unfolding ScopeThings RScope extScope subToSubst substExtScopeKeep

  -------------------------------------------------------------------------------------------------
                            {- Weakening Congruence, Identity, & Composition -}
  -------------------------------------------------------------------------------------------------

  @0 weakenTerm-cong     : ∀ {p q : α ⊆ β} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ coerce q k) → (t : Term α) → weakenTerm p t ≡ weakenTerm q t
  @0 weakenTermS-cong    : ∀ {p q : α ⊆ β} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ coerce q k) → (ts : TermS α rβ) → weakenTermS p ts ≡ weakenTermS q ts
  @0 weakenSort-cong     : ∀ {p q : α ⊆ β} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ coerce q k) → (s : Sort α) → weakenSort p s ≡ weakenSort q s
  @0 weakenType-cong     : ∀ {p q : α ⊆ β} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ coerce q k) → (a : Type α) → weakenType p a ≡ weakenType q a
  @0 weakenBranch-cong   : ∀ {p q : α ⊆ β} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ coerce q k) → (b : Branch α {d = d} c) → weakenBranch p b ≡ weakenBranch q b
  @0 weakenBranches-cong : ∀ {p q : α ⊆ β} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ coerce q k) → (bs : Branches α d cs) → weakenBranches p bs ≡ weakenBranches q bs

  weakenTerm-cong h (TVar (⟨ w ⟩ k))   = cong (λ k' → TVar (⟨ w ⟩ k')) (h k)
  weakenTerm-cong _ (TDef _)           = refl
  weakenTerm-cong h (TData d ps is)    = cong₂ (TData d) (weakenTermS-cong h ps) (weakenTermS-cong h is)
  weakenTerm-cong h (TRec rn ps)       = cong (TRec rn) (weakenTermS-cong h ps)
  weakenTerm-cong h (TDataCon c vs)    = cong (TDataCon c) (weakenTermS-cong h vs)
  weakenTerm-cong h (TRecCon rn vs)    = cong (TRecCon rn) (weakenTermS-cong h vs)
  weakenTerm-cong h (TLam w b)         = cong (TLam w) (weakenTerm-cong (coerce-subBindKeep-cong h) b)
  weakenTerm-cong h (TApp u v)         = cong₂ TApp (weakenTerm-cong h u) (weakenTerm-cong h v)
  weakenTerm-cong h (TProj u f)        = cong (λ u' → TProj u' f) (weakenTerm-cong h u)
  weakenTerm-cong h (TCase d r u bs m) =
    cong₃ (TCase d r) (weakenTerm-cong h u) (weakenBranches-cong h bs)
          (weakenType-cong (coerce-subBindKeep-cong (coerce-subExtScopeKeep-cong r h)) m)
    where
      @0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂}
               → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
      cong₃ _ refl refl refl = refl
  weakenTerm-cong h (TPi q w a b)      = cong₂ (TPi q w) (weakenType-cong h a) (weakenType-cong (coerce-subBindKeep-cong h) b)
  weakenTerm-cong h (TSort s)          = cong TSort (weakenSort-cong h s)
  weakenTerm-cong _ TLevel             = refl
  weakenTerm-cong _ TLZero             = refl
  weakenTerm-cong h (TLSuc l)          = cong TLSuc (weakenTerm-cong h l)
  weakenTerm-cong h (TLMax l1 l2)      = cong₂ TLMax (weakenTerm-cong h l1) (weakenTerm-cong h l2)
  weakenTerm-cong _ (TPrimTy _)        = refl
  weakenTerm-cong _ (TLit _)           = refl
  weakenTerm-cong h (TLet w u v)       = cong₂ (TLet w) (weakenTerm-cong h u) (weakenTerm-cong (coerce-subBindKeep-cong h) v)
  weakenTerm-cong h (TAnn u a)         = cong₂ TAnn (weakenTerm-cong h u) (weakenType-cong h a)

  weakenTermS-cong _ TSNil         = refl
  weakenTermS-cong h (TSCons u us) = cong₂ TSCons (weakenTerm-cong h u) (weakenTermS-cong h us)

  weakenSort-cong h (STyp l)     = cong STyp (weakenTerm-cong h l)
  weakenSort-cong h (SProp l)    = cong SProp (weakenTerm-cong h l)
  weakenSort-cong h (SSSet l)    = cong SSSet (weakenTerm-cong h l)
  weakenSort-cong _ (SInf _)     = refl
  weakenSort-cong _ (SPropInf _) = refl
  weakenSort-cong _ (SSSetInf _) = refl

  weakenType-cong h (El s t) = cong₂ El (weakenSort-cong h s) (weakenTerm-cong h t)

  weakenBranch-cong h (BBranch rc r b) = cong (BBranch rc r) (weakenTerm-cong (coerce-subExtScopeKeep-cong r h) b)
  weakenBranch-cong _ (BAbsurd _ _)    = refl

  weakenBranches-cong _ BsNil         = refl
  weakenBranches-cong h (BsCons b bs) = cong₂ BsCons (weakenBranch-cong h b) (weakenBranches-cong h bs)

  @0 weakenTel-cong : ∀ {p q : α ⊆ β} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ coerce q k) → (tel : Telescope α rβ) → weakenTel p tel ≡ weakenTel q tel
  weakenTel-cong _ EmptyTel              = refl
  weakenTel-cong h (ExtendTel q w a tel) = cong₂ (ExtendTel q w) (weakenType-cong h a) (weakenTel-cong (coerce-subBindKeep-cong h) tel)

  -- | Theorem 1.1: Identity weakening on Core `Term` / `TermS` / `Sort` / `Type` / `Branch` / `Branches` / `Telescope`.
  @0 weakenTerm-id-gen     : ∀ {p : α ⊆ α} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ k) → (t : Term α) → weakenTerm p t ≡ t
  @0 weakenTermS-id-gen    : ∀ {p : α ⊆ α} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ k) → (ts : TermS α rβ) → weakenTermS p ts ≡ ts
  @0 weakenSort-id-gen     : ∀ {p : α ⊆ α} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ k) → (s : Sort α) → weakenSort p s ≡ s
  @0 weakenType-id-gen     : ∀ {p : α ⊆ α} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ k) → (a : Type α) → weakenType p a ≡ a
  @0 weakenBranch-id-gen   : ∀ {p : α ⊆ α} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ k) → (b : Branch α {d = d} c) → weakenBranch p b ≡ b
  @0 weakenBranches-id-gen : ∀ {p : α ⊆ α} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ k) → (bs : Branches α d cs) → weakenBranches p bs ≡ bs

  weakenTerm-id-gen h (TVar (⟨ w ⟩ k))   = cong (λ k' → TVar (⟨ w ⟩ k')) (h k)
  weakenTerm-id-gen _ (TDef _)           = refl
  weakenTerm-id-gen h (TData d ps is)    = cong₂ (TData d) (weakenTermS-id-gen h ps) (weakenTermS-id-gen h is)
  weakenTerm-id-gen h (TRec rn ps)       = cong (TRec rn) (weakenTermS-id-gen h ps)
  weakenTerm-id-gen h (TDataCon c vs)    = cong (TDataCon c) (weakenTermS-id-gen h vs)
  weakenTerm-id-gen h (TRecCon rn vs)    = cong (TRecCon rn) (weakenTermS-id-gen h vs)
  weakenTerm-id-gen h (TLam w b)         = cong (TLam w) (weakenTerm-id-gen (coerce-subBindKeep-id h) b)
  weakenTerm-id-gen h (TApp u v)         = cong₂ TApp (weakenTerm-id-gen h u) (weakenTerm-id-gen h v)
  weakenTerm-id-gen h (TProj u f)        = cong (λ u' → TProj u' f) (weakenTerm-id-gen h u)
  weakenTerm-id-gen h (TCase d r u bs m) =
    cong₃ (TCase d r) (weakenTerm-id-gen h u) (weakenBranches-id-gen h bs)
          (weakenType-id-gen (coerce-subBindKeep-id (coerce-subExtScopeKeep-id r h)) m)
    where
      @0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂}
               → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
      cong₃ _ refl refl refl = refl
  weakenTerm-id-gen h (TPi q w a b)      = cong₂ (TPi q w) (weakenType-id-gen h a) (weakenType-id-gen (coerce-subBindKeep-id h) b)
  weakenTerm-id-gen h (TSort s)          = cong TSort (weakenSort-id-gen h s)
  weakenTerm-id-gen _ TLevel             = refl
  weakenTerm-id-gen _ TLZero             = refl
  weakenTerm-id-gen h (TLSuc l)          = cong TLSuc (weakenTerm-id-gen h l)
  weakenTerm-id-gen h (TLMax l1 l2)      = cong₂ TLMax (weakenTerm-id-gen h l1) (weakenTerm-id-gen h l2)
  weakenTerm-id-gen _ (TPrimTy _)        = refl
  weakenTerm-id-gen _ (TLit _)           = refl
  weakenTerm-id-gen h (TLet w u v)       = cong₂ (TLet w) (weakenTerm-id-gen h u) (weakenTerm-id-gen (coerce-subBindKeep-id h) v)
  weakenTerm-id-gen h (TAnn u a)         = cong₂ TAnn (weakenTerm-id-gen h u) (weakenType-id-gen h a)

  weakenTermS-id-gen _ TSNil         = refl
  weakenTermS-id-gen h (TSCons u us) = cong₂ TSCons (weakenTerm-id-gen h u) (weakenTermS-id-gen h us)

  weakenSort-id-gen h (STyp l)     = cong STyp (weakenTerm-id-gen h l)
  weakenSort-id-gen h (SProp l)    = cong SProp (weakenTerm-id-gen h l)
  weakenSort-id-gen h (SSSet l)    = cong SSSet (weakenTerm-id-gen h l)
  weakenSort-id-gen _ (SInf _)     = refl
  weakenSort-id-gen _ (SPropInf _) = refl
  weakenSort-id-gen _ (SSSetInf _) = refl

  weakenType-id-gen h (El s t) = cong₂ El (weakenSort-id-gen h s) (weakenTerm-id-gen h t)

  weakenBranch-id-gen h (BBranch rc r b) = cong (BBranch rc r) (weakenTerm-id-gen (coerce-subExtScopeKeep-id r h) b)
  weakenBranch-id-gen _ (BAbsurd _ _)    = refl

  weakenBranches-id-gen _ BsNil         = refl
  weakenBranches-id-gen h (BsCons b bs) = cong₂ BsCons (weakenBranch-id-gen h b) (weakenBranches-id-gen h bs)

  @0 weakenTerm-id : (t : Term α) → weakenTerm subRefl t ≡ t
  weakenTerm-id = weakenTerm-id-gen coerce-subRefl

  @0 weakenType-id : (a : Type α) → weakenType subRefl a ≡ a
  weakenType-id = weakenType-id-gen coerce-subRefl

  @0 weakenSort-id : (s : Sort α) → weakenSort subRefl s ≡ s
  weakenSort-id = weakenSort-id-gen coerce-subRefl

  @0 weakenTel-id-gen : ∀ {p : α ⊆ α} → (∀ {@0 w} (k : w ∈ α) → coerce p k ≡ k) → (tel : Telescope α rβ) → weakenTel p tel ≡ tel
  weakenTel-id-gen _ EmptyTel              = refl
  weakenTel-id-gen h (ExtendTel q w a tel) = cong₂ (ExtendTel q w) (weakenType-id-gen h a) (weakenTel-id-gen (coerce-subBindKeep-id h) tel)

  @0 weakenTel-id : (tel : Telescope α rβ) → weakenTel subRefl tel ≡ tel
  weakenTel-id = weakenTel-id-gen coerce-subRefl

  -- | Theorem 1.2: Composition of weakenings on Core `Term` / `TermS` / `Sort` / `Type` / `Branch` / `Branches` / `Telescope`.
  @0 weakenTerm-comp     : (p : α ⊆ β) (q : β ⊆ γ) (t : Term α) → weakenTerm q (weakenTerm p t) ≡ weakenTerm (subTrans p q) t
  @0 weakenTermS-comp    : (p : α ⊆ β) (q : β ⊆ γ) (ts : TermS α rβ) → weakenTermS q (weakenTermS p ts) ≡ weakenTermS (subTrans p q) ts
  @0 weakenSort-comp     : (p : α ⊆ β) (q : β ⊆ γ) (s : Sort α) → weakenSort q (weakenSort p s) ≡ weakenSort (subTrans p q) s
  @0 weakenType-comp     : (p : α ⊆ β) (q : β ⊆ γ) (a : Type α) → weakenType q (weakenType p a) ≡ weakenType (subTrans p q) a
  @0 weakenBranch-comp   : (p : α ⊆ β) (q : β ⊆ γ) (b : Branch α {d = d} c) → weakenBranch q (weakenBranch p b) ≡ weakenBranch (subTrans p q) b
  @0 weakenBranches-comp : (p : α ⊆ β) (q : β ⊆ γ) (bs : Branches α d cs) → weakenBranches q (weakenBranches p bs) ≡ weakenBranches (subTrans p q) bs

  weakenTerm-comp p q (TVar (⟨ w ⟩ k))   = cong (λ k' → TVar (⟨ w ⟩ k')) (coerce-subTrans p q k)
  weakenTerm-comp _ _ (TDef _)           = refl
  weakenTerm-comp p q (TData d ps is)    = cong₂ (TData d) (weakenTermS-comp p q ps) (weakenTermS-comp p q is)
  weakenTerm-comp p q (TRec rn ps)       = cong (TRec rn) (weakenTermS-comp p q ps)
  weakenTerm-comp p q (TDataCon c vs)    = cong (TDataCon c) (weakenTermS-comp p q vs)
  weakenTerm-comp p q (TRecCon rn vs)    = cong (TRecCon rn) (weakenTermS-comp p q vs)
  weakenTerm-comp p q (TLam w b)         =
    cong (TLam w) (trans (weakenTerm-comp (subBindKeep p) (subBindKeep q) b)
                         (weakenTerm-cong (λ {w'} k → coerce-subBindKeep-subTrans p q w' k) b))
  weakenTerm-comp p q (TApp u v)         = cong₂ TApp (weakenTerm-comp p q u) (weakenTerm-comp p q v)
  weakenTerm-comp p q (TProj u f)        = cong (λ u' → TProj u' f) (weakenTerm-comp p q u)
  weakenTerm-comp p q (TCase d r u bs m) =
    cong₃ (TCase d r) (weakenTerm-comp p q u) (weakenBranches-comp p q bs)
          (trans (weakenType-comp (subBindKeep (subExtScopeKeep r p)) (subBindKeep (subExtScopeKeep r q)) m)
                 (trans (weakenType-cong (λ {w'} k → coerce-subBindKeep-subTrans (subExtScopeKeep r p) (subExtScopeKeep r q) w' k) m)
                        (weakenType-cong (coerce-subBindKeep-cong (λ {w'} k → coerce-subExtScopeKeep-subTrans r p q w' k)) m)))
    where
      @0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂}
               → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
      cong₃ _ refl refl refl = refl
  weakenTerm-comp p q (TPi qt w a b)     =
    cong₂ (TPi qt w) (weakenType-comp p q a)
          (trans (weakenType-comp (subBindKeep p) (subBindKeep q) b)
                 (weakenType-cong (λ {w'} k → coerce-subBindKeep-subTrans p q w' k) b))
  weakenTerm-comp p q (TSort s)          = cong TSort (weakenSort-comp p q s)
  weakenTerm-comp _ _ TLevel             = refl
  weakenTerm-comp _ _ TLZero             = refl
  weakenTerm-comp p q (TLSuc l)          = cong TLSuc (weakenTerm-comp p q l)
  weakenTerm-comp p q (TLMax l1 l2)      = cong₂ TLMax (weakenTerm-comp p q l1) (weakenTerm-comp p q l2)
  weakenTerm-comp _ _ (TPrimTy _)        = refl
  weakenTerm-comp _ _ (TLit _)           = refl
  weakenTerm-comp p q (TLet w u v)       =
    cong₂ (TLet w) (weakenTerm-comp p q u)
          (trans (weakenTerm-comp (subBindKeep p) (subBindKeep q) v)
                 (weakenTerm-cong (λ {w'} k → coerce-subBindKeep-subTrans p q w' k) v))
  weakenTerm-comp p q (TAnn u a)         = cong₂ TAnn (weakenTerm-comp p q u) (weakenType-comp p q a)

  weakenTermS-comp _ _ TSNil         = refl
  weakenTermS-comp p q (TSCons u us) = cong₂ TSCons (weakenTerm-comp p q u) (weakenTermS-comp p q us)

  weakenSort-comp p q (STyp l)     = cong STyp (weakenTerm-comp p q l)
  weakenSort-comp p q (SProp l)    = cong SProp (weakenTerm-comp p q l)
  weakenSort-comp p q (SSSet l)    = cong SSSet (weakenTerm-comp p q l)
  weakenSort-comp _ _ (SInf _)     = refl
  weakenSort-comp _ _ (SPropInf _) = refl
  weakenSort-comp _ _ (SSSetInf _) = refl

  weakenType-comp p q (El s t) = cong₂ El (weakenSort-comp p q s) (weakenTerm-comp p q t)

  weakenBranch-comp p q (BBranch rc r b) =
    cong (BBranch rc r)
         (trans (weakenTerm-comp (subExtScopeKeep r p) (subExtScopeKeep r q) b)
                (weakenTerm-cong (λ {w'} k → coerce-subExtScopeKeep-subTrans r p q w' k) b))
  weakenBranch-comp _ _ (BAbsurd _ _) = refl

  weakenBranches-comp _ _ BsNil         = refl
  weakenBranches-comp p q (BsCons b bs) = cong₂ BsCons (weakenBranch-comp p q b) (weakenBranches-comp p q bs)

  @0 weakenTel-comp : (p : α ⊆ β) (q : β ⊆ γ) (tel : Telescope α rβ) → weakenTel q (weakenTel p tel) ≡ weakenTel (subTrans p q) tel
  weakenTel-comp _ _ EmptyTel              = refl
  weakenTel-comp p q (ExtendTel qt w a tel) =
    cong₂ (ExtendTel qt w) (weakenType-comp p q a)
          (trans (weakenTel-comp (subBindKeep p) (subBindKeep q) tel)
                 (weakenTel-cong (λ {w'} k → coerce-subBindKeep-subTrans p q w' k) tel))

  -------------------------------------------------------------------------------------------------
                         {- Substitution Extensionality, Identity, & Composition -}
  -------------------------------------------------------------------------------------------------

  @0 _≈S_ : (α ⇒ β) → (α ⇒ β) → Set
  _≈S_ {α = α} σ₁ σ₂ = ∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ₁ w k ≡ lookupSubst σ₂ w k
  infix 4 _≈S_

  @0 lookupSubst-cons-there-c : (σ : α ⇒ β) (u : Term β) (@0 w : Name) (k : w ∈ α)
                              → lookupSubst (σ ▹ y ↦ u) w (inThere k) ≡ lookupSubst σ w k
  lookupSubst-cons-there-c _ _ _ (Zero  ⟨ IsZero refl ⟩) = refl
  lookupSubst-cons-there-c _ _ _ (Suc _ ⟨ IsSuc _ ⟩)     = refl

  @0 lookupSubst-weaken-c : (p : β ⊆ γ) (σ : α ⇒ β) (@0 w : Name) (k : w ∈ α)
                          → lookupSubst (weakenSubst p σ) w k ≡ weakenTerm p (lookupSubst σ w k)
  lookupSubst-weaken-c _ SNil        _ (_ ⟨ () ⟩)
  lookupSubst-weaken-c _ (SCons _ _) _ (Zero ⟨ IsZero refl ⟩) = refl
  lookupSubst-weaken-c p (SCons σ u) w (Suc n ⟨ IsSuc k ⟩)    =
    trans (lookupSubst-cons-there-c (weakenSubst p σ) (weakenTerm p u) w (n ⟨ k ⟩))
          (trans (lookupSubst-weaken-c p σ w (n ⟨ k ⟩))
                 (cong (weakenTerm p) (sym (lookupSubst-cons-there-c σ u w (n ⟨ k ⟩)))))

  @0 liftBindSubst-ext : {σ₁ σ₂ : α ⇒ β} → σ₁ ≈S σ₂
                       → liftBindSubst {x = x} {y = y} σ₁ ≈S liftBindSubst {x = x} {y = y} σ₂
  liftBindSubst-ext _ _ (Zero ⟨ IsZero refl ⟩) = refl
  liftBindSubst-ext {y = y} {σ₁ = σ₁} {σ₂ = σ₂} h w (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ₁) (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))
          (trans (lookupSubst-weaken-c (subBindDrop subRefl) σ₁ w (n ⟨ k ⟩))
                 (trans (cong (weakenTerm (subBindDrop subRefl)) (h w (n ⟨ k ⟩)))
                        (trans (sym (lookupSubst-weaken-c (subBindDrop subRefl) σ₂ w (n ⟨ k ⟩)))
                               (sym (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ₂) (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))))))

  @0 substExtScopeKeep-ext : (r : Singleton rβ) {σ₁ σ₂ : α ⇒ β} → σ₁ ≈S σ₂
                           → substExtScopeKeep r σ₁ ≈S substExtScopeKeep r σ₂
  substExtScopeKeep-ext ([] ⟨ refl ⟩) h = h
  substExtScopeKeep-ext ((Erased _ ∷ s) ⟨ refl ⟩) {σ₁ = σ₁} {σ₂ = σ₂} h =
    substExtScopeKeep-ext (s ⟨ refl ⟩) (liftBindSubst-ext {σ₁ = σ₁} {σ₂ = σ₂} h)

  -- | Theorem 1.3: Pointwise extensionality of Core `substTerm` / `substTermS` / `substSort` / `substType` / `substBranch` / `substBranches` / `substTelescope`.
  @0 substTerm-ext     : {σ₁ σ₂ : α ⇒ β} → σ₁ ≈S σ₂ → (t : Term α) → substTerm σ₁ t ≡ substTerm σ₂ t
  @0 substTermS-ext    : {σ₁ σ₂ : α ⇒ β} → σ₁ ≈S σ₂ → (ts : TermS α rβ) → substTermS σ₁ ts ≡ substTermS σ₂ ts
  @0 substSort-ext     : {σ₁ σ₂ : α ⇒ β} → σ₁ ≈S σ₂ → (s : Sort α) → substSort σ₁ s ≡ substSort σ₂ s
  @0 substType-ext     : {σ₁ σ₂ : α ⇒ β} → σ₁ ≈S σ₂ → (a : Type α) → substType σ₁ a ≡ substType σ₂ a
  @0 substBranch-ext   : {σ₁ σ₂ : α ⇒ β} → σ₁ ≈S σ₂ → (b : Branch α {d = d} c) → substBranch σ₁ b ≡ substBranch σ₂ b
  @0 substBranches-ext : {σ₁ σ₂ : α ⇒ β} → σ₁ ≈S σ₂ → (bs : Branches α d cs) → substBranches σ₁ bs ≡ substBranches σ₂ bs

  substTerm-ext h (TVar (⟨ w ⟩ k))   = h w k
  substTerm-ext _ (TDef _)           = refl
  substTerm-ext h (TData d ps is)    = cong₂ (TData d) (substTermS-ext h ps) (substTermS-ext h is)
  substTerm-ext h (TRec rn ps)       = cong (TRec rn) (substTermS-ext h ps)
  substTerm-ext h (TDataCon c vs)    = cong (TDataCon c) (substTermS-ext h vs)
  substTerm-ext h (TRecCon rn vs)    = cong (TRecCon rn) (substTermS-ext h vs)
  substTerm-ext {σ₁ = σ₁} {σ₂ = σ₂} h (TLam w b) =
    cong (TLam w) (substTerm-ext (liftBindSubst-ext {σ₁ = σ₁} {σ₂ = σ₂} h) b)
  substTerm-ext h (TApp u v)         = cong₂ TApp (substTerm-ext h u) (substTerm-ext h v)
  substTerm-ext h (TProj u f)        = cong (λ u' → TProj u' f) (substTerm-ext h u)
  substTerm-ext {σ₁ = σ₁} {σ₂ = σ₂} h (TCase d r u bs m) =
    cong₃ (TCase d r) (substTerm-ext h u) (substBranches-ext h bs)
          (substType-ext (liftBindSubst-ext {σ₁ = substExtScopeKeep r σ₁} {σ₂ = substExtScopeKeep r σ₂}
                                            (substExtScopeKeep-ext r {σ₁ = σ₁} {σ₂ = σ₂} h)) m)
    where
      @0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂}
               → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
      cong₃ _ refl refl refl = refl
  substTerm-ext {σ₁ = σ₁} {σ₂ = σ₂} h (TPi q w a b) =
    cong₂ (TPi q w) (substType-ext h a) (substType-ext (liftBindSubst-ext {σ₁ = σ₁} {σ₂ = σ₂} h) b)
  substTerm-ext h (TSort s)          = cong TSort (substSort-ext h s)
  substTerm-ext _ TLevel             = refl
  substTerm-ext _ TLZero             = refl
  substTerm-ext h (TLSuc l)          = cong TLSuc (substTerm-ext h l)
  substTerm-ext h (TLMax l1 l2)      = cong₂ TLMax (substTerm-ext h l1) (substTerm-ext h l2)
  substTerm-ext _ (TPrimTy _)        = refl
  substTerm-ext _ (TLit _)           = refl
  substTerm-ext {σ₁ = σ₁} {σ₂ = σ₂} h (TLet w u v) =
    cong₂ (TLet w) (substTerm-ext h u) (substTerm-ext (liftBindSubst-ext {σ₁ = σ₁} {σ₂ = σ₂} h) v)
  substTerm-ext h (TAnn u a)         = cong₂ TAnn (substTerm-ext h u) (substType-ext h a)

  substTermS-ext _ TSNil         = refl
  substTermS-ext h (TSCons u us) = cong₂ TSCons (substTerm-ext h u) (substTermS-ext h us)

  substSort-ext h (STyp l)     = cong STyp (substTerm-ext h l)
  substSort-ext h (SProp l)    = cong SProp (substTerm-ext h l)
  substSort-ext h (SSSet l)    = cong SSSet (substTerm-ext h l)
  substSort-ext _ (SInf _)     = refl
  substSort-ext _ (SPropInf _) = refl
  substSort-ext _ (SSSetInf _) = refl

  substType-ext h (El s t) = cong₂ El (substSort-ext h s) (substTerm-ext h t)

  substBranch-ext {σ₁ = σ₁} {σ₂ = σ₂} h (BBranch rc r b) =
    cong (BBranch rc r) (substTerm-ext (substExtScopeKeep-ext r {σ₁ = σ₁} {σ₂ = σ₂} h) b)
  substBranch-ext _ (BAbsurd _ _) = refl

  substBranches-ext _ BsNil         = refl
  substBranches-ext h (BsCons b bs) = cong₂ BsCons (substBranch-ext h b) (substBranches-ext h bs)

  @0 substTelescope-ext : {σ₁ σ₂ : α ⇒ β} → σ₁ ≈S σ₂ → (tel : Telescope α rβ) → substTelescope σ₁ tel ≡ substTelescope σ₂ tel
  substTelescope-ext _ EmptyTel = refl
  substTelescope-ext {σ₁ = σ₁} {σ₂ = σ₂} h (ExtendTel q w a tel) =
    cong₂ (ExtendTel q w) (substType-ext h a) (substTelescope-ext (liftBindSubst-ext {σ₁ = σ₁} {σ₂ = σ₂} h) tel)

  -- | Theorem 1.4: `subToSubst r p` acts identically to `weakenTerm p`, and `idSubst r` is the identity substitution!
  @0 lookup-subToSubst : (r : Singleton α) (p : α ⊆ β) (@0 w : Name) (k : w ∈ α)
                       → lookupSubst (subToSubst r p) w k ≡ TVar (⟨ w ⟩ coerce p k)
  lookup-subToSubst ([] ⟨ refl ⟩) _ _ (_ ⟨ () ⟩)
  lookup-subToSubst ((Erased _ ∷ _) ⟨ refl ⟩) _ _ (Zero ⟨ IsZero refl ⟩) = refl
  lookup-subToSubst ((Erased y ∷ α') ⟨ refl ⟩) p w (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupSubst-cons-there-c (subToSubst (α' ⟨ refl ⟩) (joinSubLeft (sing _) p)) (TVar (⟨ y ⟩ coerce p inHere)) w (n ⟨ k ⟩))
          (trans (lookup-subToSubst (α' ⟨ refl ⟩) (joinSubLeft (sing _) p) w (n ⟨ k ⟩))
                 (cong (λ j → TVar (⟨ w ⟩ j))
                       (trans (sym (coerce-subTrans (subBindDrop {y = y} subRefl) p (n ⟨ k ⟩)))
                              (cong (coerce p) (coerce-subBindDrop-subRefl {y = y} (n ⟨ k ⟩))))))

  @0 substTerm-subToSubst-gen     : ∀ {σ : α ⇒ β} {p : α ⊆ β} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w k ≡ TVar (⟨ w ⟩ coerce p k)) → (t : Term α) → substTerm σ t ≡ weakenTerm p t
  @0 substTermS-subToSubst-gen    : ∀ {σ : α ⇒ β} {p : α ⊆ β} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w k ≡ TVar (⟨ w ⟩ coerce p k)) → (ts : TermS α rβ) → substTermS σ ts ≡ weakenTermS p ts
  @0 substSort-subToSubst-gen     : ∀ {σ : α ⇒ β} {p : α ⊆ β} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w k ≡ TVar (⟨ w ⟩ coerce p k)) → (s : Sort α) → substSort σ s ≡ weakenSort p s
  @0 substType-subToSubst-gen     : ∀ {σ : α ⇒ β} {p : α ⊆ β} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w k ≡ TVar (⟨ w ⟩ coerce p k)) → (a : Type α) → substType σ a ≡ weakenType p a
  @0 substBranch-subToSubst-gen   : ∀ {σ : α ⇒ β} {p : α ⊆ β} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w k ≡ TVar (⟨ w ⟩ coerce p k)) → (b : Branch α {d = d} c) → substBranch σ b ≡ weakenBranch p b
  @0 substBranches-subToSubst-gen : ∀ {σ : α ⇒ β} {p : α ⊆ β} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w k ≡ TVar (⟨ w ⟩ coerce p k)) → (bs : Branches α d cs) → substBranches σ bs ≡ weakenBranches p bs

  @0 lift-wk-agree : ∀ {σ : α ⇒ β} {p : α ⊆ β}
                   → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w k ≡ TVar (⟨ w ⟩ coerce p k))
                   → ∀ (@0 w : Name) (k : w ∈ (α ▸ y)) → lookupSubst (liftBindSubst {x = y} {y = y} σ) w k ≡ TVar (⟨ w ⟩ coerce (subBindKeep {y = y} p) k)
  lift-wk-agree _ _ (Zero ⟨ IsZero refl ⟩) = refl
  lift-wk-agree {y = y} {σ = σ} {p = p} h w (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ) (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))
          (trans (lookupSubst-weaken-c (subBindDrop subRefl) σ w (n ⟨ k ⟩))
                 (trans (cong (weakenTerm (subBindDrop subRefl)) (h w (n ⟨ k ⟩)))
                        (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subBindDrop-subRefl {y = y} (coerce p (n ⟨ k ⟩))))))

  @0 extKeep-wk-agree : (r : Singleton rβ) {σ : α ⇒ β} {p : α ⊆ β}
                      → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w k ≡ TVar (⟨ w ⟩ coerce p k))
                      → ∀ (@0 w : Name) (k : w ∈ (α ◂▸ rβ)) → lookupSubst (substExtScopeKeep r σ) w k ≡ TVar (⟨ w ⟩ coerce (subExtScopeKeep r p) k)
  extKeep-wk-agree ([] ⟨ refl ⟩) h = h
  extKeep-wk-agree ((Erased y ∷ s) ⟨ refl ⟩) {σ = σ} {p = p} h =
    extKeep-wk-agree (s ⟨ refl ⟩) (lift-wk-agree {y = y} {σ = σ} {p = p} h)

  substTerm-subToSubst-gen h (TVar (⟨ w ⟩ k))   = h w k
  substTerm-subToSubst-gen _ (TDef _)           = refl
  substTerm-subToSubst-gen h (TData d ps is)    = cong₂ (TData d) (substTermS-subToSubst-gen h ps) (substTermS-subToSubst-gen h is)
  substTerm-subToSubst-gen h (TRec rn ps)       = cong (TRec rn) (substTermS-subToSubst-gen h ps)
  substTerm-subToSubst-gen h (TDataCon c vs)    = cong (TDataCon c) (substTermS-subToSubst-gen h vs)
  substTerm-subToSubst-gen h (TRecCon rn vs)    = cong (TRecCon rn) (substTermS-subToSubst-gen h vs)
  substTerm-subToSubst-gen {σ = σ} {p = p} h (TLam w b) =
    cong (TLam w) (substTerm-subToSubst-gen (lift-wk-agree {y = w} {σ = σ} {p = p} h) b)
  substTerm-subToSubst-gen h (TApp u v)         = cong₂ TApp (substTerm-subToSubst-gen h u) (substTerm-subToSubst-gen h v)
  substTerm-subToSubst-gen h (TProj u f)        = cong (λ u' → TProj u' f) (substTerm-subToSubst-gen h u)
  substTerm-subToSubst-gen {σ = σ} {p = p} h (TCase d r u bs m) =
    cong₃ (TCase d r) (substTerm-subToSubst-gen h u) (substBranches-subToSubst-gen h bs)
          (substType-subToSubst-gen
             (lift-wk-agree {σ = substExtScopeKeep r σ} {p = subExtScopeKeep r p}
                            (extKeep-wk-agree r {σ = σ} {p = p} h)) m)
    where
      @0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂}
               → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
      cong₃ _ refl refl refl = refl
  substTerm-subToSubst-gen {σ = σ} {p = p} h (TPi q w a b) =
    cong₂ (TPi q w) (substType-subToSubst-gen h a) (substType-subToSubst-gen (lift-wk-agree {y = w} {σ = σ} {p = p} h) b)
  substTerm-subToSubst-gen h (TSort s)          = cong TSort (substSort-subToSubst-gen h s)
  substTerm-subToSubst-gen _ TLevel             = refl
  substTerm-subToSubst-gen _ TLZero             = refl
  substTerm-subToSubst-gen h (TLSuc l)          = cong TLSuc (substTerm-subToSubst-gen h l)
  substTerm-subToSubst-gen h (TLMax l1 l2)      = cong₂ TLMax (substTerm-subToSubst-gen h l1) (substTerm-subToSubst-gen h l2)
  substTerm-subToSubst-gen _ (TPrimTy _)        = refl
  substTerm-subToSubst-gen _ (TLit _)           = refl
  substTerm-subToSubst-gen {σ = σ} {p = p} h (TLet w u v) =
    cong₂ (TLet w) (substTerm-subToSubst-gen h u) (substTerm-subToSubst-gen (lift-wk-agree {y = w} {σ = σ} {p = p} h) v)
  substTerm-subToSubst-gen h (TAnn u a)         = cong₂ TAnn (substTerm-subToSubst-gen h u) (substType-subToSubst-gen h a)

  substTermS-subToSubst-gen _ TSNil         = refl
  substTermS-subToSubst-gen h (TSCons u us) = cong₂ TSCons (substTerm-subToSubst-gen h u) (substTermS-subToSubst-gen h us)

  substSort-subToSubst-gen h (STyp l)     = cong STyp (substTerm-subToSubst-gen h l)
  substSort-subToSubst-gen h (SProp l)    = cong SProp (substTerm-subToSubst-gen h l)
  substSort-subToSubst-gen h (SSSet l)    = cong SSSet (substTerm-subToSubst-gen h l)
  substSort-subToSubst-gen _ (SInf _)     = refl
  substSort-subToSubst-gen _ (SPropInf _) = refl
  substSort-subToSubst-gen _ (SSSetInf _) = refl

  substType-subToSubst-gen h (El s t) = cong₂ El (substSort-subToSubst-gen h s) (substTerm-subToSubst-gen h t)

  substBranch-subToSubst-gen {σ = σ} {p = p} h (BBranch rc r b) =
    cong (BBranch rc r) (substTerm-subToSubst-gen (extKeep-wk-agree r {σ = σ} {p = p} h) b)
  substBranch-subToSubst-gen _ (BAbsurd _ _) = refl

  substBranches-subToSubst-gen _ BsNil         = refl
  substBranches-subToSubst-gen h (BsCons b bs) = cong₂ BsCons (substBranch-subToSubst-gen h b) (substBranches-subToSubst-gen h bs)

  @0 substTerm-subToSubst : (r : Singleton α) (p : α ⊆ β) (t : Term α) → substTerm (subToSubst r p) t ≡ weakenTerm p t
  substTerm-subToSubst r p = substTerm-subToSubst-gen (lookup-subToSubst r p)

  @0 substTerm-id : (r : Singleton α) (t : Term α) → substTerm (idSubst r) t ≡ t
  substTerm-id r t = trans (substTerm-subToSubst r subRefl t) (weakenTerm-id t)

  @0 substType-id : (r : Singleton α) (a : Type α) → substType (idSubst r) a ≡ a
  substType-id r a = trans (substType-subToSubst-gen (lookup-subToSubst r subRefl) a) (weakenType-id a)

  @0 substSort-id : (r : Singleton α) (s : Sort α) → substSort (idSubst r) s ≡ s
  substSort-id r s = trans (substSort-subToSubst-gen (lookup-subToSubst r subRefl) s) (weakenSort-id s)

  -- | Theorem 1.5: Weakening commutes with substitution (`weakenTerm p (substTerm σ t) ≡ substTerm (weakenSubst p σ) t`)!
  @0 weakenSubst-liftBind : {x y : Name} (p : β ⊆ γ) (σ : α ⇒ β)
                          → weakenSubst (subBindKeep {y = y} p) (liftBindSubst {x = x} {y = y} σ)
                            ≈S liftBindSubst {x = x} {y = y} (weakenSubst p σ)
  weakenSubst-liftBind _ _ _ (Zero ⟨ IsZero refl ⟩) = refl
  weakenSubst-liftBind {y = y} p σ w (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupSubst-weaken-c (subBindKeep p) (liftBindSubst σ) w (inThere (n ⟨ k ⟩)))
          (trans (cong (weakenTerm (subBindKeep p))
                       (trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ) (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))
                              (lookupSubst-weaken-c (subBindDrop subRefl) σ w (n ⟨ k ⟩))))
                 (trans (weakenTerm-comp (subBindDrop subRefl) (subBindKeep p) (lookupSubst σ w (n ⟨ k ⟩)))
                        (trans (weakenTerm-cong (λ j →
                                 trans (sym (coerce-subTrans (subBindDrop subRefl) (subBindKeep p) j))
                                       (trans (cong (coerce (subBindKeep p)) (coerce-subBindDrop-subRefl {y = y} j))
                                              (trans (sym (coerce-subBindDrop-subRefl {y = y} (coerce p j)))
                                                     (coerce-subTrans p (subBindDrop subRefl) j))))
                                 (lookupSubst σ w (n ⟨ k ⟩)))
                               (trans (sym (weakenTerm-comp p (subBindDrop subRefl) (lookupSubst σ w (n ⟨ k ⟩))))
                                      (trans (cong (weakenTerm (subBindDrop subRefl)) (sym (lookupSubst-weaken-c p σ w (n ⟨ k ⟩))))
                                             (trans (sym (lookupSubst-weaken-c (subBindDrop subRefl) (weakenSubst p σ) w (n ⟨ k ⟩)))
                                                    (sym (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) (weakenSubst p σ)) (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩)))))))))

  @0 weakenSubst-extKeep : (r : Singleton rβ) (p : β ⊆ γ) (σ : α ⇒ β)
                         → weakenSubst (subExtScopeKeep r p) (substExtScopeKeep r σ)
                           ≈S substExtScopeKeep r (weakenSubst p σ)
  weakenSubst-extKeep ([] ⟨ refl ⟩) _ _ _ _ = refl
  weakenSubst-extKeep ((Erased y ∷ s) ⟨ refl ⟩) p σ w k =
    trans (weakenSubst-extKeep (s ⟨ refl ⟩) (subBindKeep {y = y} p) (liftBindSubst {x = y} {y = y} σ) w k)
          (substExtScopeKeep-ext (s ⟨ refl ⟩) (weakenSubst-liftBind {x = y} {y = y} p σ) w k)

  @0 weakenTerm-subst     : (p : β ⊆ γ) (σ : α ⇒ β) (t : Term α) → weakenTerm p (substTerm σ t) ≡ substTerm (weakenSubst p σ) t
  @0 weakenTermS-subst    : (p : β ⊆ γ) (σ : α ⇒ β) (ts : TermS α rβ) → weakenTermS p (substTermS σ ts) ≡ substTermS (weakenSubst p σ) ts
  @0 weakenSort-subst     : (p : β ⊆ γ) (σ : α ⇒ β) (s : Sort α) → weakenSort p (substSort σ s) ≡ substSort (weakenSubst p σ) s
  @0 weakenType-subst     : (p : β ⊆ γ) (σ : α ⇒ β) (a : Type α) → weakenType p (substType σ a) ≡ substType (weakenSubst p σ) a
  @0 weakenBranch-subst   : (p : β ⊆ γ) (σ : α ⇒ β) (b : Branch α {d = d} c) → weakenBranch p (substBranch σ b) ≡ substBranch (weakenSubst p σ) b
  @0 weakenBranches-subst : (p : β ⊆ γ) (σ : α ⇒ β) (bs : Branches α d cs) → weakenBranches p (substBranches σ bs) ≡ substBranches (weakenSubst p σ) bs

  weakenTerm-subst p σ (TVar (⟨ w ⟩ k))   = sym (lookupSubst-weaken-c p σ w k)
  weakenTerm-subst _ _ (TDef _)           = refl
  weakenTerm-subst p σ (TData d ps is)    = cong₂ (TData d) (weakenTermS-subst p σ ps) (weakenTermS-subst p σ is)
  weakenTerm-subst p σ (TRec rn ps)       = cong (TRec rn) (weakenTermS-subst p σ ps)
  weakenTerm-subst p σ (TDataCon c vs)    = cong (TDataCon c) (weakenTermS-subst p σ vs)
  weakenTerm-subst p σ (TRecCon rn vs)    = cong (TRecCon rn) (weakenTermS-subst p σ vs)
  weakenTerm-subst p σ (TLam w b)         =
    cong (TLam w) (trans (weakenTerm-subst (subBindKeep p) (liftBindSubst σ) b)
                         (substTerm-ext (weakenSubst-liftBind p σ) b))
  weakenTerm-subst p σ (TApp u v)         = cong₂ TApp (weakenTerm-subst p σ u) (weakenTerm-subst p σ v)
  weakenTerm-subst p σ (TProj u f)        = cong (λ u' → TProj u' f) (weakenTerm-subst p σ u)
  weakenTerm-subst p σ (TCase d r u bs m) =
    cong₃ (TCase d r) (weakenTerm-subst p σ u) (weakenBranches-subst p σ bs)
          (trans (weakenType-subst (subBindKeep (subExtScopeKeep r p)) (liftBindSubst (substExtScopeKeep r σ)) m)
                 (trans (substType-ext {σ₁ = weakenSubst (subBindKeep (subExtScopeKeep r p)) (liftBindSubst (substExtScopeKeep r σ))}
                                       {σ₂ = liftBindSubst (weakenSubst (subExtScopeKeep r p) (substExtScopeKeep r σ))}
                                       (weakenSubst-liftBind (subExtScopeKeep r p) (substExtScopeKeep r σ)) m)
                        (substType-ext {σ₁ = liftBindSubst (weakenSubst (subExtScopeKeep r p) (substExtScopeKeep r σ))}
                                       {σ₂ = liftBindSubst (substExtScopeKeep r (weakenSubst p σ))}
                                       (liftBindSubst-ext {σ₁ = weakenSubst (subExtScopeKeep r p) (substExtScopeKeep r σ)}
                                                          {σ₂ = substExtScopeKeep r (weakenSubst p σ)}
                                                          (weakenSubst-extKeep r p σ)) m)))
    where
      @0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂}
               → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
      cong₃ _ refl refl refl = refl
  weakenTerm-subst p σ (TPi q w a b)      =
    cong₂ (TPi q w) (weakenType-subst p σ a)
          (trans (weakenType-subst (subBindKeep p) (liftBindSubst σ) b)
                 (substType-ext (weakenSubst-liftBind p σ) b))
  weakenTerm-subst p σ (TSort s)          = cong TSort (weakenSort-subst p σ s)
  weakenTerm-subst _ _ TLevel             = refl
  weakenTerm-subst _ _ TLZero             = refl
  weakenTerm-subst p σ (TLSuc l)          = cong TLSuc (weakenTerm-subst p σ l)
  weakenTerm-subst p σ (TLMax l1 l2)      = cong₂ TLMax (weakenTerm-subst p σ l1) (weakenTerm-subst p σ l2)
  weakenTerm-subst _ _ (TPrimTy _)        = refl
  weakenTerm-subst _ _ (TLit _)           = refl
  weakenTerm-subst p σ (TLet w u v)       =
    cong₂ (TLet w) (weakenTerm-subst p σ u)
          (trans (weakenTerm-subst (subBindKeep p) (liftBindSubst σ) v)
                 (substTerm-ext (weakenSubst-liftBind p σ) v))
  weakenTerm-subst p σ (TAnn u a)         = cong₂ TAnn (weakenTerm-subst p σ u) (weakenType-subst p σ a)

  weakenTermS-subst _ _ TSNil         = refl
  weakenTermS-subst p σ (TSCons u us) = cong₂ TSCons (weakenTerm-subst p σ u) (weakenTermS-subst p σ us)

  weakenSort-subst p σ (STyp l)     = cong STyp (weakenTerm-subst p σ l)
  weakenSort-subst p σ (SProp l)    = cong SProp (weakenTerm-subst p σ l)
  weakenSort-subst p σ (SSSet l)    = cong SSSet (weakenTerm-subst p σ l)
  weakenSort-subst _ _ (SInf _)     = refl
  weakenSort-subst _ _ (SPropInf _) = refl
  weakenSort-subst _ _ (SSSetInf _) = refl

  weakenType-subst p σ (El s t) = cong₂ El (weakenSort-subst p σ s) (weakenTerm-subst p σ t)

  weakenBranch-subst p σ (BBranch rc r b) =
    cong (BBranch rc r) (trans (weakenTerm-subst (subExtScopeKeep r p) (substExtScopeKeep r σ) b)
                               (substTerm-ext (weakenSubst-extKeep r p σ) b))
  weakenBranch-subst _ _ (BAbsurd _ _) = refl

  weakenBranches-subst _ _ BsNil         = refl
  weakenBranches-subst p σ (BsCons b bs) = cong₂ BsCons (weakenBranch-subst p σ b) (weakenBranches-subst p σ bs)

  -- | Theorem 1.6: Substitution over Weakening (`substTerm σ (weakenTerm p t) ≡ substTerm τ t` when `lookup τ w k ≡ lookup σ w (coerce p k)`)!
  @0 lift-compSub-agree :
      {p : α ⊆ β} {σ : β ⇒ γ} {τ : α ⇒ γ}
    → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k)
    → ∀ (@0 w : Name) (k : w ∈ (α ▸ y))
    → lookupSubst (liftBindSubst {x = y} {y = y} σ) w (coerce (subBindKeep {y = y} p) k)
      ≡ lookupSubst (liftBindSubst {x = y} {y = y} τ) w k
  lift-compSub-agree _ _ (Zero ⟨ IsZero refl ⟩) = refl
  lift-compSub-agree {y = y} {p = p} {σ = σ} {τ = τ} h w (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ) (TVar (⟨ y ⟩ inHere)) w (coerce p (n ⟨ k ⟩)))
          (trans (lookupSubst-weaken-c (subBindDrop subRefl) σ w (coerce p (n ⟨ k ⟩)))
                 (trans (cong (weakenTerm (subBindDrop subRefl)) (h w (n ⟨ k ⟩)))
                        (trans (sym (lookupSubst-weaken-c (subBindDrop subRefl) τ w (n ⟨ k ⟩)))
                               (sym (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) τ) (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))))))

  @0 extKeep-compSub-agree :
      (r : Singleton rβ) {p : α ⊆ β} {σ : β ⇒ γ} {τ : α ⇒ γ}
    → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k)
    → ∀ (@0 w : Name) (k : w ∈ (α ◂▸ rβ))
    → lookupSubst (substExtScopeKeep r σ) w (coerce (subExtScopeKeep r p) k)
      ≡ lookupSubst (substExtScopeKeep r τ) w k
  extKeep-compSub-agree ([] ⟨ refl ⟩) h = h
  extKeep-compSub-agree ((Erased y ∷ s) ⟨ refl ⟩) {p = p} {σ = σ} {τ = τ} h =
    extKeep-compSub-agree (s ⟨ refl ⟩) (lift-compSub-agree {y = y} {p = p} {σ = σ} {τ = τ} h)

  @0 substTerm-weaken-gen     : {p : α ⊆ β} {σ : β ⇒ γ} {τ : α ⇒ γ} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k) → (t : Term α) → substTerm σ (weakenTerm p t) ≡ substTerm τ t
  @0 substTermS-weaken-gen    : {p : α ⊆ β} {σ : β ⇒ γ} {τ : α ⇒ γ} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k) → (ts : TermS α rβ) → substTermS σ (weakenTermS p ts) ≡ substTermS τ ts
  @0 substSort-weaken-gen     : {p : α ⊆ β} {σ : β ⇒ γ} {τ : α ⇒ γ} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k) → (s : Sort α) → substSort σ (weakenSort p s) ≡ substSort τ s
  @0 substType-weaken-gen     : {p : α ⊆ β} {σ : β ⇒ γ} {τ : α ⇒ γ} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k) → (a : Type α) → substType σ (weakenType p a) ≡ substType τ a
  @0 substBranch-weaken-gen   : {p : α ⊆ β} {σ : β ⇒ γ} {τ : α ⇒ γ} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k) → (b : Branch α {d = d} c) → substBranch σ (weakenBranch p b) ≡ substBranch τ b
  @0 substBranches-weaken-gen : {p : α ⊆ β} {σ : β ⇒ γ} {τ : α ⇒ γ} → (∀ (@0 w : Name) (k : w ∈ α) → lookupSubst σ w (coerce p k) ≡ lookupSubst τ w k) → (bs : Branches α d cs) → substBranches σ (weakenBranches p bs) ≡ substBranches τ bs

  substTerm-weaken-gen h (TVar (⟨ w ⟩ k))   = h w k
  substTerm-weaken-gen _ (TDef _)           = refl
  substTerm-weaken-gen h (TData d ps is)    = cong₂ (TData d) (substTermS-weaken-gen h ps) (substTermS-weaken-gen h is)
  substTerm-weaken-gen h (TRec rn ps)       = cong (TRec rn) (substTermS-weaken-gen h ps)
  substTerm-weaken-gen h (TDataCon c vs)    = cong (TDataCon c) (substTermS-weaken-gen h vs)
  substTerm-weaken-gen h (TRecCon rn vs)    = cong (TRecCon rn) (substTermS-weaken-gen h vs)
  substTerm-weaken-gen {p = p} {σ = σ} {τ = τ} h (TLam w b) =
    cong (TLam w) (substTerm-weaken-gen (lift-compSub-agree {y = w} {p = p} {σ = σ} {τ = τ} h) b)
  substTerm-weaken-gen h (TApp u v)         = cong₂ TApp (substTerm-weaken-gen h u) (substTerm-weaken-gen h v)
  substTerm-weaken-gen h (TProj u f)        = cong (λ u' → TProj u' f) (substTerm-weaken-gen h u)
  substTerm-weaken-gen {p = p} {σ = σ} {τ = τ} h (TCase d r u bs m) =
    cong₃ (TCase d r) (substTerm-weaken-gen h u) (substBranches-weaken-gen h bs)
          (substType-weaken-gen
             (lift-compSub-agree {p = subExtScopeKeep r p} {σ = substExtScopeKeep r σ} {τ = substExtScopeKeep r τ}
                                 (extKeep-compSub-agree r {p = p} {σ = σ} {τ = τ} h)) m)
    where
      @0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂}
               → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
      cong₃ _ refl refl refl = refl
  substTerm-weaken-gen {p = p} {σ = σ} {τ = τ} h (TPi q w a b) =
    cong₂ (TPi q w) (substType-weaken-gen h a) (substType-weaken-gen (lift-compSub-agree {y = w} {p = p} {σ = σ} {τ = τ} h) b)
  substTerm-weaken-gen h (TSort s)          = cong TSort (substSort-weaken-gen h s)
  substTerm-weaken-gen _ TLevel             = refl
  substTerm-weaken-gen _ TLZero             = refl
  substTerm-weaken-gen h (TLSuc l)          = cong TLSuc (substTerm-weaken-gen h l)
  substTerm-weaken-gen h (TLMax l1 l2)      = cong₂ TLMax (substTerm-weaken-gen h l1) (substTerm-weaken-gen h l2)
  substTerm-weaken-gen _ (TPrimTy _)        = refl
  substTerm-weaken-gen _ (TLit _)           = refl
  substTerm-weaken-gen {p = p} {σ = σ} {τ = τ} h (TLet w u v) =
    cong₂ (TLet w) (substTerm-weaken-gen h u) (substTerm-weaken-gen (lift-compSub-agree {y = w} {p = p} {σ = σ} {τ = τ} h) v)
  substTerm-weaken-gen h (TAnn u a)         = cong₂ TAnn (substTerm-weaken-gen h u) (substType-weaken-gen h a)

  substTermS-weaken-gen _ TSNil         = refl
  substTermS-weaken-gen h (TSCons u us) = cong₂ TSCons (substTerm-weaken-gen h u) (substTermS-weaken-gen h us)

  substSort-weaken-gen h (STyp l)     = cong STyp (substTerm-weaken-gen h l)
  substSort-weaken-gen h (SProp l)    = cong SProp (substTerm-weaken-gen h l)
  substSort-weaken-gen h (SSSet l)    = cong SSSet (substTerm-weaken-gen h l)
  substSort-weaken-gen _ (SInf _)     = refl
  substSort-weaken-gen _ (SPropInf _) = refl
  substSort-weaken-gen _ (SSSetInf _) = refl

  substType-weaken-gen h (El s t) = cong₂ El (substSort-weaken-gen h s) (substTerm-weaken-gen h t)

  substBranch-weaken-gen {p = p} {σ = σ} {τ = τ} h (BBranch rc r b) =
    cong (BBranch rc r) (substTerm-weaken-gen (extKeep-compSub-agree r {p = p} {σ = σ} {τ = τ} h) b)
  substBranch-weaken-gen _ (BAbsurd _ _) = refl

  substBranches-weaken-gen _ BsNil         = refl
  substBranches-weaken-gen h (BsCons b bs) = cong₂ BsCons (substBranch-weaken-gen h b) (substBranches-weaken-gen h bs)

  -- Specialized corollary for `substTerm (σ ▹ y ↦ u) (weakenTerm (subBindDrop subRefl) t) ≡ substTerm σ t`!
  @0 substTerm-cons-weaken : (σ : α ⇒ β) (u : Term β) (t : Term α)
                           → substTerm (σ ▹ y ↦ u) (weakenTerm (subBindDrop {y = y} subRefl) t) ≡ substTerm σ t
  substTerm-cons-weaken {y = y} σ u =
    substTerm-weaken-gen (λ w k →
      trans (cong (lookupSubst (σ ▹ y ↦ u) w) (coerce-subBindDrop-subRefl {y = y} k))
            (lookupSubst-cons-there-c σ u w k))

  -- | Theorem 1.7: Full Substitution Composition Law for Agda Core (`substTerm τ (substTerm σ t) ≡ substTerm (composeSubst σ τ) t`)!
  @0 lookup-composeSubst : (σ : α ⇒ β) (τ : β ⇒ γ) (@0 w : Name) (k : w ∈ α)
                         → lookupSubst (composeSubst σ τ) w k ≡ substTerm τ (lookupSubst σ w k)
  lookup-composeSubst SNil        _ _ (_ ⟨ () ⟩)
  lookup-composeSubst (SCons _ _) _ _ (Zero ⟨ IsZero refl ⟩) = refl
  lookup-composeSubst (SCons σ u) τ w (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupSubst-cons-there-c (composeSubst σ τ) (substTerm τ u) w (n ⟨ k ⟩))
          (trans (lookup-composeSubst σ τ w (n ⟨ k ⟩))
                 (cong (substTerm τ) (sym (lookupSubst-cons-there-c σ u w (n ⟨ k ⟩)))))

  @0 composeSubst-liftBind : (σ : α ⇒ β) (τ : β ⇒ γ)
                           → composeSubst (liftBindSubst {x = x} {y = y} σ) (liftBindSubst {x = y} {y = z} τ)
                             ≈S liftBindSubst {x = x} {y = z} (composeSubst σ τ)
  composeSubst-liftBind _ _ _ (Zero ⟨ IsZero refl ⟩) = refl
  composeSubst-liftBind {y = y} {z = z} σ τ w (Suc n ⟨ IsSuc k ⟩) =
    trans (lookup-composeSubst (liftBindSubst σ) (liftBindSubst τ) w (inThere (n ⟨ k ⟩)))
          (trans (cong (substTerm (liftBindSubst τ))
                       (trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ) (TVar (⟨ y ⟩ inHere)) w (n ⟨ k ⟩))
                              (lookupSubst-weaken-c (subBindDrop subRefl) σ w (n ⟨ k ⟩))))
                 (trans (substTerm-cons-weaken (weakenSubst (subBindDrop subRefl) τ) (TVar (⟨ z ⟩ inHere)) (lookupSubst σ w (n ⟨ k ⟩)))
                        (trans (sym (weakenTerm-subst (subBindDrop subRefl) τ (lookupSubst σ w (n ⟨ k ⟩))))
                               (trans (cong (weakenTerm (subBindDrop subRefl)) (sym (lookup-composeSubst σ τ w (n ⟨ k ⟩))))
                                      (trans (sym (lookupSubst-weaken-c (subBindDrop subRefl) (composeSubst σ τ) w (n ⟨ k ⟩)))
                                             (sym (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) (composeSubst σ τ)) (TVar (⟨ z ⟩ inHere)) w (n ⟨ k ⟩))))))))

  @0 composeSubst-extKeep : (r : Singleton rβ) (σ : α ⇒ β) (τ : β ⇒ γ)
                          → composeSubst (substExtScopeKeep r σ) (substExtScopeKeep r τ)
                            ≈S substExtScopeKeep r (composeSubst σ τ)
  composeSubst-extKeep ([] ⟨ refl ⟩) _ _ _ _ = refl
  composeSubst-extKeep ((Erased y ∷ s) ⟨ refl ⟩) σ τ w k =
    trans (composeSubst-extKeep (s ⟨ refl ⟩) (liftBindSubst {x = y} {y = y} σ) (liftBindSubst {x = y} {y = y} τ) w k)
          (substExtScopeKeep-ext (s ⟨ refl ⟩) (composeSubst-liftBind {x = y} {y = y} {z = y} σ τ) w k)

  @0 substTerm-comp     : (σ : α ⇒ β) (τ : β ⇒ γ) (t : Term α) → substTerm τ (substTerm σ t) ≡ substTerm (composeSubst σ τ) t
  @0 substTermS-comp    : (σ : α ⇒ β) (τ : β ⇒ γ) (ts : TermS α rβ) → substTermS τ (substTermS σ ts) ≡ substTermS (composeSubst σ τ) ts
  @0 substSort-comp     : (σ : α ⇒ β) (τ : β ⇒ γ) (s : Sort α) → substSort τ (substSort σ s) ≡ substSort (composeSubst σ τ) s
  @0 substType-comp     : (σ : α ⇒ β) (τ : β ⇒ γ) (a : Type α) → substType τ (substType σ a) ≡ substType (composeSubst σ τ) a
  @0 substBranch-comp   : (σ : α ⇒ β) (τ : β ⇒ γ) (b : Branch α {d = d} c) → substBranch τ (substBranch σ b) ≡ substBranch (composeSubst σ τ) b
  @0 substBranches-comp : (σ : α ⇒ β) (τ : β ⇒ γ) (bs : Branches α d cs) → substBranches τ (substBranches σ bs) ≡ substBranches (composeSubst σ τ) bs

  substTerm-comp σ τ (TVar (⟨ w ⟩ k))   = sym (lookup-composeSubst σ τ w k)
  substTerm-comp _ _ (TDef _)           = refl
  substTerm-comp σ τ (TData d ps is)    = cong₂ (TData d) (substTermS-comp σ τ ps) (substTermS-comp σ τ is)
  substTerm-comp σ τ (TRec rn ps)       = cong (TRec rn) (substTermS-comp σ τ ps)
  substTerm-comp σ τ (TDataCon c vs)    = cong (TDataCon c) (substTermS-comp σ τ vs)
  substTerm-comp σ τ (TRecCon rn vs)    = cong (TRecCon rn) (substTermS-comp σ τ vs)
  substTerm-comp σ τ (TLam w b)         =
    cong (TLam w) (trans (substTerm-comp (liftBindSubst σ) (liftBindSubst τ) b)
                         (substTerm-ext (composeSubst-liftBind σ τ) b))
  substTerm-comp σ τ (TApp u v)         = cong₂ TApp (substTerm-comp σ τ u) (substTerm-comp σ τ v)
  substTerm-comp σ τ (TProj u f)        = cong (λ u' → TProj u' f) (substTerm-comp σ τ u)
  substTerm-comp σ τ (TCase d r u bs m) =
    cong₃ (TCase d r) (substTerm-comp σ τ u) (substBranches-comp σ τ bs)
          (trans (substType-comp (liftBindSubst (substExtScopeKeep r σ)) (liftBindSubst (substExtScopeKeep r τ)) m)
                 (trans (substType-ext {σ₁ = composeSubst (liftBindSubst (substExtScopeKeep r σ)) (liftBindSubst (substExtScopeKeep r τ))}
                                       {σ₂ = liftBindSubst (composeSubst (substExtScopeKeep r σ) (substExtScopeKeep r τ))}
                                       (composeSubst-liftBind (substExtScopeKeep r σ) (substExtScopeKeep r τ)) m)
                        (substType-ext {σ₁ = liftBindSubst (composeSubst (substExtScopeKeep r σ) (substExtScopeKeep r τ))}
                                       {σ₂ = liftBindSubst (substExtScopeKeep r (composeSubst σ τ))}
                                       (liftBindSubst-ext {σ₁ = composeSubst (substExtScopeKeep r σ) (substExtScopeKeep r τ)}
                                                          {σ₂ = substExtScopeKeep r (composeSubst σ τ)}
                                                          (composeSubst-extKeep r σ τ)) m)))
    where
      @0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂}
               → a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
      cong₃ _ refl refl refl = refl
  substTerm-comp σ τ (TPi q w a b)      =
    cong₂ (TPi q w) (substType-comp σ τ a)
          (trans (substType-comp (liftBindSubst σ) (liftBindSubst τ) b)
                 (substType-ext (composeSubst-liftBind σ τ) b))
  substTerm-comp σ τ (TSort s)          = cong TSort (substSort-comp σ τ s)
  substTerm-comp _ _ TLevel             = refl
  substTerm-comp _ _ TLZero             = refl
  substTerm-comp σ τ (TLSuc l)          = cong TLSuc (substTerm-comp σ τ l)
  substTerm-comp σ τ (TLMax l1 l2)      = cong₂ TLMax (substTerm-comp σ τ l1) (substTerm-comp σ τ l2)
  substTerm-comp _ _ (TPrimTy _)        = refl
  substTerm-comp _ _ (TLit _)           = refl
  substTerm-comp σ τ (TLet w u v)       =
    cong₂ (TLet w) (substTerm-comp σ τ u)
          (trans (substTerm-comp (liftBindSubst σ) (liftBindSubst τ) v)
                 (substTerm-ext (composeSubst-liftBind σ τ) v))
  substTerm-comp σ τ (TAnn u a)         = cong₂ TAnn (substTerm-comp σ τ u) (substType-comp σ τ a)

  substTermS-comp _ _ TSNil         = refl
  substTermS-comp σ τ (TSCons u us) = cong₂ TSCons (substTerm-comp σ τ u) (substTermS-comp σ τ us)

  substSort-comp σ τ (STyp l)     = cong STyp (substTerm-comp σ τ l)
  substSort-comp σ τ (SProp l)    = cong SProp (substTerm-comp σ τ l)
  substSort-comp σ τ (SSSet l)    = cong SSSet (substTerm-comp σ τ l)
  substSort-comp _ _ (SInf _)     = refl
  substSort-comp _ _ (SPropInf _) = refl
  substSort-comp _ _ (SSSetInf _) = refl

  substType-comp σ τ (El s t) = cong₂ El (substSort-comp σ τ s) (substTerm-comp σ τ t)

  substBranch-comp σ τ (BBranch rc r b) =
    cong (BBranch rc r) (trans (substTerm-comp (substExtScopeKeep r σ) (substExtScopeKeep r τ) b)
                               (substTerm-ext (composeSubst-extKeep r σ τ) b))
  substBranch-comp _ _ (BAbsurd _ _) = refl

  substBranches-comp _ _ BsNil         = refl
  substBranches-comp σ τ (BsCons b bs) = cong₂ BsCons (substBranch-comp σ τ b) (substBranches-comp σ τ bs)

  @0 substTelescope-comp : (σ : α ⇒ β) (τ : β ⇒ γ) (tel : Telescope α rβ) → substTelescope τ (substTelescope σ tel) ≡ substTelescope (composeSubst σ τ) tel
  substTelescope-comp _ _ EmptyTel = refl
  substTelescope-comp σ τ (ExtendTel q w a tel) =
    cong₂ (ExtendTel q w) (substType-comp σ τ a)
          (trans (substTelescope-comp (liftBindSubst σ) (liftBindSubst τ) tel)
                 (substTelescope-ext (composeSubst-liftBind σ τ) tel))

  -- | Corollary 1.8: Commutation of `substTop` with arbitrary substitution `σ`!
  @0 substTop-comm :
      (rα : Singleton α) (rβ : Singleton β) (σ : α ⇒ β) (u : Term α) (b : Term (α ▸ x))
    → substTerm σ (substTop rα u b)
      ≡ substTop rβ (substTerm σ u) (substTerm (liftBindSubst {x = x} {y = x} σ) b)
  substTop-comm {x = x} rα rβ σ u b =
    trans (substTerm-comp (idSubst rα ▹ x ↦ u) σ b)
          (trans (substTerm-ext agree b)
                 (sym (substTerm-comp (liftBindSubst {x = x} {y = x} σ) (idSubst rβ ▹ x ↦ substTerm σ u) b)))
    where
      @0 agree : composeSubst (idSubst rα ▹ x ↦ u) σ
                 ≈S composeSubst (liftBindSubst {x = x} {y = x} σ) (idSubst rβ ▹ x ↦ substTerm σ u)
      agree _ (Zero ⟨ IsZero refl ⟩) = refl
      agree w (Suc n ⟨ IsSuc k ⟩) =
        trans (lookupSubst-cons-there-c (composeSubst (idSubst rα) σ) (substTerm σ u) w (n ⟨ k ⟩))
              (trans (lookup-composeSubst (idSubst rα) σ w (n ⟨ k ⟩))
                     (trans (cong (substTerm σ) (trans (lookup-subToSubst rα subRefl w (n ⟨ k ⟩))
                                                       (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subRefl (n ⟨ k ⟩)))))
                            (trans (sym (substTerm-id rβ (lookupSubst σ w (n ⟨ k ⟩))))
                                   (trans (sym (substTerm-cons-weaken (idSubst rβ) (substTerm σ u) (lookupSubst σ w (n ⟨ k ⟩))))
                                          (trans (cong (substTerm (idSubst rβ ▹ x ↦ substTerm σ u))
                                                       (sym (trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) σ) (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
                                                                   (lookupSubst-weaken-c (subBindDrop subRefl) σ w (n ⟨ k ⟩)))))
                                                 (sym (lookup-composeSubst (liftBindSubst {x = x} {y = x} σ) (idSubst rβ ▹ x ↦ substTerm σ u) w (inThere (n ⟨ k ⟩)))))))))
