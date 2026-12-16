{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory Stage 2: Certified `@0` QTT & Erasable-Subterm Erasure Correctness.
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}` — every theorem is proved
--   constructively and verified natively by Agda!
--
--   Contents:
--     Part 1. Direct QTT Static & Dynamic Non-Interference on Production `Rules/Erasure.agda`:
--             `isVarUsedE-irrel-all`, `Erases-Q0-unused`, `Erases-Q0-substETop-irrel`,
--             and `Erases-forced-substEBoxes-irrel` (proving directly on our real TTB `Erases`
--             rules that NO `@0` variable or forced `@0` constructor field can EVER appear free
--             or influence the erased `λ□` term!).
--     Part 2. Core Big-Step Call-by-Name WHNF Semantics (`EvalC`), Determinism (`EvalC-det`),
--             the `ErasableSpec` interface (with concrete zero-axiom instantiation `pureQttSpec`),
--             and Semantic QTT+Box Erasure (`QErases`) Weakening & Substitution Closure
--             (`QErases-wk`, `QErases-subst`).
--     Part 3. Core-to-`λ□` Big-Step Erasure Simulation (`QErases-sim` — MetaRocq
--             `ErasureCorrectness` analogue!), exact preservation of literal and nullary-ctor
--             evaluation (`QErases-preserves-lit`, `QErases-preserves-nullary`), and the
--             unconditional pure-QTT corollaries (`pureQtt-sim`, `pureQtt-preserves-lit`,
--             `pureQtt-preserves-nullary`).
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Erasure
open import Agda.Core.Checkers.OptimizeErased
open import Agda.Core.Metatheory.ErasedCorrectness

module Agda.Core.Metatheory.ErasureCorrectness
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z  : Name
  @0 α β γ  : Scope Name
  @0 rβ rγ  : RScope Name
  @0 d      : NameData
  @0 c      : NameDataCon d
  @0 cs     : RScope (NameDataCon d)

---------------------------------------------------------------------------------------------------
      {- Part 1: Direct QTT Non-Interference on Production `Rules/Erasure.agda` (`Erases`) -}
---------------------------------------------------------------------------------------------------

opaque
  unfolding ScopeThings RScope rScopeLenIdx lookupQtyEnv extendQtyEnvR extendQtyEnvList
            extESubstKeep extESubstList extESubstBoxes

  -- | Lemma 1.1: Generalized Multi-Variable Dead-Substitution Invariance!
  --   If two substitutions `σ₁, σ₂` agree on every variable `j` that actually appears free in `t`
  --   (`isVarUsedE (value j) t ≡ True`), then `substETerm σ₁ t ≡ substETerm σ₂ t`.
  --   (Simultaneously handles single `@0` binders, whole `rF` forced-case scopes, and Pass 3 masks!)
  @0 isVarUsedE-irrel-all :
      {σ₁ σ₂ : ESubst α β} (t : ETerm α)
    → (∀ (@0 z : Name) (j : z ∈ α) → isVarUsedE (value j) t ≡ True → lookupESubst σ₁ z j ≡ lookupESubst σ₂ z j)
    → substETerm σ₁ t ≡ substETerm σ₂ t
  @0 isVarUsedEList-irrel-all :
      {σ₁ σ₂ : ESubst α β} (ts : List (ETerm α))
    → (∀ (@0 z : Name) (j : z ∈ α) → isVarUsedEList (value j) ts ≡ True → lookupESubst σ₁ z j ≡ lookupESubst σ₂ z j)
    → substETermList σ₁ ts ≡ substETermList σ₂ ts
  @0 isVarUsedEBr-irrel-all :
      {σ₁ σ₂ : ESubst α β} (b : EBranch α {d = d} c)
    → (∀ (@0 z : Name) (j : z ∈ α) → isVarUsedEBranch (value j) b ≡ True → lookupESubst σ₁ z j ≡ lookupESubst σ₂ z j)
    → substEBranch σ₁ b ≡ substEBranch σ₂ b
  @0 isVarUsedEBrs-irrel-all :
      {σ₁ σ₂ : ESubst α β} (bs : EBranches α d cs)
    → (∀ (@0 z : Name) (j : z ∈ α) → isVarUsedEBranches (value j) bs ≡ True → lookupESubst σ₁ z j ≡ lookupESubst σ₂ z j)
    → substEBranches σ₁ bs ≡ substEBranches σ₂ bs

  @0 ||-true-l : ∀ {a b : Bool} → a ≡ True → (a || b) ≡ True
  ||-true-l refl = refl

  @0 ||-true-r : ∀ {a b : Bool} → b ≡ True → (a || b) ≡ True
  ||-true-r {False} refl = refl
  ||-true-r {True}  refl = refl

  @0 lift-irrel-all :
      {σ₁ σ₂ : ESubst α β} {P : Index → Bool}
    → (∀ (@0 z : Name) (j : z ∈ α) → P (Suc (value j)) ≡ True → lookupESubst σ₁ z j ≡ lookupESubst σ₂ z j)
    → ∀ (@0 z : Name) (j : z ∈ (α ▸ y)) → P (value j) ≡ True
    → lookupESubst (liftBindESubst {x = y} σ₁) z j ≡ lookupESubst (liftBindESubst {x = y} σ₂) z j
  lift-irrel-all _ _ (Zero ⟨ IsZero refl ⟩) _ = refl
  lift-irrel-all {y = y} {σ₁ = σ₁} {σ₂ = σ₂} h z (Suc n ⟨ IsSuc j ⟩) used =
    trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₁) (EVar (⟨ y ⟩ inHere)) z (n ⟨ j ⟩))
          (trans (lookupESubst-weaken (subBindDrop subRefl) σ₁ z (n ⟨ j ⟩))
                 (trans (cong (weakenETerm (subBindDrop subRefl)) (h z (n ⟨ j ⟩) used))
                        (trans (sym (lookupESubst-weaken (subBindDrop subRefl) σ₂ z (n ⟨ j ⟩)))
                               (sym (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₂) (EVar (⟨ y ⟩ inHere)) z (n ⟨ j ⟩))))))

  @0 extKeep-irrel-all :
      (r : Singleton rβ) {σ₁ σ₂ : ESubst α β} {P : Index → Bool}
    → (∀ (@0 z : Name) (j : z ∈ α) → P (addIdx (rScopeLenIdx r) (value j)) ≡ True → lookupESubst σ₁ z j ≡ lookupESubst σ₂ z j)
    → ∀ (@0 z : Name) (j : z ∈ (α ◂▸ rβ)) → P (value j) ≡ True
    → lookupESubst (extESubstKeep r σ₁) z j ≡ lookupESubst (extESubstKeep r σ₂) z j
  extKeep-irrel-all ([] ⟨ refl ⟩) h = h
  extKeep-irrel-all ((Erased y ∷ s) ⟨ refl ⟩) {σ₁ = σ₁} {σ₂ = σ₂} {P = P} h =
    extKeep-irrel-all (s ⟨ refl ⟩) {σ₁ = liftBindESubst {x = y} σ₁} {σ₂ = liftBindESubst {x = y} σ₂} {P = P}
      (lift-irrel-all {y = y} {σ₁ = σ₁} {σ₂ = σ₂} {P = λ i → P (addIdx (rScopeLenIdx (s ⟨ refl ⟩)) i)}
        (λ z j u → h z j (subst0 (λ idx → P idx ≡ True) (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) (value j)) u)))
    where
      @0 addIdx-suc : (m n : Index) → addIdx m (Suc n) ≡ Suc (addIdx m n)
      addIdx-suc Zero    _ = refl
      addIdx-suc (Suc m) n = cong Suc (addIdx-suc m n)

  isVarUsedE-irrel-all EBox             _ = refl
  isVarUsedE-irrel-all (EVar (⟨ y ⟩ k)) h = h y k (eqIdx-refl (value k))
  isVarUsedE-irrel-all (EDef _)         _ = refl
  isVarUsedE-irrel-all (ECon d c us)    h = cong (ECon d c) (isVarUsedEList-irrel-all us h)
  isVarUsedE-irrel-all (ERecCon rn us)  h = cong (ERecCon rn) (isVarUsedEList-irrel-all us h)
  isVarUsedE-irrel-all {σ₁ = σ₁} {σ₂ = σ₂} (ELam y b) h =
    cong (ELam y) (isVarUsedE-irrel-all b (lift-irrel-all {y = y} {σ₁ = σ₁} {σ₂ = σ₂} {P = λ i → isVarUsedE i b} h))
  isVarUsedE-irrel-all (EApp u v)       h =
    cong₂ EApp (isVarUsedE-irrel-all u (λ z j eq → h z j (||-true-l eq)))
               (isVarUsedE-irrel-all v (λ z j eq → h z j (||-true-r eq)))
  isVarUsedE-irrel-all (EProj rn u f)   h = cong (λ u' → EProj rn u' f) (isVarUsedE-irrel-all u h)
  isVarUsedE-irrel-all (ECase d u bs)   h =
    cong₂ (ECase d) (isVarUsedE-irrel-all u (λ z j eq → h z j (||-true-l eq)))
                    (isVarUsedEBrs-irrel-all bs (λ z j eq → h z j (||-true-r eq)))
  isVarUsedE-irrel-all (ELit _)         _ = refl
  isVarUsedE-irrel-all {σ₁ = σ₁} {σ₂ = σ₂} (ELet y u v) h =
    cong₂ (ELet y)
          (isVarUsedE-irrel-all u (λ z j eq → h z j (||-true-l eq)))
          (isVarUsedE-irrel-all v (lift-irrel-all {y = y} {σ₁ = σ₁} {σ₂ = σ₂} {P = λ i → isVarUsedE i v}
            (λ z j eq → h z j (||-true-r eq))))

  isVarUsedEList-irrel-all []       _ = refl
  isVarUsedEList-irrel-all (u ∷ us) h =
    cong₂ _∷_ (isVarUsedE-irrel-all u (λ z j eq → h z j (||-true-l eq)))
              (isVarUsedEList-irrel-all us (λ z j eq → h z j (||-true-r eq)))

  isVarUsedEBr-irrel-all {σ₁ = σ₁} {σ₂ = σ₂} (EBBranch rc r b) h =
    cong (EBBranch rc r) (isVarUsedE-irrel-all b (extKeep-irrel-all r {σ₁ = σ₁} {σ₂ = σ₂} {P = λ i → isVarUsedE i b} h))
  isVarUsedEBr-irrel-all (EBAbsurd _ _) _ = refl

  isVarUsedEBrs-irrel-all EBsNil         _ = refl
  isVarUsedEBrs-irrel-all (EBsCons b bs) h =
    cong₂ EBsCons (isVarUsedEBr-irrel-all b (λ z j eq → h z j (||-true-l eq)))
                  (isVarUsedEBrs-irrel-all bs (λ z j eq → h z j (||-true-r eq)))

  -- Helper: two membership proofs in `α` with the same de Bruijn `Index` look up the exact same `Qty` in `qenv`!
  @0 lookupQtyEnv-idx-eq : (qenv : QtyEnv α) {@0 y₁ y₂ : Name} (k₁ : y₁ ∈ α) (k₂ : y₂ ∈ α)
                         → value k₁ ≡ value k₂
                         → lookupQtyEnv qenv (⟨ y₁ ⟩ k₁) ≡ lookupQtyEnv qenv (⟨ y₂ ⟩ k₂)
  lookupQtyEnv-idx-eq QEEmpty          (_ ⟨ () ⟩)            _                     _
  lookupQtyEnv-idx-eq (QEExtend _ _)   (Zero ⟨ IsZero refl ⟩) (Zero ⟨ IsZero refl ⟩) _  = refl
  lookupQtyEnv-idx-eq (QEExtend _ _)   (Zero ⟨ IsZero refl ⟩) (Suc _ ⟨ IsSuc _ ⟩)    ()
  lookupQtyEnv-idx-eq (QEExtend _ _)   (Suc _ ⟨ IsSuc _ ⟩)    (Zero ⟨ IsZero refl ⟩) ()
  lookupQtyEnv-idx-eq (QEExtend _ env) (Suc m ⟨ IsSuc k₁ ⟩)   (Suc n ⟨ IsSuc k₂ ⟩)   eq =
    lookupQtyEnv-idx-eq env (m ⟨ k₁ ⟩) (n ⟨ k₂ ⟩) (suc-inj eq)
    where
      @0 suc-inj : ∀ {m n : Index} → Suc m ≡ Suc n → m ≡ n
      suc-inj refl = refl

  -- Helper: shifting a scope membership proof `k : z ∈ α` by `r : Singleton rβ` yields `z ∈ (α ◂▸ rβ)`
  -- whose index is `addIdx (rScopeLenIdx r) (value k)`.
  @0 shiftInR : (r : Singleton rβ) → z ∈ α → z ∈ (α ◂▸ rβ)
  shiftInR ([] ⟨ refl ⟩)             k = k
  shiftInR ((Erased _ ∷ s) ⟨ refl ⟩) k = shiftInR (s ⟨ refl ⟩) (inThere k)

  @0 shiftInR-val : (r : Singleton rβ) (k : z ∈ α) → value (shiftInR r k) ≡ addIdx (rScopeLenIdx r) (value k)
  shiftInR-val ([] ⟨ refl ⟩)             _ = refl
  shiftInR-val ((Erased _ ∷ s) ⟨ refl ⟩) k =
    trans (shiftInR-val (s ⟨ refl ⟩) (inThere k)) (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) (value k))
    where
      @0 addIdx-suc : (m n : Index) → addIdx m (Suc n) ≡ Suc (addIdx m n)
      addIdx-suc Zero    _ = refl
      addIdx-suc (Suc m) n = cong Suc (addIdx-suc m n)

  @0 lookupQtyEnv-extendList-shift :
      (r : Singleton rβ) (qs : List Qty) (qenv : QtyEnv α) (@0 z : Name) (k : z ∈ α)
    → lookupQtyEnv (extendQtyEnvList r qs qenv) (⟨ z ⟩ shiftInR r k) ≡ lookupQtyEnv qenv (⟨ z ⟩ k)
  lookupQtyEnv-extendList-shift ([] ⟨ refl ⟩)             _        _    _ _ = refl
  lookupQtyEnv-extendList-shift ((Erased _ ∷ s) ⟨ refl ⟩) []       qenv z k =
    lookupQtyEnv-extendList-shift (s ⟨ refl ⟩) [] (QEExtend QOmega qenv) z (inThere k)
  lookupQtyEnv-extendList-shift ((Erased _ ∷ s) ⟨ refl ⟩) (q ∷ qs) qenv z k =
    lookupQtyEnv-extendList-shift (s ⟨ refl ⟩) qs (QEExtend q qenv) z (inThere k)

  @0 lookupQtyEnv-extendR-shift :
      (r : Singleton rβ) (q : Qty) (qenv : QtyEnv α) (@0 z : Name) (k : z ∈ α)
    → lookupQtyEnv (extendQtyEnvR r q qenv) (⟨ z ⟩ shiftInR r k) ≡ lookupQtyEnv qenv (⟨ z ⟩ k)
  lookupQtyEnv-extendR-shift ([] ⟨ refl ⟩)             _ _    _ _ = refl
  lookupQtyEnv-extendR-shift ((Erased _ ∷ s) ⟨ refl ⟩) q qenv z k =
    lookupQtyEnv-extendR-shift (s ⟨ refl ⟩) q (QEExtend q qenv) z (inThere k)

  @0 eqIdx-neq-false-loc : ∀ {m n : Index} → (m ≡ n → ⊥) → eqIdx m n ≡ False
  eqIdx-neq-false-loc {Zero}  {Zero}  neq = ⊥-elim (neq refl)
  eqIdx-neq-false-loc {Zero}  {Suc _} _   = refl
  eqIdx-neq-false-loc {Suc _} {Zero}  _   = refl
  eqIdx-neq-false-loc {Suc m} {Suc n} neq = eqIdx-neq-false-loc (λ eq → neq (cong Suc eq))

  -- Helper: substituting `EBox` for `rF` preserves unusedness of any outer variable `k`!
  @0 isVarUsedE-subst-box-unused :
      (σ : ESubst α β) (k : Index) (t : ETerm α)
    → (∀ (@0 z : Name) (j : z ∈ α) → isVarUsedE (value j) t ≡ True → isVarUsedE k (lookupESubst σ z j) ≡ False)
    → isVarUsedE k (substETerm σ t) ≡ False
  @0 isVarUsedEList-subst-box-unused :
      (σ : ESubst α β) (k : Index) (ts : List (ETerm α))
    → (∀ (@0 z : Name) (j : z ∈ α) → isVarUsedEList (value j) ts ≡ True → isVarUsedE k (lookupESubst σ z j) ≡ False)
    → isVarUsedEList k (substETermList σ ts) ≡ False
  @0 isVarUsedEBr-subst-box-unused :
      (σ : ESubst α β) (k : Index) (b : EBranch α {d = d} c)
    → (∀ (@0 z : Name) (j : z ∈ α) → isVarUsedEBranch (value j) b ≡ True → isVarUsedE k (lookupESubst σ z j) ≡ False)
    → isVarUsedEBranch k (substEBranch σ b) ≡ False
  @0 isVarUsedEBrs-subst-box-unused :
      (σ : ESubst α β) (k : Index) (bs : EBranches α d cs)
    → (∀ (@0 z : Name) (j : z ∈ α) → isVarUsedEBranches (value j) bs ≡ True → isVarUsedE k (lookupESubst σ z j) ≡ False)
    → isVarUsedEBranches k (substEBranches σ bs) ≡ False

  @0 isVarUsedE-weaken-drop-suc-loc : ∀ {@0 α : Scope Name} {@0 y' : Name} (k : Index) (w : ETerm α)
                                    → isVarUsedE k w ≡ False
                                    → isVarUsedE (Suc k) (weakenETerm (subBindDrop {y = y'} subRefl) w) ≡ False
  isVarUsedE-weaken-drop-suc-loc {y' = y'} k w eq =
    trans (shift-wk (subBindDrop {y = y'} subRefl) Suc (λ i → cong value (coerce-subBindDrop-subRefl {y = y'} i)) k (λ _ → refl) w) eq
    where
      @0 liftFn : (Index → Index) → Index → Index
      liftFn _ Zero    = Zero
      liftFn f (Suc m) = Suc (f m)

      @0 shift-wk     : ∀ {@0 α β : Scope Name} (p : α ⊆ β) (f : Index → Index) → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                      → (k : Index) → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                      → (t : ETerm α) → isVarUsedE (f k) (weakenETerm p t) ≡ isVarUsedE k t
      @0 shift-wkList : ∀ {@0 α β : Scope Name} (p : α ⊆ β) (f : Index → Index) → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                      → (k : Index) → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                      → (ts : List (ETerm α)) → isVarUsedEList (f k) (weakenETermList p ts) ≡ isVarUsedEList k ts
      @0 shift-wkBr   : ∀ {@0 α β : Scope Name} {@0 d : NameData} {@0 c : NameDataCon d}
                        (p : α ⊆ β) (f : Index → Index) → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                      → (k : Index) → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                      → (b : EBranch α {d = d} c) → isVarUsedEBranch (f k) (weakenEBranch p b) ≡ isVarUsedEBranch k b
      @0 shift-wkBrs  : ∀ {@0 α β : Scope Name} {@0 d : NameData} {@0 cs : RScope (NameDataCon d)}
                        (p : α ⊆ β) (f : Index → Index) → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                      → (k : Index) → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                      → (bs : EBranches α d cs) → isVarUsedEBranches (f k) (weakenEBranches p bs) ≡ isVarUsedEBranches k bs

      @0 suc-sh : ∀ {@0 α β : Scope Name} {@0 y0 : Name} {p : α ⊆ β} {f : Index → Index}
                → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                → ∀ {@0 w} (i : w ∈ (α ▸ y0)) → value (coerce (subBindKeep {y = y0} p) i) ≡ liftFn f (value i)
      suc-sh _ (Zero ⟨ IsZero refl ⟩) = refl
      suc-sh g (Suc n ⟨ IsSuc i ⟩)    = cong Suc (g (n ⟨ i ⟩))

      @0 suc-eqf : ∀ (f : Index → Index) {k : Index} → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                 → ∀ m → eqIdx (liftFn f m) (Suc (f k)) ≡ eqIdx m (Suc k)
      suc-eqf _ _ Zero    = refl
      suc-eqf _ e (Suc m) = e m

      @0 ext-sh : ∀ {@0 α β : Scope Name} {@0 rγ : RScope Name} (r : Singleton rγ) (p : α ⊆ β) (f : Index → Index)
                → (∀ {@0 w} (i : w ∈ α) → value (coerce p i) ≡ f (value i))
                → (k : Index) → (∀ m → eqIdx (f m) (f k) ≡ eqIdx m k)
                → (b : ETerm (α ◂▸ rγ))
                → isVarUsedE (addIdx (rScopeLenIdx r) (f k)) (weakenETerm (subExtScopeKeep r p) b) ≡ isVarUsedE (addIdx (rScopeLenIdx r) k) b
      ext-sh ([] ⟨ refl ⟩) p f g k e b = shift-wk p f g k e b
      ext-sh ((Erased y0 ∷ s) ⟨ refl ⟩) p f g k e b =
        trans (cong (λ idx → isVarUsedE idx (weakenETerm (subExtScopeKeep (s ⟨ refl ⟩) (subBindKeep {y = y0} p)) b)) (sym (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) (f k))))
              (trans (ext-sh (s ⟨ refl ⟩) (subBindKeep {y = y0} p) (liftFn f) (suc-sh {y0 = y0} g) (Suc k) (suc-eqf f e) b)
                     (cong (λ idx → isVarUsedE idx b) (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) k)))
        where
          @0 addIdx-suc : (m n : Index) → addIdx m (Suc n) ≡ Suc (addIdx m n)
          addIdx-suc Zero    _ = refl
          addIdx-suc (Suc m) n = cong Suc (addIdx-suc m n)

      shift-wk _ _ _ _ _ EBox             = refl
      shift-wk _ f g k e (EVar (⟨ _ ⟩ i)) = trans (cong (λ idx → eqIdx idx (f k)) (g i)) (e (value i))
      shift-wk _ _ _ _ _ (EDef _)         = refl
      shift-wk p f g k e (ECon _ _ us)    = shift-wkList p f g k e us
      shift-wk p f g k e (ERecCon _ us)   = shift-wkList p f g k e us
      shift-wk p f g k e (ELam y0 b)      = shift-wk (subBindKeep {y = y0} p) (liftFn f) (suc-sh {y0 = y0} g) (Suc k) (suc-eqf f e) b
      shift-wk p f g k e (EApp u v)       = cong₂ _||_ (shift-wk p f g k e u) (shift-wk p f g k e v)
      shift-wk p f g k e (EProj _ u _)    = shift-wk p f g k e u
      shift-wk p f g k e (ECase _ u bs)   = cong₂ _||_ (shift-wk p f g k e u) (shift-wkBrs p f g k e bs)
      shift-wk _ _ _ _ _ (ELit _)         = refl
      shift-wk p f g k e (ELet y0 u v)    = cong₂ _||_ (shift-wk p f g k e u) (shift-wk (subBindKeep {y = y0} p) (liftFn f) (suc-sh {y0 = y0} g) (Suc k) (suc-eqf f e) v)

      shift-wkList _ _ _ _ _ []       = refl
      shift-wkList p f g k e (u ∷ us) = cong₂ _||_ (shift-wk p f g k e u) (shift-wkList p f g k e us)

      shift-wkBr p f g k e (EBBranch _ r b) = ext-sh r p f g k e b
      shift-wkBr _ _ _ _ _ (EBAbsurd _ _)   = refl

      shift-wkBrs _ _ _ _ _ EBsNil         = refl
      shift-wkBrs p f g k e (EBsCons b bs) = cong₂ _||_ (shift-wkBr p f g k e b) (shift-wkBrs p f g k e bs)

  @0 lift-box-unused :
      (σ : ESubst α β) (k : Index) {P : Index → Bool}
    → (∀ (@0 z : Name) (j : z ∈ α) → P (Suc (value j)) ≡ True → isVarUsedE k (lookupESubst σ z j) ≡ False)
    → ∀ (@0 z : Name) (j : z ∈ (α ▸ y)) → P (value j) ≡ True
    → isVarUsedE (Suc k) (lookupESubst (liftBindESubst {x = y} σ) z j) ≡ False
  lift-box-unused _ _ _ _ (Zero ⟨ IsZero refl ⟩) _ = refl
  lift-box-unused {y = y} σ k h z (Suc n ⟨ IsSuc j ⟩) used =
    trans (cong (isVarUsedE (Suc k))
                (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ) (EVar (⟨ y ⟩ inHere)) z (n ⟨ j ⟩))
                       (lookupESubst-weaken (subBindDrop subRefl) σ z (n ⟨ j ⟩))))
          (isVarUsedE-weaken-drop-suc-loc {y' = y} k (lookupESubst σ z (n ⟨ j ⟩)) (h z (n ⟨ j ⟩) used))

  @0 extKeep-box-unused :
      (r : Singleton rβ) (σ : ESubst α β) (k : Index) {P : Index → Bool}
    → (∀ (@0 z : Name) (j : z ∈ α) → P (addIdx (rScopeLenIdx r) (value j)) ≡ True → isVarUsedE k (lookupESubst σ z j) ≡ False)
    → ∀ (@0 z : Name) (j : z ∈ (α ◂▸ rβ)) → P (value j) ≡ True
    → isVarUsedE (addIdx (rScopeLenIdx r) k) (lookupESubst (extESubstKeep r σ) z j) ≡ False
  extKeep-box-unused ([] ⟨ refl ⟩) _ _ h = h
  extKeep-box-unused ((Erased y ∷ s) ⟨ refl ⟩) σ k {P = P} h z j used =
    subst0 (λ idx → isVarUsedE idx (lookupESubst (extESubstKeep (s ⟨ refl ⟩) (liftBindESubst {x = y} σ)) z j) ≡ False)
           (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) k)
           (extKeep-box-unused (s ⟨ refl ⟩) (liftBindESubst {x = y} σ) (Suc k) {P = P}
             (lift-box-unused {y = y} σ k {P = λ i → P (addIdx (rScopeLenIdx (s ⟨ refl ⟩)) i)}
               (λ w m u → h w m (subst0 (λ idx → P idx ≡ True) (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) (value m)) u)))
             z j used)
    where
      @0 addIdx-suc : (m n : Index) → addIdx m (Suc n) ≡ Suc (addIdx m n)
      addIdx-suc Zero    _ = refl
      addIdx-suc (Suc m) n = cong Suc (addIdx-suc m n)

  isVarUsedE-subst-box-unused _ _ EBox             _ = refl
  isVarUsedE-subst-box-unused _ _ (EVar (⟨ y ⟩ j)) h = h y j (eqIdx-refl (value j))
  isVarUsedE-subst-box-unused _ _ (EDef _)         _ = refl
  isVarUsedE-subst-box-unused σ k (ECon _ _ us)    h = isVarUsedEList-subst-box-unused σ k us h
  isVarUsedE-subst-box-unused σ k (ERecCon _ us)   h = isVarUsedEList-subst-box-unused σ k us h
  isVarUsedE-subst-box-unused σ k (ELam y b)       h =
    isVarUsedE-subst-box-unused (liftBindESubst {x = y} σ) (Suc k) b (lift-box-unused {y = y} σ k {P = λ i → isVarUsedE i b} h)
  isVarUsedE-subst-box-unused σ k (EApp u v)       h =
    cong₂ _||_ (isVarUsedE-subst-box-unused σ k u (λ z j eq → h z j (||-true-l eq)))
               (isVarUsedE-subst-box-unused σ k v (λ z j eq → h z j (||-true-r eq)))
  isVarUsedE-subst-box-unused σ k (EProj _ u _)    h = isVarUsedE-subst-box-unused σ k u h
  isVarUsedE-subst-box-unused σ k (ECase _ u bs)   h =
    cong₂ _||_ (isVarUsedE-subst-box-unused σ k u (λ z j eq → h z j (||-true-l eq)))
               (isVarUsedEBrs-subst-box-unused σ k bs (λ z j eq → h z j (||-true-r eq)))
  isVarUsedE-subst-box-unused _ _ (ELit _)         _ = refl
  isVarUsedE-subst-box-unused σ k (ELet y u v)     h =
    cong₂ _||_ (isVarUsedE-subst-box-unused σ k u (λ z j eq → h z j (||-true-l eq)))
               (isVarUsedE-subst-box-unused (liftBindESubst {x = y} σ) (Suc k) v
                 (lift-box-unused {y = y} σ k {P = λ i → isVarUsedE i v} (λ z j eq → h z j (||-true-r eq))))

  isVarUsedEList-subst-box-unused _ _ []       _ = refl
  isVarUsedEList-subst-box-unused σ k (u ∷ us) h =
    cong₂ _||_ (isVarUsedE-subst-box-unused σ k u (λ z j eq → h z j (||-true-l eq)))
               (isVarUsedEList-subst-box-unused σ k us (λ z j eq → h z j (||-true-r eq)))

  isVarUsedEBr-subst-box-unused σ k (EBBranch _ r b) h =
    isVarUsedE-subst-box-unused (extESubstKeep r σ) (addIdx (rScopeLenIdx r) k) b
      (extKeep-box-unused r σ k {P = λ i → isVarUsedE i b} h)
  isVarUsedEBr-subst-box-unused _ _ (EBAbsurd _ _) _ = refl

  isVarUsedEBrs-subst-box-unused _ _ EBsNil         _ = refl
  isVarUsedEBrs-subst-box-unused σ k (EBsCons b bs) h =
    cong₂ _||_ (isVarUsedEBr-subst-box-unused σ k b (λ z j eq → h z j (||-true-l eq)))
               (isVarUsedEBrs-subst-box-unused σ k bs (λ z j eq → h z j (||-true-r eq)))

  -- Helper: any variable `j` in `α ◂▸ rβ` where `lookupQtyEnv (extendQtyEnvR r Q0 qenv) j ≡ QOmega`
  -- must map under `extESubstBoxes r (ESWk subRefl)` to an `EVar` whose index differs from any `Q0` index `k`!
  @0 lookup-extESubstBoxes-not-Q0 :
      (r : Singleton rβ) (qenv : QtyEnv α)
    → (σ : ESubst α γ) (k : Index)
    → (∀ (@0 w : Name) (m : w ∈ α) → lookupQtyEnv qenv (⟨ w ⟩ m) ≡ QOmega → isVarUsedE k (lookupESubst σ w m) ≡ False)
    → ∀ (@0 z : Name) (j : z ∈ (α ◂▸ rβ))
    → lookupQtyEnv (extendQtyEnvR r Q0 qenv) (⟨ z ⟩ j) ≡ QOmega
    → isVarUsedE k (lookupESubst (extESubstBoxes r σ) z j) ≡ False
  lookup-extESubstBoxes-not-Q0 ([] ⟨ refl ⟩) _ _ _ h z j eqΩ = h z j eqΩ
  lookup-extESubstBoxes-not-Q0 {α = α} ((Erased y ∷ s) ⟨ refl ⟩) qenv σ k h z j eqΩ =
    lookup-extESubstBoxes-not-Q0 (s ⟨ refl ⟩) (QEExtend Q0 qenv) (ESCons {x = y} σ EBox) k stepFn z j eqΩ
    where
      @0 stepFn : ∀ (@0 w : Name) (m : w ∈ (α ▸ y)) → lookupQtyEnv (QEExtend Q0 qenv) (⟨ w ⟩ m) ≡ QOmega
                → isVarUsedE k (lookupESubst (ESCons {x = y} σ EBox) w m) ≡ False
      stepFn _ (Zero ⟨ IsZero refl ⟩) ()
      stepFn w (Suc n ⟨ IsSuc m ⟩) eq =
        trans (cong (isVarUsedE k) (lookupESubst-cons-there σ EBox w (n ⟨ m ⟩))) (h w (n ⟨ m ⟩) eq)

  -- Helper: comparing `lookupQtyEnv` with `Q0` vs `QOmega`
  @0 qty-not-Q0-is-QOmega : ∀ {q : Qty} → (q ≡ Q0 → ⊥) → q ≡ QOmega
  qty-not-Q0-is-QOmega {Q0}     neq = ⊥-elim (neq refl)
  qty-not-Q0-is-QOmega {QOmega} _   = refl

  -- | Theorem 1.2: Direct QTT Static Non-Interference on Production `Rules/Erasure.agda` (`Erases`)!
  --   For ANY derivation `Erases Γ qenv u e` accepted by our real TTB erasure kernel,
  --   NO `@0`-quantified variable in `qenv` can EVER appear free anywhere in the erased `λ□` term `e`!
  @0 Erases-Q0-unused :
      ∀ {Γ : Context α} {qenv : QtyEnv α} {u : Term α} {e : ETerm α}
    → Erases Γ qenv u e
    → ∀ (@0 z : Name) (k : z ∈ α) → lookupQtyEnv qenv (⟨ z ⟩ k) ≡ Q0
    → isVarUsedE (value k) e ≡ False
  @0 ErasesTermS-Q0-unused :
      ∀ {Γ : Context α} {qenv : QtyEnv α} {qs : List Qty} {us : TermS α rβ} {es : List (ETerm α)}
    → ErasesTermS Γ qenv qs us es
    → ∀ (@0 z : Name) (k : z ∈ α) → lookupQtyEnv qenv (⟨ z ⟩ k) ≡ Q0
    → isVarUsedEList (value k) es ≡ False
  @0 ErasesBranch-Q0-unused :
      ∀ {Γ : Context α} {qenv : QtyEnv α} {dt : Datatype d} {ps : TermS α (dataParScope d)} {b : Branch α c} {eb : EBranch α c}
    → ErasesBranch Γ qenv dt ps b eb
    → ∀ (@0 z : Name) (k : z ∈ α) → lookupQtyEnv qenv (⟨ z ⟩ k) ≡ Q0
    → isVarUsedEBranch (value k) eb ≡ False
  @0 ErasesBranches-Q0-unused :
      ∀ {Γ : Context α} {qenv : QtyEnv α} {dt : Datatype d} {ps : TermS α (dataParScope d)} {bs : Branches α d cs} {ebs : EBranches α d cs}
    → ErasesBranches Γ qenv dt ps bs ebs
    → ∀ (@0 z : Name) (k : z ∈ α) → lookupQtyEnv qenv (⟨ z ⟩ k) ≡ Q0
    → isVarUsedEBranches (value k) ebs ≡ False
  @0 ForcedBranchErased-Q0-unused :
      ∀ {Γ : Context α} {qenv : QtyEnv α} {dt : Datatype d} {ps : TermS α (dataParScope d)} {bs : Branches α d cs} {e : ETerm α}
    → ForcedBranchErased Γ qenv dt ps bs e
    → ∀ (@0 z : Name) (k : z ∈ α) → lookupQtyEnv qenv (⟨ z ⟩ k) ≡ Q0
    → isVarUsedE (value k) e ≡ False

  Erases-Q0-unused (ErBoxProp _ _)  _ _ _ = refl
  Erases-Q0-unused (ErBoxType _ _)  _ _ _ = refl
  Erases-Q0-unused (ErBoxLevel _ _) _ _ _ = refl
  Erases-Q0-unused {qenv = qenv} (ErVar (⟨ y ⟩ j) eqΩ) z k eq0 =
    eqIdx-neq-false-loc (λ veq → q0-neq-qomega (trans (sym eq0) (trans (lookupQtyEnv-idx-eq qenv k j (sym veq)) eqΩ)))
    where
      @0 q0-neq-qomega : Q0 ≡ QOmega → ⊥
      q0-neq-qomega ()
  Erases-Q0-unused (ErDef _ _)        _ _ _   = refl
  Erases-Q0-unused (ErDataCon _ _ es) z k eq0 = ErasesTermS-Q0-unused es z k eq0
  Erases-Q0-unused (ErRecCon _ es)    z k eq0 = ErasesTermS-Q0-unused es z k eq0
  Erases-Q0-unused (ErLam _ eb)       z k eq0 = Erases-Q0-unused eb z (inThere k) eq0
  Erases-Q0-unused (ErApp eu ev)      z k eq0 = cong₂ _||_ (Erases-Q0-unused eu z k eq0) (Erases-Q0-unused ev z k eq0)
  Erases-Q0-unused (ErApp0 _ _ eu)    z k eq0 = cong (_|| False) (Erases-Q0-unused eu z k eq0)
  Erases-Q0-unused (ErProj _ _ eu)    z k eq0 = Erases-Q0-unused eu z k eq0
  Erases-Q0-unused (ErCase _ eu ebs)  z k eq0 = cong₂ _||_ (Erases-Q0-unused eu z k eq0) (ErasesBranches-Q0-unused ebs z k eq0)
  Erases-Q0-unused (ErCaseEmpty _ _)  _ _ _   = refl
  Erases-Q0-unused (ErCaseForced _ fb) z k eq0 = ForcedBranchErased-Q0-unused fb z k eq0
  Erases-Q0-unused (ErLit _)          _ _ _   = refl
  Erases-Q0-unused (ErLet eu ev)      z k eq0 = cong₂ _||_ (Erases-Q0-unused eu z k eq0) (Erases-Q0-unused ev z (inThere k) eq0)
  Erases-Q0-unused (ErLet0 ev)        z k eq0 = Erases-Q0-unused ev z (inThere k) eq0
  Erases-Q0-unused (ErAnn eu)         z k eq0 = Erases-Q0-unused eu z k eq0

  ErasesTermS-Q0-unused ErNil         _ _ _   = refl
  ErasesTermS-Q0-unused (ErCons e es) z k eq0 = cong₂ _||_ (Erases-Q0-unused e z k eq0) (ErasesTermS-Q0-unused es z k eq0)
  ErasesTermS-Q0-unused (ErCons0 es)  z k eq0 = ErasesTermS-Q0-unused es z k eq0

  ErasesBranch-Q0-unused {d = d} {qenv = qenv} (ErBBranch c rF {erhs = erhs} er) z k eq0 =
    trans (cong (λ idx → isVarUsedE idx erhs) (sym (shiftInR-val rF k)))
          (Erases-Q0-unused er z (shiftInR rF k)
            (trans (lookupQtyEnv-extendList-shift rF (telQtys (conIndTel (sigCons sig d c))) qenv z k) eq0))
  ErasesBranch-Q0-unused (ErBAbsurd _ _) _ _ _ = refl

  ErasesBranches-Q0-unused ErBsNil          _ _ _   = refl
  ErasesBranches-Q0-unused (ErBsCons eb bs) z k eq0 =
    cong₂ _||_ (ErasesBranch-Q0-unused eb z k eq0) (ErasesBranches-Q0-unused bs z k eq0)

  ForcedBranchErased-Q0-unused {α = α} {qenv = qenv} (FBHere c rF {erhs = erhs} er _) z k eq0 =
    isVarUsedE-subst-box-unused (extESubstBoxes rF (ESWk {α = α} subRefl)) (value k) erhs checkVar
    where
      @0 checkVar : ∀ (@0 w : Name) (j : w ∈ (α ◂▸ dataFieldScope c))
                  → isVarUsedE (value j) erhs ≡ True
                  → isVarUsedE (value k) (lookupESubst (extESubstBoxes rF (ESWk {α = α} subRefl)) w j) ≡ False
      checkVar w j used =
        lookup-extESubstBoxes-not-Q0 rF qenv (ESWk {α = α} subRefl) (value k) outerCheck w j
          (qty-not-Q0-is-QOmega (λ is0 → true-neq-false (trans (sym used) (Erases-Q0-unused er w j is0))))
        where
          @0 true-neq-false : True ≡ False → ⊥
          true-neq-false ()
          @0 q0-neq-qomega : Q0 ≡ QOmega → ⊥
          q0-neq-qomega ()
          @0 outerCheck : ∀ (@0 v : Name) (m : v ∈ α) → lookupQtyEnv qenv (⟨ v ⟩ m) ≡ QOmega
                        → eqIdx (value (coerce subRefl m)) (value k) ≡ False
          outerCheck v m eqΩ =
            eqIdx-neq-false-loc (λ veq →
              q0-neq-qomega (trans (sym eq0)
                (trans (lookupQtyEnv-idx-eq qenv k m (trans (sym veq) (cong value (coerce-subRefl m)))) eqΩ)))
  ForcedBranchErased-Q0-unused (FBSkip _ _ fb) z k eq0 = ForcedBranchErased-Q0-unused fb z k eq0

  -- | Corollary 1.3: Dynamic `@0` Binder Non-Interference on Production `Rules/Erasure.agda`!
  --   Substituting ANY two erased terms `e₁, e₂` for an `@0`-bound variable in a certified erased
  --   body `eb` yields the EXACT same `λ□` term (`substETop e₁ eb ≡ substETop e₂ eb`)!
  @0 Erases-Q0-substETop-irrel :
      ∀ {Γ : Context (α ▸ x)} {qenv : QtyEnv α} {body : Term (α ▸ x)} {eb : ETerm (α ▸ x)}
    → Erases Γ (QEExtend Q0 qenv) body eb
    → (e₁ e₂ : ETerm α)
    → substETop e₁ eb ≡ substETop e₂ eb
  Erases-Q0-substETop-irrel {x = x} {eb = eb} er e₁ e₂ =
    deadLet-substETop e₁ e₂ eb (Erases-Q0-unused er x inHere refl)

  -- Helper: any `extESubstList r σ args ≡ Just σ'` agrees with `extESubstBoxes r σ` on all `QOmega` vars of `extendQtyEnvR r Q0 qenv`!
  @0 extESubstList-vs-boxes-on-QOmega :
      (r : Singleton rβ) (qenv : QtyEnv α) (σ₁ σ₂ : ESubst α β) (args : List (ETerm β)) (σ' : ESubst (α ◂▸ rβ) β)
    → (∀ (@0 w : Name) (m : w ∈ α) → lookupQtyEnv qenv (⟨ w ⟩ m) ≡ QOmega → lookupESubst σ₁ w m ≡ lookupESubst σ₂ w m)
    → extESubstList r σ₁ args ≡ Just σ'
    → ∀ (@0 z : Name) (j : z ∈ (α ◂▸ rβ))
    → lookupQtyEnv (extendQtyEnvR r Q0 qenv) (⟨ z ⟩ j) ≡ QOmega
    → lookupESubst σ' z j ≡ lookupESubst (extESubstBoxes r σ₂) z j
  extESubstList-vs-boxes-on-QOmega ([] ⟨ refl ⟩) _ _ _ [] _ h eq z j eqΩ with just-inj eq
  ... | refl = h z j eqΩ
  extESubstList-vs-boxes-on-QOmega ([] ⟨ refl ⟩) _ _ _ (_ ∷ _) _ _ ()
  extESubstList-vs-boxes-on-QOmega ((Erased _ ∷ _) ⟨ refl ⟩) _ _ _ [] _ _ ()
  extESubstList-vs-boxes-on-QOmega {α = α} ((Erased y ∷ s) ⟨ refl ⟩) qenv σ₁ σ₂ (a ∷ args) σ' h eq z j eqΩ =
    extESubstList-vs-boxes-on-QOmega (s ⟨ refl ⟩) (QEExtend Q0 qenv) (ESCons {x = y} σ₁ a) (ESCons {x = y} σ₂ EBox) args σ'
      stepFn eq z j eqΩ
    where
      @0 stepFn : ∀ (@0 w : Name) (m : w ∈ (α ▸ y)) → lookupQtyEnv (QEExtend Q0 qenv) (⟨ w ⟩ m) ≡ QOmega
                → lookupESubst (ESCons {x = y} σ₁ a) w m ≡ lookupESubst (ESCons {x = y} σ₂ EBox) w m
      stepFn _ (Zero ⟨ IsZero refl ⟩) ()
      stepFn w (Suc n ⟨ IsSuc m ⟩) eqm =
        trans (lookupESubst-cons-there σ₁ a w (n ⟨ m ⟩))
              (trans (h w (n ⟨ m ⟩) eqm) (sym (lookupESubst-cons-there σ₂ EBox w (n ⟨ m ⟩))))

  -- | Corollary 1.4: Forced `@0` Single-Branch Substitution Invariance on Production `Rules/Erasure.agda`!
  --   In ANY `FBHere` forced single-branch `@0` case split, replacing all constructor field binders
  --   with `EBox` (`substEBoxes rF erhs`) produces the EXACT same `λ□` term as substituting ANY
  --   runtime constructor argument list `args`!
  @0 Erases-forced-substEBoxes-irrel :
      ∀ {Γ : Context (α ◂▸ dataFieldScope c)} {qenv : QtyEnv α} (rF : Singleton (dataFieldScope c))
        {rhs : Term (α ◂▸ dataFieldScope c)} {erhs : ETerm (α ◂▸ dataFieldScope c)}
    → Erases Γ (extendQtyEnvR rF Q0 qenv) rhs erhs
    → ∀ (args : List (ETerm α)) (σ' : ESubst (α ◂▸ dataFieldScope c) α)
    → extESubstList rF (ESWk subRefl) args ≡ Just σ'
    → substETerm σ' erhs ≡ substEBoxes rF erhs
  Erases-forced-substEBoxes-irrel {qenv = qenv} rF {erhs = erhs} er args σ' eq =
    isVarUsedE-irrel-all erhs (λ z j used →
      extESubstList-vs-boxes-on-QOmega rF qenv (ESWk subRefl) (ESWk subRefl) args σ' (λ _ _ _ → refl) eq z j
        (qty-not-Q0-is-QOmega (λ is0 → true-neq-false (trans (sym used) (Erases-Q0-unused er z j is0)))))
    where
      @0 true-neq-false : True ≡ False → ⊥
      true-neq-false ()

---------------------------------------------------------------------------------------------------
         {- Part 2: Core Big-Step WHNF Semantics (`EvalC`) & Semantic QTT+Box Erasure -}
---------------------------------------------------------------------------------------------------

-- | Declarative big-step call-by-name WHNF operational semantics for closed Agda Core terms
--   (mirroring `Reduce.step` on closed terms `CtxEmpty`).
data EvalC : Term mempty → Term mempty → Set where
  EvCLam     : ∀ {@0 y} {b : Term (mempty ▸ y)} → EvalC (TLam y b) (TLam y b)
  EvCDataCon : ∀ {d} {c : NameDataCon d} {args : TermS mempty (dataFieldScope c)}
             → EvalC (TDataCon {d = d} c args) (TDataCon {d = d} c args)
  EvCRecCon  : ∀ {rn} {args : TermS mempty (recFieldScope rn)}
             → EvalC (TRecCon rn args) (TRecCon rn args)
  EvCLit     : ∀ {lit} → EvalC (TLit lit) (TLit lit)
  EvCData    : ∀ {d ps is} → EvalC (TData d ps is) (TData d ps is)
  EvCRec     : ∀ {rn ps} → EvalC (TRec rn ps) (TRec rn ps)
  EvCPi      : ∀ {q} {@0 y} {a b} → EvalC (TPi q y a b) (TPi q y a b)
  EvCSort    : ∀ {s} → EvalC (TSort s) (TSort s)
  EvCLevel   : EvalC TLevel TLevel
  EvCLZero   : EvalC TLZero TLZero
  EvCLSuc    : ∀ {l} → EvalC (TLSuc l) (TLSuc l)
  EvCLMax    : ∀ {l1 l2} → EvalC (TLMax l1 l2) (TLMax l1 l2)
  EvCPrimTy  : ∀ {pt} → EvalC (TPrimTy pt) (TPrimTy pt)

  EvCDefSome : ∀ {f body v}
             → getBody sig f ≡ Just body
             → EvalC body v
             → EvalC (TDef f) v
  EvCDefNone : ∀ {f}
             → getBody sig f ≡ Nothing
             → EvalC (TDef f) (TDef f)

  EvCLet     : ∀ {@0 y} {u : Term mempty} {body : Term (mempty ▸ y)} {v}
             → EvalC (substTerm (SNil ▹ y ↦ u) body) v
             → EvalC (TLet y u body) v

  EvCAnn     : ∀ {u a v}
             → EvalC u v
             → EvalC (TAnn u a) v

  EvCAppBeta : ∀ {@0 y} {u a : Term mempty} {b : Term (mempty ▸ y)} {v}
             → EvalC u (TLam y b)
             → EvalC (substTerm (SNil ▹ y ↦ a) b) v
             → EvalC (TApp u a) v

  EvCProjRec : ∀ {rn} {u : Term mempty} {args : TermS mempty (recFieldScope rn)} {f : NameProj rn} {v}
             → EvalC u (TRecCon rn args)
             → EvalC (lookupNameRinTermS args f) v
             → EvalC (TProj {rn = rn} u f) v

  EvCCaseBranch : ∀ {@0 y} {d r} {u : Term mempty} {c : NameDataCon d} {args : TermS mempty (dataFieldScope c)}
                    {bs : Branches mempty d (AllNameCon d)} {m : Type (mempty ◂▸ dataIxScope d ▸ y)}
                    {rF : Singleton (dataFieldScope c)} {body : Term (mempty ◂▸ dataFieldScope c)} {v}
                → EvalC u (TDataCon {d = d} c args)
                → lookupBranch bs c ≡ Just (rF , body)
                → EvalC (substTerm (extSubst SNil args) body) v
                → EvalC (TCase {x = y} d r u bs m) v

-- | Abstract erasability & QTT function-quantity specification (`ErasableSpec`, MetaRocq `isErasable` analogue).
--   Captures the exact semantic closure properties provided by typing + subject reduction, while
--   having a concrete ZERO-AXIOM instantiation (`pureQttSpec`) for pure `@0` QTT erasure!
record ErasableSpec : Set₁ where
  field
    IsErasable : ∀ {@0 α} → Term α → Set
    IsQ0Fn     : ∀ {@0 α} → Term α → Set
    IsQOmegaFn : ∀ {@0 α} → Term α → Set

    erasable-wk        : ∀ {p : α ⊆ β} {u : Term α} → IsErasable u → IsErasable (weakenTerm p u)
    erasable-subst     : ∀ {σ : α ⇒ β} {u : Term α} → IsErasable u → IsErasable (substTerm σ u)
    erasable-eval      : ∀ {u v : Term mempty} → IsErasable u → EvalC u v → IsErasable v
    erasable-beta      : ∀ {@0 y} {b : Term (mempty ▸ y)} {a : Term mempty}
                       → IsErasable (TLam y b) → IsErasable (substTerm (SNil ▹ y ↦ a) b)
    erasable-proj      : ∀ {rn} {args : TermS mempty (recFieldScope rn)} {f : NameProj rn}
                       → IsErasable (TRecCon rn args) → IsErasable (lookupNameRinTermS args f)
    erasable-case      : ∀ {d} {c : NameDataCon d} {args : TermS mempty (dataFieldScope c)}
                           {body : Term (mempty ◂▸ dataFieldScope c)}
                       → IsErasable (TDataCon {d = d} c args) → IsErasable (substTerm (extSubst SNil args) body)
    erasable-not-lit   : ∀ {lit} → IsErasable {α = mempty} (TLit lit) → ⊥
    erasable-not-nullary : ∀ {d} {c : NameDataCon d} {args : TermS mempty (dataFieldScope c)}
                         → IsErasable (TDataCon {d = d} c args) → dataFieldScope c ≡ mempty → ⊥

    q0fn-wk            : ∀ {p : α ⊆ β} {u : Term α} → IsQ0Fn u → IsQ0Fn (weakenTerm p u)
    q0fn-subst         : ∀ {σ : α ⇒ β} {u : Term α} → IsQ0Fn u → IsQ0Fn (substTerm σ u)
    q0fn-eval          : ∀ {u v : Term mempty} → IsQ0Fn u → EvalC u v → IsQ0Fn v

    qomegafn-wk        : ∀ {p : α ⊆ β} {u : Term α} → IsQOmegaFn u → IsQOmegaFn (weakenTerm p u)
    qomegafn-subst     : ∀ {σ : α ⇒ β} {u : Term α} → IsQOmegaFn u → IsQOmegaFn (substTerm σ u)
    q0-qomega-disjoint : ∀ {u : Term mempty} → IsQ0Fn u → IsQOmegaFn u → ⊥

open ErasableSpec

-- | Concrete ZERO-AXIOM instantiation for pure `@0` QTT erasure (`QELam0`, `QELet0`, `QECons0`, `QECaseEmpty`, `QECaseForced`)!
@0 pureQttSpec : ErasableSpec
pureQttSpec = record
  { IsErasable         = λ _ → ⊥
  ; IsQ0Fn             = λ _ → ⊥
  ; IsQOmegaFn         = λ _ → ⊤
  ; erasable-wk        = λ ()
  ; erasable-subst     = λ ()
  ; erasable-eval      = λ ()
  ; erasable-beta      = λ ()
  ; erasable-proj      = λ ()
  ; erasable-case      = λ ()
  ; erasable-not-lit   = λ ()
  ; erasable-not-nullary = λ ()
  ; q0fn-wk            = λ ()
  ; q0fn-subst         = λ ()
  ; q0fn-eval          = λ ()
  ; qomegafn-wk        = λ _ → tt
  ; qomegafn-subst     = λ _ → tt
  ; q0-qomega-disjoint = λ where () _
  }

-- | Semantic QTT + Erasable-Subterm Erasure Relation (`QErases`):
--   Mirrors every single rule of `Rules/Erasure.agda` (`Erases`, `ErasesTermS`, `ErasesBranch`,
--   `ErasesBranches`, `ForcedBranchErased`, `DefErased`).
data QErases       (E : ErasableSpec) {@0 α : Scope Name} (qenv : QtyEnv α) : Term α → ETerm α → Set
data QErasesTermS  (E : ErasableSpec) {@0 α : Scope Name} (qenv : QtyEnv α) : {@0 rβ : RScope Name} → List Qty → TermS α rβ → List (ETerm α) → Set
data QErasesBranch (E : ErasableSpec) {@0 α : Scope Name} (qenv : QtyEnv α) {@0 d : NameData} : {@0 c : NameDataCon d} → Branch α c → EBranch α c → Set
data QErasesBrs    (E : ErasableSpec) {@0 α : Scope Name} (qenv : QtyEnv α) {@0 d : NameData} : {@0 cs : RScope (NameDataCon d)} → Branches α d cs → EBranches α d cs → Set
data QForcedBranch (E : ErasableSpec) {@0 α : Scope Name} (qenv : QtyEnv α) {@0 d : NameData} : {@0 cs : RScope (NameDataCon d)} → Branches α d cs → ETerm α → Set

data QErases E {α} qenv where
  QEBox        : ∀ {u} → IsErasable E u → QErases E qenv u EBox
  QEVar        : (z : NameIn α) → lookupQtyEnv qenv z ≡ QOmega → QErases E qenv (TVar z) (EVar z)
  QEDef        : (f : NameIn defScope) → getDefQty sig f ≡ QOmega → QErases E qenv (TDef f) (EDef f)
  QEDataCon    : (d : NameData) (c : NameDataCon d)
                 {us : TermS α (dataFieldScope c)} {es : List (ETerm α)}
               → QErasesTermS E qenv (telQtys (conIndTel (sigCons sig d c))) us es
               → QErases E qenv (TDataCon {d = d} c us) (ECon d c es)
  QERecCon     : (rn : NameRec)
                 {us : TermS α (recFieldScope rn)} {es : List (ETerm α)}
               → QErasesTermS E qenv (telQtys (recConArgTel (sigRecs sig rn))) us es
               → QErases E qenv (TRecCon rn us) (ERecCon rn es)
  QELam0       : ∀ {@0 y} {body : Term (α ▸ y)} {ebody : ETerm (α ▸ y)}
               → QErases E (QEExtend Q0 qenv) body ebody
               → QErases E qenv (TLam y body) (ELam y ebody)
  QELamΩ       : ∀ {@0 y} {body : Term (α ▸ y)} {ebody : ETerm (α ▸ y)}
               → IsQOmegaFn E (TLam y body)
               → QErases E (QEExtend QOmega qenv) body ebody
               → QErases E qenv (TLam y body) (ELam y ebody)
  QEApp        : ∀ {u v eu ev}
               → QErases E qenv u eu → QErases E qenv v ev
               → QErases E qenv (TApp u v) (EApp eu ev)
  QEApp0       : ∀ {u v eu}
               → IsQ0Fn E u
               → QErases E qenv u eu
               → QErases E qenv (TApp u v) (EApp eu EBox)
  QEProj       : ∀ {rn} (f : NameProj rn) {u eu}
               → telQtyAt (recConArgTel (sigRecs sig rn)) f ≡ QOmega
               → QErases E qenv u eu
               → QErases E qenv (TProj {rn = rn} u f) (EProj rn eu (value (proj₂ f)))
  QECase       : ∀ {@0 y} (d : NameData) {r : Singleton (dataIxScope d)}
                   {u : Term α} {bs : Branches α d (AllNameCon d)} {m : Type (α ◂▸ dataIxScope d ▸ y)}
                   {eu : ETerm α} {ebs : EBranches α d (AllNameCon d)}
               → QErases E qenv u eu
               → QErasesBrs E qenv bs ebs
               → QErases E qenv (TCase {x = y} d r u bs m) (ECase d eu ebs)
  QECaseEmpty  : ∀ {@0 y} (d : NameData) {r : Singleton (dataIxScope d)}
                   {u : Term α} {bs : Branches α d (AllNameCon d)} {m : Type (α ◂▸ dataIxScope d ▸ y)}
               → AllAbsurdBranches d bs
               → QErases E qenv (TCase {x = y} d r u bs m) EBox
  QECaseForced : ∀ {@0 y} (d : NameData) {r : Singleton (dataIxScope d)}
                   {u : Term α} {bs : Branches α d (AllNameCon d)} {m : Type (α ◂▸ dataIxScope d ▸ y)}
                   {e : ETerm α}
               → QForcedBranch E qenv bs e
               → QErases E qenv (TCase {x = y} d r u bs m) e
  QELit        : (lit : Literal) → QErases E qenv (TLit lit) (ELit lit)
  QELet        : ∀ {@0 y} {u : Term α} {body : Term (α ▸ y)} {eu : ETerm α} {ev : ETerm (α ▸ y)}
               → QErases E qenv u eu
               → QErases E (QEExtend QOmega qenv) body ev
               → QErases E qenv (TLet y u body) (ELet y eu ev)
  QELet0       : ∀ {@0 y} {u : Term α} {body : Term (α ▸ y)} {ev : ETerm (α ▸ y)}
               → QErases E (QEExtend Q0 qenv) body ev
               → QErases E qenv (TLet y u body) (ELet y EBox ev)
  QEAnn        : ∀ {u a eu} → QErases E qenv u eu → QErases E qenv (TAnn u a) eu

data QErasesTermS E {α} qenv where
  QENil   : QErasesTermS E qenv [] TSNil []
  QECons  : ∀ {@0 rβ y} {qs : List Qty} {u : Term α} {us : TermS α rβ} {e : ETerm α} {es : List (ETerm α)}
          → QErases E qenv u e → QErasesTermS E qenv qs us es
          → QErasesTermS E qenv (QOmega ∷ qs) (TSCons {x = y} u us) (e ∷ es)
  QECons0 : ∀ {@0 rβ y} {qs : List Qty} {u : Term α} {us : TermS α rβ} {es : List (ETerm α)}
          → QErasesTermS E qenv qs us es
          → QErasesTermS E qenv (Q0 ∷ qs) (TSCons {x = y} u us) (EBox ∷ es)

data QErasesBranch E {α} qenv {d} where
  QEBBranch : (c : NameDataCon d) (rF : Singleton (dataFieldScope c))
              {rhs : Term (α ◂▸ dataFieldScope c)} {erhs : ETerm (α ◂▸ dataFieldScope c)}
            → QErases E (extendQtyEnvList rF (telQtys (conIndTel (sigCons sig d c))) qenv) rhs erhs
            → QErasesBranch E qenv (BBranch (sing c) rF rhs) (EBBranch (sing c) rF erhs)
  QEBAbsurd : (c : NameDataCon d) (rF : Singleton (dataFieldScope c))
            → QErasesBranch E qenv (BAbsurd (sing c) rF) (EBAbsurd (sing c) rF)

data QErasesBrs E {α} qenv {d} where
  QEBsNil  : QErasesBrs E qenv BsNil EBsNil
  QEBsCons : ∀ {@0 c cs} {b : Branch α c} {bs : Branches α d cs} {eb : EBranch α c} {ebs : EBranches α d cs}
           → QErasesBranch E qenv b eb → QErasesBrs E qenv bs ebs
           → QErasesBrs E qenv (BsCons b bs) (EBsCons eb ebs)

data QForcedBranch E {α} qenv {d} where
  QFBHere : (c : NameDataCon d) (rF : Singleton (dataFieldScope c))
            {rhs : Term (α ◂▸ dataFieldScope c)} {erhs : ETerm (α ◂▸ dataFieldScope c)}
            {@0 cs : RScope (NameDataCon d)} {bs : Branches α d cs}
          → QErases E (extendQtyEnvR rF Q0 qenv) rhs erhs
          → AllAbsurdBranches d bs
          → QForcedBranch E qenv (BsCons (BBranch (sing c) rF rhs) bs) (substEBoxes rF erhs)
  QFBSkip : (c : NameDataCon d) (rF : Singleton (dataFieldScope c))
            {@0 cs : RScope (NameDataCon d)} {bs : Branches α d cs} {e : ETerm α}
          → QForcedBranch E qenv bs e
          → QForcedBranch E qenv (BsCons (BAbsurd (sing c) rF) bs) e

-- | Closed signature erasure certificate for `QErases`.
data QDefErased (E : ErasableSpec) : NameIn defScope → Maybe (ETerm mempty) → Set where
  QDEFun   : (f : NameIn defScope) {body : Term mempty} {ebody : ETerm mempty}
           → getDefQty sig f ≡ QOmega
           → getBody sig f ≡ Just body
           → QErases E QEEmpty body ebody
           → QDefErased E f (Just ebody)
  QDEFun0  : (f : NameIn defScope)
           → getDefQty sig f ≡ Q0
           → QDefErased E f (Just EBox)
  QDEAxiom : (f : NameIn defScope)
           → getBody sig f ≡ Nothing
           → QDefErased E f Nothing

opaque
  unfolding ScopeThings RScope extScope rScopeLenIdx lookupQtyEnv extendQtyEnvR extendQtyEnvList
            extESubstKeep extESubstList extESubstBoxes substExtScopeKeep _≈ES_

  -- | Theorem 2.1: Determinism of Core big-step WHNF evaluation `EvalC`!
  @0 EvalC-det : ∀ {u v₁ v₂} → EvalC u v₁ → EvalC u v₂ → v₁ ≡ v₂
  EvalC-det EvCLam     EvCLam     = refl
  EvalC-det EvCDataCon EvCDataCon = refl
  EvalC-det EvCRecCon  EvCRecCon  = refl
  EvalC-det EvCLit     EvCLit     = refl
  EvalC-det EvCData    EvCData    = refl
  EvalC-det EvCRec     EvCRec     = refl
  EvalC-det EvCPi      EvCPi      = refl
  EvalC-det EvCSort    EvCSort    = refl
  EvalC-det EvCLevel   EvCLevel   = refl
  EvalC-det EvCLZero   EvCLZero   = refl
  EvalC-det EvCLSuc    EvCLSuc    = refl
  EvalC-det EvCLMax    EvCLMax    = refl
  EvalC-det EvCPrimTy  EvCPrimTy  = refl
  EvalC-det (EvCDefSome e1 d1) (EvCDefSome e2 d2) with just-inj (trans (sym e1) e2)
  ... | refl = EvalC-det d1 d2
  EvalC-det (EvCDefSome e1 _) (EvCDefNone e2) with trans (sym e1) e2
  ... | ()
  EvalC-det (EvCDefNone e1) (EvCDefSome e2 _) with trans (sym e1) e2
  ... | ()
  EvalC-det (EvCDefNone _) (EvCDefNone _) = refl
  EvalC-det (EvCLet d1) (EvCLet d2) = EvalC-det d1 d2
  EvalC-det (EvCAnn d1) (EvCAnn d2) = EvalC-det d1 d2
  EvalC-det (EvCAppBeta du1 db1) (EvCAppBeta du2 db2) with EvalC-det du1 du2
  ... | refl = EvalC-det db1 db2
  EvalC-det (EvCProjRec du1 df1) (EvCProjRec du2 df2) with EvalC-det du1 du2
  ... | refl = EvalC-det df1 df2
  EvalC-det (EvCCaseBranch du1 lb1 db1) (EvCCaseBranch du2 lb2 db2) with EvalC-det du1 du2
  ... | refl with just-inj (trans (sym lb1) lb2)
  ...   | refl = EvalC-det db1 db2

  -- Helper: Weakening preserves `AllAbsurdBranches`.
  @0 allAbsurd-wk : (p : α ⊆ β) {bs : Branches α d cs} → AllAbsurdBranches d bs → AllAbsurdBranches d (weakenBranches p bs)
  allAbsurd-wk _ AAbsNil        = AAbsNil
  allAbsurd-wk p (AAbsCons abs) = AAbsCons (allAbsurd-wk p abs)

  -- Helper: Substitution preserves `AllAbsurdBranches`.
  @0 allAbsurd-subst : (σ : α ⇒ β) {bs : Branches α d cs} → AllAbsurdBranches d bs → AllAbsurdBranches d (substBranches σ bs)
  allAbsurd-subst _ AAbsNil        = AAbsNil
  allAbsurd-subst σ (AAbsCons abs) = AAbsCons (allAbsurd-subst σ abs)

  -- Helper: `weakenETerm p (substEBoxes r t) ≡ substEBoxes r (weakenETerm (subExtScopeKeep r p) t)`!
  @0 weakenESubst-extBoxes : (r : Singleton rβ) (p : α ⊆ β) (σ : ESubst γ α)
                           → weakenESubst p (extESubstBoxes r σ) ≈ES extESubstBoxes r (weakenESubst p σ)
  weakenESubst-extBoxes ([] ⟨ refl ⟩) _ _ _ _ = refl
  weakenESubst-extBoxes ((Erased y ∷ s) ⟨ refl ⟩) p σ =
    weakenESubst-extBoxes (s ⟨ refl ⟩) p (ESCons {x = y} σ EBox)

  -- General pointwise version for `extESubstBoxes` + `subExtScopeKeep`:
  @0 extESubstBoxes-compESub :
      (r : Singleton rβ) (p : α ⊆ β) (τ : ESubst α γ) (σ : ESubst β γ)
    → (∀ (@0 w : Name) (m : w ∈ α) → lookupESubst τ w m ≡ lookupESubst σ w (coerce p m))
    → ∀ (@0 z : Name) (j : z ∈ (α ◂▸ rβ))
    → lookupESubst (extESubstBoxes r τ) z j ≡ lookupESubst (extESubstBoxes r σ) z (coerce (subExtScopeKeep r p) j)
  extESubstBoxes-compESub ([] ⟨ refl ⟩) _ _ _ h z j = h z j
  extESubstBoxes-compESub {α = α} ((Erased y ∷ s) ⟨ refl ⟩) p τ σ h =
    extESubstBoxes-compESub (s ⟨ refl ⟩) (subBindKeep {y = y} p) (ESCons {x = y} τ EBox) (ESCons {x = y} σ EBox) stepFn
    where
      @0 stepFn : ∀ (@0 w : Name) (m : w ∈ (α ▸ y))
                → lookupESubst (ESCons {x = y} τ EBox) w m
                  ≡ lookupESubst (ESCons {x = y} σ EBox) w (coerce (subBindKeep {y = y} p) m)
      stepFn _ (Zero ⟨ IsZero refl ⟩) = refl
      stepFn w (Suc n ⟨ IsSuc m ⟩) =
        trans (lookupESubst-cons-there τ EBox w (n ⟨ m ⟩))
              (trans (h w (n ⟨ m ⟩)) (sym (lookupESubst-cons-there σ EBox w (coerce p (n ⟨ m ⟩)))))

  @0 weakenETerm-substEBoxes :
      (r : Singleton rβ) (p : α ⊆ β) (t : ETerm (α ◂▸ rβ))
    → weakenETerm p (substEBoxes r t) ≡ substEBoxes r (weakenETerm (subExtScopeKeep r p) t)
  weakenETerm-substEBoxes {α = α} {β = β} r p t =
    trans (weakenETerm-subst p (extESubstBoxes r (ESWk {α = α} subRefl)) t)
          (trans (substETerm-ext (λ z j →
                    trans (weakenESubst-extBoxes r p (ESWk {α = α} subRefl) z j)
                          (trans (extESubstBoxes-compESub r p (weakenESubst p (ESWk {α = α} subRefl)) (ESWk {α = β} subRefl)
                                   (λ w m → trans (lookupESubst-weaken p (ESWk {α = α} subRefl) w m)
                                                  (cong (λ k → EVar (⟨ w ⟩ k))
                                                        (trans (cong (coerce p) (coerce-subRefl m))
                                                               (sym (coerce-subRefl (coerce p m)))))) z j)
                                 (sym (lookup-compESub (extESubstBoxes r (ESWk {α = β} subRefl)) (subExtScopeKeep r p) z j)))) t)
                 (sym (substETerm-weaken (extESubstBoxes r (ESWk {α = β} subRefl)) (subExtScopeKeep r p) t)))

  -- Helper: `substETerm σ (substEBoxes r t) ≡ substETerm (extESubstBoxes r σ) t`!
  @0 compESubst-extBoxes-right :
      (r : Singleton rβ) (σ : ESubst α β) (τ : ESubst γ α) (ρ : ESubst γ β)
    → compESubst σ τ ≈ES ρ
    → compESubst σ (extESubstBoxes r τ) ≈ES extESubstBoxes r ρ
  compESubst-extBoxes-right ([] ⟨ refl ⟩) _ _ _ h = h
  compESubst-extBoxes-right ((Erased y ∷ s) ⟨ refl ⟩) σ τ ρ h =
    compESubst-extBoxes-right (s ⟨ refl ⟩) σ (ESCons {x = y} τ EBox) (ESCons {x = y} ρ EBox)
      (compESubst-cons-box σ τ ρ h)

  @0 substETerm-substEBoxes :
      (r : Singleton rβ) (σ : ESubst α β) (t : ETerm (α ◂▸ rβ))
    → substETerm σ (substEBoxes r t) ≡ substETerm (extESubstBoxes r σ) t
  substETerm-substEBoxes r σ t =
    trans (substETerm-comp σ (extESubstBoxes r (ESWk subRefl)) t)
          (substETerm-ext (compESubst-extBoxes-right r σ (ESWk subRefl) σ
            (λ w m → trans (lookup-compESubst σ (ESWk subRefl) w m)
                           (cong (lookupESubst σ w) (coerce-subRefl m)))) t)

  -- Quantity weakening preservation predicate:
  @0 QtyWkPres : QtyEnv α → QtyEnv β → α ⊆ β → Set
  QtyWkPres {α = α} q₁ q₂ p =
    ∀ (@0 z : Name) (k : z ∈ α) → lookupQtyEnv q₁ (⟨ z ⟩ k) ≡ QOmega → lookupQtyEnv q₂ (⟨ z ⟩ coerce p k) ≡ QOmega

  @0 qtyWkPres-lift : ∀ {q} {q₁ : QtyEnv α} {q₂ : QtyEnv β} {p : α ⊆ β}
                    → QtyWkPres q₁ q₂ p
                    → QtyWkPres (QEExtend {x = y} q q₁) (QEExtend {x = y} q q₂) (subBindKeep {y = y} p)
  qtyWkPres-lift _ _ (Zero ⟨ IsZero refl ⟩) eq = eq
  qtyWkPres-lift h z (Suc n ⟨ IsSuc k ⟩)    eq = h z (n ⟨ k ⟩) eq

  @0 qtyWkPres-extList : (r : Singleton rβ) (qs : List Qty) {q₁ : QtyEnv α} {q₂ : QtyEnv β} {p : α ⊆ β}
                       → QtyWkPres q₁ q₂ p
                       → QtyWkPres (extendQtyEnvList r qs q₁) (extendQtyEnvList r qs q₂) (subExtScopeKeep r p)
  qtyWkPres-extList ([] ⟨ refl ⟩)             _        h = h
  qtyWkPres-extList ((Erased y ∷ s) ⟨ refl ⟩) []       h = qtyWkPres-extList (s ⟨ refl ⟩) [] (qtyWkPres-lift {y = y} h)
  qtyWkPres-extList ((Erased y ∷ s) ⟨ refl ⟩) (q ∷ qs) h = qtyWkPres-extList (s ⟨ refl ⟩) qs (qtyWkPres-lift {y = y} h)

  @0 qtyWkPres-extR : (r : Singleton rβ) (q : Qty) {q₁ : QtyEnv α} {q₂ : QtyEnv β} {p : α ⊆ β}
                    → QtyWkPres q₁ q₂ p
                    → QtyWkPres (extendQtyEnvR r q q₁) (extendQtyEnvR r q q₂) (subExtScopeKeep r p)
  qtyWkPres-extR ([] ⟨ refl ⟩)             _ h = h
  qtyWkPres-extR ((Erased y ∷ s) ⟨ refl ⟩) q h = qtyWkPres-extR (s ⟨ refl ⟩) q (qtyWkPres-lift {y = y} h)

  -- | Lemma 2.2: Weakening Closure of `QErases`!
  @0 QErases-wk :
      ∀ {E q₁ q₂} (p : α ⊆ β) → QtyWkPres q₁ q₂ p
    → ∀ {u e} → QErases E q₁ u e → QErases E q₂ (weakenTerm p u) (weakenETerm p e)
  @0 QErasesTermS-wk :
      ∀ {E q₁ q₂} (p : α ⊆ β) → QtyWkPres q₁ q₂ p
    → ∀ {qs} {us : TermS α rβ} {es} → QErasesTermS E q₁ qs us es → QErasesTermS E q₂ qs (weakenTermS p us) (weakenETermList p es)
  @0 QErasesBranch-wk :
      ∀ {E q₁ q₂} (p : α ⊆ β) → QtyWkPres q₁ q₂ p
    → ∀ {b : Branch α {d = d} c} {eb} → QErasesBranch E q₁ b eb → QErasesBranch E q₂ (weakenBranch p b) (weakenEBranch p eb)
  @0 QErasesBrs-wk :
      ∀ {E q₁ q₂} (p : α ⊆ β) → QtyWkPres q₁ q₂ p
    → ∀ {bs : Branches α d cs} {ebs} → QErasesBrs E q₁ bs ebs → QErasesBrs E q₂ (weakenBranches p bs) (weakenEBranches p ebs)
  @0 QForcedBranch-wk :
      ∀ {E q₁ q₂} (p : α ⊆ β) → QtyWkPres q₁ q₂ p
    → ∀ {bs : Branches α d cs} {e} → QForcedBranch E q₁ bs e → QForcedBranch E q₂ (weakenBranches p bs) (weakenETerm p e)

  QErases-wk {E = E} p _  (QEBox isEr)          = QEBox (erasable-wk E isEr)
  QErases-wk         p hp (QEVar (⟨ z ⟩ k) eqΩ) = QEVar (⟨ z ⟩ coerce p k) (hp z k eqΩ)
  QErases-wk         _ _  (QEDef f eqΩ)         = QEDef f eqΩ
  QErases-wk         p hp (QEDataCon d c es)    = QEDataCon d c (QErasesTermS-wk p hp es)
  QErases-wk         p hp (QERecCon rn es)      = QERecCon rn (QErasesTermS-wk p hp es)
  QErases-wk         p hp (QELam0 eb)           = QELam0 (QErases-wk (subBindKeep p) (qtyWkPres-lift hp) eb)
  QErases-wk {E = E} p hp (QELamΩ qΩ eb)        = QELamΩ (qomegafn-wk E qΩ) (QErases-wk (subBindKeep p) (qtyWkPres-lift hp) eb)
  QErases-wk         p hp (QEApp eu ev)         = QEApp (QErases-wk p hp eu) (QErases-wk p hp ev)
  QErases-wk {E = E} p hp (QEApp0 q0 eu)        = QEApp0 (q0fn-wk E q0) (QErases-wk p hp eu)
  QErases-wk         p hp (QEProj f eqΩ eu)     = QEProj f eqΩ (QErases-wk p hp eu)
  QErases-wk         p hp (QECase d eu ebs)     = QECase d (QErases-wk p hp eu) (QErasesBrs-wk p hp ebs)
  QErases-wk         p _  (QECaseEmpty d abs)   = QECaseEmpty d (allAbsurd-wk p abs)
  QErases-wk         p hp (QECaseForced d fb)   = QECaseForced d (QForcedBranch-wk p hp fb)
  QErases-wk         _ _  (QELit lit)           = QELit lit
  QErases-wk         p hp (QELet eu ev)         = QELet (QErases-wk p hp eu) (QErases-wk (subBindKeep p) (qtyWkPres-lift hp) ev)
  QErases-wk         p hp (QELet0 ev)           = QELet0 (QErases-wk (subBindKeep p) (qtyWkPres-lift hp) ev)
  QErases-wk         p hp (QEAnn eu)            = QEAnn (QErases-wk p hp eu)

  QErasesTermS-wk _ _  QENil           = QENil
  QErasesTermS-wk p hp (QECons e es)   = QECons (QErases-wk p hp e) (QErasesTermS-wk p hp es)
  QErasesTermS-wk p hp (QECons0 es)    = QECons0 (QErasesTermS-wk p hp es)

  QErasesBranch-wk p hp (QEBBranch c rF er) =
    QEBBranch c rF (QErases-wk (subExtScopeKeep rF p) (qtyWkPres-extList rF _ hp) er)
  QErasesBranch-wk _ _ (QEBAbsurd c rF) = QEBAbsurd c rF

  QErasesBrs-wk _ _  QEBsNil          = QEBsNil
  QErasesBrs-wk p hp (QEBsCons eb bs) = QEBsCons (QErasesBranch-wk p hp eb) (QErasesBrs-wk p hp bs)

  QForcedBranch-wk p hp (QFBHere c rF {erhs = erhs} er abs) =
    transport (QForcedBranch _ _ _) (sym (weakenETerm-substEBoxes rF p erhs))
      (QFBHere c rF (QErases-wk (subExtScopeKeep rF p) (qtyWkPres-extR rF Q0 hp) er) (allAbsurd-wk p abs))
  QForcedBranch-wk p hp (QFBSkip c rF fb) = QFBSkip c rF (QForcedBranch-wk p hp fb)

  -- Pointwise QTT Substitution Relation: ONLY requires `QErases` on `QOmega` variables (`Q0` variables are vacuously free!)
  @0 QSubstRel : (E : ErasableSpec) → QtyEnv α → QtyEnv β → (α ⇒ β) → ESubst α β → Set
  QSubstRel {α = α} E q₁ q₂ σ eσ =
    ∀ (@0 z : Name) (k : z ∈ α)
    → lookupQtyEnv q₁ (⟨ z ⟩ k) ≡ QOmega
    → QErases E q₂ (lookupSubst σ z k) (lookupESubst eσ z k)

  @0 lookupSubst-cons-there : (σ : α ⇒ β) (u : Term β) (@0 z : Name) (k : z ∈ α)
                            → lookupSubst (σ ▹ y ↦ u) z (inThere k) ≡ lookupSubst σ z k
  lookupSubst-cons-there _ _ _ (Zero  ⟨ IsZero refl ⟩) = refl
  lookupSubst-cons-there _ _ _ (Suc _ ⟨ IsSuc _ ⟩)     = refl

  @0 lookupSubst-weaken : (p : β ⊆ γ) (σ : α ⇒ β) (@0 z : Name) (k : z ∈ α)
                        → lookupSubst (weakenSubst p σ) z k ≡ weakenTerm p (lookupSubst σ z k)
  lookupSubst-weaken _ SNil           _ (_ ⟨ () ⟩)
  lookupSubst-weaken _ (SCons _ _)    _ (Zero ⟨ IsZero refl ⟩) = refl
  lookupSubst-weaken p (SCons σ u)    z (Suc n ⟨ IsSuc k ⟩)    =
    trans (lookupSubst-cons-there (weakenSubst p σ) (weakenTerm p u) z (n ⟨ k ⟩))
          (trans (lookupSubst-weaken p σ z (n ⟨ k ⟩))
                 (cong (weakenTerm p) (sym (lookupSubst-cons-there σ u z (n ⟨ k ⟩)))))

  @0 qSubstRel-lift :
      ∀ {E q} {q₁ : QtyEnv α} {q₂ : QtyEnv β} {σ : α ⇒ β} {eσ : ESubst α β}
    → QSubstRel E q₁ q₂ σ eσ
    → QSubstRel E (QEExtend {x = y} q q₁) (QEExtend {x = y} q q₂) (liftBindSubst {x = y} {y = y} σ) (liftBindESubst {x = y} eσ)
  qSubstRel-lift {y = y} _ _ (Zero ⟨ IsZero refl ⟩) eqΩ = QEVar (⟨ y ⟩ inHere) eqΩ
  qSubstRel-lift {y = y} {q = q} {q₂ = q₂} {σ = σ} {eσ = eσ} h z (Suc n ⟨ IsSuc k ⟩) eqΩ =
    transport (λ t → QErases _ _ t _)
              (sym (trans (lookupSubst-cons-there (weakenSubst (subBindDrop subRefl) σ) (TVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
                          (lookupSubst-weaken (subBindDrop subRefl) σ z (n ⟨ k ⟩))))
              (transport (QErases _ _ _)
                         (sym (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) eσ) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
                                     (lookupESubst-weaken (subBindDrop subRefl) eσ z (n ⟨ k ⟩))))
                         (QErases-wk (subBindDrop {y = y} subRefl)
                           (λ w m eqm → transport (λ idx → lookupQtyEnv (QEExtend q q₂) (⟨ w ⟩ idx) ≡ QOmega)
                                                  (sym (coerce-subBindDrop-subRefl {y = y} m)) eqm)
                           (h z (n ⟨ k ⟩) eqΩ)))

  @0 qSubstRel-extList :
      (r : Singleton rβ) (qs : List Qty)
      {E : ErasableSpec} {q₁ : QtyEnv α} {q₂ : QtyEnv β} {σ : α ⇒ β} {eσ : ESubst α β}
    → QSubstRel E q₁ q₂ σ eσ
    → QSubstRel E (extendQtyEnvList r qs q₁) (extendQtyEnvList r qs q₂) (substExtScopeKeep r σ) (extESubstKeep r eσ)
  qSubstRel-extList ([] ⟨ refl ⟩)             _        h = h
  qSubstRel-extList ((Erased y ∷ s) ⟨ refl ⟩) []       {σ = σ} {eσ = eσ} h =
    qSubstRel-extList (s ⟨ refl ⟩) [] (qSubstRel-lift {y = y} {q = QOmega} {σ = σ} {eσ = eσ} h)
  qSubstRel-extList ((Erased y ∷ s) ⟨ refl ⟩) (q ∷ qs) {σ = σ} {eσ = eσ} h =
    qSubstRel-extList (s ⟨ refl ⟩) qs (qSubstRel-lift {y = y} {q = q} {σ = σ} {eσ = eσ} h)

  @0 qSubstRel-extR :
      (r : Singleton rβ) (q : Qty)
      {E : ErasableSpec} {q₁ : QtyEnv α} {q₂ : QtyEnv β} {σ : α ⇒ β} {eσ : ESubst α β}
    → QSubstRel E q₁ q₂ σ eσ
    → QSubstRel E (extendQtyEnvR r q q₁) (extendQtyEnvR r q q₂) (substExtScopeKeep r σ) (extESubstKeep r eσ)
  qSubstRel-extR ([] ⟨ refl ⟩)             _ h = h
  qSubstRel-extR ((Erased y ∷ s) ⟨ refl ⟩) q {σ = σ} {eσ = eσ} h =
    qSubstRel-extR (s ⟨ refl ⟩) q (qSubstRel-lift {y = y} {q = q} {σ = σ} {eσ = eσ} h)

  -- | Theorem 2.3: Simultaneous QTT Substitution Closure of `QErases`!
  @0 QErases-subst :
      ∀ {E q₁ q₂} {σ : α ⇒ β} {eσ : ESubst α β} → QSubstRel E q₁ q₂ σ eσ
    → ∀ {u e} → QErases E q₁ u e → QErases E q₂ (substTerm σ u) (substETerm eσ e)
  @0 QErasesTermS-subst :
      ∀ {E q₁ q₂} {σ : α ⇒ β} {eσ : ESubst α β} → QSubstRel E q₁ q₂ σ eσ
    → ∀ {qs} {us : TermS α rβ} {es} → QErasesTermS E q₁ qs us es → QErasesTermS E q₂ qs (substTermS σ us) (substETermList eσ es)
  @0 QErasesBranch-subst :
      ∀ {E q₁ q₂} {σ : α ⇒ β} {eσ : ESubst α β} → QSubstRel E q₁ q₂ σ eσ
    → ∀ {b : Branch α {d = d} c} {eb} → QErasesBranch E q₁ b eb → QErasesBranch E q₂ (substBranch σ b) (substEBranch eσ eb)
  @0 QErasesBrs-subst :
      ∀ {E q₁ q₂} {σ : α ⇒ β} {eσ : ESubst α β} → QSubstRel E q₁ q₂ σ eσ
    → ∀ {bs : Branches α d cs} {ebs} → QErasesBrs E q₁ bs ebs → QErasesBrs E q₂ (substBranches σ bs) (substEBranches eσ ebs)
  @0 QForcedBranch-subst :
      ∀ {E q₁ q₂} {σ : α ⇒ β} {eσ : ESubst α β} → QSubstRel E q₁ q₂ σ eσ
    → ∀ {bs : Branches α d cs} {e} → QForcedBranch E q₁ bs e → QForcedBranch E q₂ (substBranches σ bs) (substETerm eσ e)

  QErases-subst {E = E} _ (QEBox isEr)          = QEBox (erasable-subst E isEr)
  QErases-subst         h (QEVar (⟨ z ⟩ k) eqΩ) = h z k eqΩ
  QErases-subst         _ (QEDef f eqΩ)         = QEDef f eqΩ
  QErases-subst         h (QEDataCon d c es)    = QEDataCon d c (QErasesTermS-subst h es)
  QErases-subst         h (QERecCon rn es)      = QERecCon rn (QErasesTermS-subst h es)
  QErases-subst {σ = σ} {eσ = eσ} h (QELam0 eb) =
    QELam0 (QErases-subst (qSubstRel-lift {σ = σ} {eσ = eσ} h) eb)
  QErases-subst {E = E} {σ = σ} {eσ = eσ} h (QELamΩ qΩ eb) =
    QELamΩ (qomegafn-subst E qΩ) (QErases-subst (qSubstRel-lift {σ = σ} {eσ = eσ} h) eb)
  QErases-subst         h (QEApp eu ev)         = QEApp (QErases-subst h eu) (QErases-subst h ev)
  QErases-subst {E = E} h (QEApp0 q0 eu)        = QEApp0 (q0fn-subst E q0) (QErases-subst h eu)
  QErases-subst         h (QEProj f eqΩ eu)     = QEProj f eqΩ (QErases-subst h eu)
  QErases-subst         h (QECase d eu ebs)     = QECase d (QErases-subst h eu) (QErasesBrs-subst h ebs)
  QErases-subst {σ = σ} _ (QECaseEmpty d abs)   = QECaseEmpty d (allAbsurd-subst σ abs)
  QErases-subst         h (QECaseForced d fb)   = QECaseForced d (QForcedBranch-subst h fb)
  QErases-subst         _ (QELit lit)           = QELit lit
  QErases-subst {σ = σ} {eσ = eσ} h (QELet eu ev) =
    QELet (QErases-subst h eu) (QErases-subst (qSubstRel-lift {σ = σ} {eσ = eσ} h) ev)
  QErases-subst {σ = σ} {eσ = eσ} h (QELet0 ev) =
    QELet0 (QErases-subst (qSubstRel-lift {σ = σ} {eσ = eσ} h) ev)
  QErases-subst         h (QEAnn eu)            = QEAnn (QErases-subst h eu)

  QErasesTermS-subst _ QENil         = QENil
  QErasesTermS-subst h (QECons e es) = QECons (QErases-subst h e) (QErasesTermS-subst h es)
  QErasesTermS-subst h (QECons0 es)  = QECons0 (QErasesTermS-subst h es)

  QErasesBranch-subst {σ = σ} {eσ = eσ} h (QEBBranch c rF er) =
    QEBBranch c rF (QErases-subst (qSubstRel-extList rF _ {σ = σ} {eσ = eσ} h) er)
  QErasesBranch-subst _ (QEBAbsurd c rF) = QEBAbsurd c rF

  QErasesBrs-subst _ QEBsNil          = QEBsNil
  QErasesBrs-subst h (QEBsCons eb bs) = QEBsCons (QErasesBranch-subst h eb) (QErasesBrs-subst h bs)

  QForcedBranch-subst {σ = σ} {eσ = eσ} h (QFBHere c rF {erhs = erhs} er abs) =
    transport (QForcedBranch _ _ _)
              (sym (trans (substETerm-substEBoxes rF eσ erhs)
                          (sym (trans (substETerm-comp (extESubstBoxes rF (ESWk subRefl)) (extESubstKeep rF eσ) erhs)
                                      (substETerm-ext (extBoxes-keep-comp rF eσ) erhs)))))
              (QFBHere c rF (QErases-subst (qSubstRel-extR rF Q0 {σ = σ} {eσ = eσ} h) er) (allAbsurd-subst σ abs))
    where
      @0 extBoxes-keep-comp-gen :
          ∀ {@0 α β γ : Scope Name} {@0 rβ : RScope Name}
          (r : Singleton rβ) (τ : ESubst β γ) (σ' : ESubst α β) (ρ : ESubst α γ)
        → compESubst τ σ' ≈ES ρ
        → compESubst (extESubstBoxes r τ) (extESubstKeep r σ') ≈ES extESubstBoxes r ρ
      extBoxes-keep-comp-gen ([] ⟨ refl ⟩) _ _ _ eq = eq
      extBoxes-keep-comp-gen ((Erased y ∷ s) ⟨ refl ⟩) τ σ' ρ eq =
        extBoxes-keep-comp-gen (s ⟨ refl ⟩) (ESCons {x = y} τ EBox) (liftBindESubst {x = y} σ') (ESCons {x = y} ρ EBox)
          (compESubst-cons-lift τ σ' ρ EBox eq)

      @0 extBoxes-keep-comp :
          ∀ {@0 α β : Scope Name} {@0 rβ : RScope Name} (r : Singleton rβ) (σ' : ESubst α β)
        → compESubst (extESubstBoxes r (ESWk subRefl)) (extESubstKeep r σ') ≈ES extESubstBoxes r σ'
      extBoxes-keep-comp r σ' =
        extBoxes-keep-comp-gen r (ESWk subRefl) σ' σ' (λ w m →
          trans (lookup-compESubst (ESWk subRefl) σ' w m) (substETerm-id (lookupESubst σ' w m)))
  QForcedBranch-subst h (QFBSkip c rF fb) = QFBSkip c rF (QForcedBranch-subst h fb)

---------------------------------------------------------------------------------------------------
      {- Part 3: Core-to-`λ□` Big-Step Erasure Simulation (`QErases-sim` — MetaRocq Analogue) -}
---------------------------------------------------------------------------------------------------

opaque
  unfolding ScopeThings RScope extScope rScopeLenIdx lookupQtyEnv extendQtyEnvR extendQtyEnvList
            extESubstKeep extESubstList extESubstBoxes _≈ES_ QSubstRel

  -- Helper: `QDefErased` lookup on `QOmega` definitions
  @0 QDefErased-just :
      ∀ {E : ErasableSpec} {f : NameIn defScope} {m : Maybe (ETerm mempty)} {body : Term mempty}
    → QDefErased E f m → getDefQty sig f ≡ QOmega → getBody sig f ≡ Just body
    → Σ[ eb ∈ ETerm mempty ] (m ≡ Just eb × QErases E QEEmpty body eb)
  QDefErased-just (QDEFun _ _ eb1 er) _ eb2 with just-inj (trans (sym eb1) eb2)
  ... | refl = _ , (refl , er)
  QDefErased-just (QDEFun0 _ q0) qΩ _ with trans (sym q0) qΩ
  ... | ()
  QDefErased-just (QDEAxiom _ nb) _ jb with trans (sym nb) jb
  ... | ()

  @0 QDefErased-nothing :
      ∀ {E : ErasableSpec} {f : NameIn defScope} {m : Maybe (ETerm mempty)}
    → QDefErased E f m → getDefQty sig f ≡ QOmega → getBody sig f ≡ Nothing
    → m ≡ Nothing
  QDefErased-nothing (QDEFun _ _ jb _) _ nb with trans (sym jb) nb
  ... | ()
  QDefErased-nothing (QDEFun0 _ q0) qΩ _ with trans (sym q0) qΩ
  ... | ()
  QDefErased-nothing (QDEAxiom _ _) _ _ = refl

  @0 lookupNameRinTermS-there : (u : Term α) (us : TermS α rγ) (@0 z : Name) (p : rγ ∋ z)
                              → lookupNameRinTermS (TSCons {x = y} u us) (⟨ z ⟩ (Suc (value p) ⟨ IsSucR (proof p) ⟩))
                                ≡ lookupNameRinTermS us (⟨ z ⟩ p)
  lookupNameRinTermS-there _ _ _ (Zero  ⟨ IsZeroR refl ⟩) = refl
  lookupNameRinTermS-there _ _ _ (Suc _ ⟨ IsSucR _ ⟩)     = refl

  @0 telQtyAt-there : (q : Qty) (a : Type β) (tel : Telescope (β ▸ y) rγ) (@0 z : Name) (p : rγ ∋ z)
                    → telQtyAt (ExtendTel q y a tel) (⟨ z ⟩ (Suc (value p) ⟨ IsSucR (proof p) ⟩))
                      ≡ telQtyAt tel (⟨ z ⟩ p)
  telQtyAt-there _ _ _ _ (Zero  ⟨ IsZeroR refl ⟩) = refl
  telQtyAt-there _ _ _ _ (Suc _ ⟨ IsSucR _ ⟩)     = refl

  -- Helper: projecting a `QOmega` record field from `QErasesTermS` hits `lookupEListIdx = Just e` with `QErases`!
  @0 QErasesTermS-proj :
      ∀ {E : ErasableSpec} {qenv : QtyEnv α} {rγ : RScope Name}
        (tel : Telescope β rγ) (f : NameInR rγ)
        {args : TermS α rγ} {es : List (ETerm α)}
    → QErasesTermS E qenv (telQtys tel) args es
    → telQtyAt tel f ≡ QOmega
    → Σ[ e ∈ ETerm α ] (lookupEListIdx es (value (proj₂ f)) ≡ Just e × QErases E qenv (lookupNameRinTermS args f) e)
  QErasesTermS-proj EmptyTel (⟨ _ ⟩ (_ ⟨ () ⟩)) _ _
  QErasesTermS-proj (ExtendTel QOmega _ _ _) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) (QECons er _) _ =
    _ , (refl , er)
  QErasesTermS-proj (ExtendTel Q0 _ _ _) (⟨ _ ⟩ (Zero ⟨ IsZeroR refl ⟩)) _ ()
  QErasesTermS-proj (ExtendTel QOmega _ a tel) (⟨ z ⟩ (Suc n ⟨ IsSucR p ⟩)) (QECons {u = u} {us = us} _ rest) eqΩ =
    let (e , le , re) = QErasesTermS-proj tel (⟨ z ⟩ (n ⟨ p ⟩)) rest
                          (trans (sym (telQtyAt-there QOmega a tel z (n ⟨ p ⟩))) eqΩ)
    in e , (le , transport (λ t → QErases _ _ t e) (sym (lookupNameRinTermS-there u us z (n ⟨ p ⟩))) re)
  QErasesTermS-proj (ExtendTel Q0 _ a tel) (⟨ z ⟩ (Suc n ⟨ IsSucR p ⟩)) (QECons0 {u = u} {us = us} rest) eqΩ =
    let (e , le , re) = QErasesTermS-proj tel (⟨ z ⟩ (n ⟨ p ⟩)) rest
                          (trans (sym (telQtyAt-there Q0 a tel z (n ⟨ p ⟩))) eqΩ)
    in e , (le , transport (λ t → QErases _ _ t e) (sym (lookupNameRinTermS-there u us z (n ⟨ p ⟩))) re)

  -- Helper: `AllAbsurdBranches d bs` makes `lookupBranch bs c ≡ Just _` impossible!
  @0 allAbsurd-lookupBranch-nothing :
      ∀ {bs : Branches α d cs} → AllAbsurdBranches d bs → (c : NameDataCon d) → lookupBranch bs c ≡ Nothing
  allAbsurd-lookupBranch-nothing AAbsNil _ = refl
  allAbsurd-lookupBranch-nothing (AAbsCons {c = c'} abs) c with decNamesInR c' c
  ... | (True  ⟨ refl ⟩) = refl
  ... | (False ⟨ _    ⟩) = allAbsurd-lookupBranch-nothing abs c

  -- Helper: `QErasesBrs` preserves branch lookup!
  @0 QErasesBrs-lookup :
      ∀ {E : ErasableSpec} {qenv : QtyEnv α} {bs : Branches α d cs} {ebs : EBranches α d cs}
        {c : NameDataCon d} {rF : Singleton (dataFieldScope c)} {body : Term (α ◂▸ dataFieldScope c)}
    → QErasesBrs E qenv bs ebs
    → lookupBranch bs c ≡ Just (rF , body)
    → Σ[ erhs ∈ ETerm (α ◂▸ dataFieldScope c) ]
        (lookupEBranch c ebs ≡ Just (EBBranch (sing c) rF erhs)
         × QErases E (extendQtyEnvList rF (telQtys (conIndTel (sigCons sig d c))) qenv) body erhs)
  QErasesBrs-lookup QEBsNil ()
  QErasesBrs-lookup {α = α} {d = d} {E = E} {qenv = qenv} {c = c} (QEBsCons (QEBBranch c' rF' er) rest) lb with decNamesInR c' c | decNamesInR c c'
  ... | (True  ⟨ refl ⟩) | (True  ⟨ refl ⟩) = finish (cong fst (just-inj lb)) (cong snd (just-inj lb)) er
    where
      @0 finish : ∀ {rF1 rF2 : Singleton (dataFieldScope c)} {b1 b2 : Term (α ◂▸ dataFieldScope c)} {erhs : ETerm (α ◂▸ dataFieldScope c)}
                → rF1 ≡ rF2 → b1 ≡ b2
                → QErases E (extendQtyEnvList rF1 (telQtys (conIndTel (sigCons sig d c))) qenv) b1 erhs
                → Σ[ erhs' ∈ ETerm (α ◂▸ dataFieldScope c) ]
                    (Just (EBBranch (sing c) rF1 erhs) ≡ Just (EBBranch (sing c) rF2 erhs')
                     × QErases E (extendQtyEnvList rF2 (telQtys (conIndTel (sigCons sig d c))) qenv) b2 erhs')
      finish refl refl er' = _ , (refl , er')
  ... | (True  ⟨ refl ⟩) | (False ⟨ neq ⟩) = ⊥-elim (neq refl)
  ... | (False ⟨ neq ⟩)  | (True  ⟨ refl ⟩) = ⊥-elim (neq refl)
  ... | (False ⟨ _ ⟩)    | (False ⟨ _ ⟩) = QErasesBrs-lookup rest lb
  QErasesBrs-lookup {c = c} (QEBsCons (QEBAbsurd c' _) rest) lb with decNamesInR c' c | decNamesInR c c'
  ... | (True  ⟨ refl ⟩) | _ = ⊥-elim (nothing-neq-just lb)
    where
      @0 nothing-neq-just : ∀ {A : Set} {x : A} → Nothing ≡ Just x → ⊥
      nothing-neq-just ()
  ... | (False ⟨ neq ⟩)  | (True  ⟨ refl ⟩) = ⊥-elim (neq refl)
  ... | (False ⟨ _ ⟩)    | (False ⟨ _ ⟩) = QErasesBrs-lookup rest lb

  -- Helper: `QForcedBranch` + `lookupBranch bs c ≡ Just (rF , body)` extracts the exact forced branch!
  @0 QForcedBranch-lookup :
      ∀ {E : ErasableSpec} {qenv : QtyEnv α} {bs : Branches α d cs} {e : ETerm α}
        {c : NameDataCon d} {rF : Singleton (dataFieldScope c)} {body : Term (α ◂▸ dataFieldScope c)}
    → QForcedBranch E qenv bs e
    → lookupBranch bs c ≡ Just (rF , body)
    → Σ[ erhs ∈ ETerm (α ◂▸ dataFieldScope c) ]
        (e ≡ substEBoxes rF erhs × QErases E (extendQtyEnvR rF Q0 qenv) body erhs)
  QForcedBranch-lookup {α = α} {E = E} {qenv = qenv} {c = c} (QFBHere c' rF' er abs) lb with decNamesInR c' c
  ... | (True  ⟨ refl ⟩) = finish (cong fst (just-inj lb)) (cong snd (just-inj lb)) er
    where
      @0 finish : ∀ {rF1 rF2 : Singleton (dataFieldScope c)} {b1 b2 : Term (α ◂▸ dataFieldScope c)} {erhs : ETerm (α ◂▸ dataFieldScope c)}
                → rF1 ≡ rF2 → b1 ≡ b2
                → QErases E (extendQtyEnvR rF1 Q0 qenv) b1 erhs
                → Σ[ erhs' ∈ ETerm (α ◂▸ dataFieldScope c) ]
                    (substEBoxes rF1 erhs ≡ substEBoxes rF2 erhs' × QErases E (extendQtyEnvR rF2 Q0 qenv) b2 erhs')
      finish refl refl er' = _ , (refl , er')
  ... | (False ⟨ _ ⟩) = ⊥-elim (just-neq-nothing (trans (sym lb) (allAbsurd-lookupBranch-nothing abs c)))
    where
      @0 just-neq-nothing : ∀ {A : Set} {x : A} → Just x ≡ Nothing → ⊥
      just-neq-nothing ()
  QForcedBranch-lookup {c = c} (QFBSkip c' _ fb) lb with decNamesInR c' c
  ... | (True  ⟨ refl ⟩) = ⊥-elim (nothing-neq-just lb)
    where
      @0 nothing-neq-just : ∀ {A : Set} {x : A} → Nothing ≡ Just x → ⊥
      nothing-neq-just ()
  ... | (False ⟨ _ ⟩) = QForcedBranch-lookup fb lb

  -- Helper: extending `QSubstRel` across constructor field `TermS` and erased `List (ETerm mempty)`!
  @0 QErasesTermS-extSubst :
      ∀ {E : ErasableSpec} {q₁ : QtyEnv α} {rF : Singleton rβ}
        {σ : α ⇒ mempty} {eσ : ESubst α mempty}
        {qs : List Qty} {args : TermS mempty rβ} {es : List (ETerm mempty)}
    → QSubstRel E q₁ QEEmpty σ eσ
    → QErasesTermS E QEEmpty qs args es
    → Σ[ eσ' ∈ ESubst (α ◂▸ rβ) mempty ]
        (extESubstList rF eσ es ≡ Just eσ'
         × QSubstRel E (extendQtyEnvList rF qs q₁) QEEmpty (extSubst σ args) eσ')
  QErasesTermS-extSubst {rF = ([] ⟨ refl ⟩)} h QENil = _ , (refl , h)
  QErasesTermS-extSubst {E = E} {q₁ = q₁} {rF = ((Erased y ∷ s) ⟨ refl ⟩)} {σ = σ} {eσ = eσ} h (QECons {u = a} {e = ea} er rest) =
    QErasesTermS-extSubst {rF = s ⟨ refl ⟩} (stepFn h er) rest
    where
      @0 stepFn : QSubstRel E q₁ QEEmpty σ eσ → QErases E QEEmpty a ea
                → QSubstRel E (QEExtend {x = y} QOmega q₁) QEEmpty (σ ▹ y ↦ a) (ESCons {x = y} eσ ea)
      stepFn _  ea' _ (Zero ⟨ IsZero refl ⟩) _ = ea'
      stepFn h' _   z (Suc n ⟨ IsSuc k ⟩) eqΩ =
        transport (λ t → QErases E QEEmpty t _) (sym (lookupSubst-cons-there σ a z (n ⟨ k ⟩)))
                  (transport (QErases E QEEmpty _) (sym (lookupESubst-cons-there eσ ea z (n ⟨ k ⟩))) (h' z (n ⟨ k ⟩) eqΩ))
  QErasesTermS-extSubst {E = E} {q₁ = q₁} {rF = ((Erased y ∷ s) ⟨ refl ⟩)} {σ = σ} {eσ = eσ} h (QECons0 {u = a} rest) =
    QErasesTermS-extSubst {rF = s ⟨ refl ⟩} (stepFn h) rest
    where
      @0 stepFn : QSubstRel E q₁ QEEmpty σ eσ
                → QSubstRel E (QEExtend {x = y} Q0 q₁) QEEmpty (σ ▹ y ↦ a) (ESCons {x = y} eσ EBox)
      stepFn _  _ (Zero ⟨ IsZero refl ⟩) ()
      stepFn h' z (Suc n ⟨ IsSuc k ⟩) eqΩ =
        transport (λ t → QErases E QEEmpty t _) (sym (lookupSubst-cons-there σ a z (n ⟨ k ⟩)))
                  (transport (QErases E QEEmpty _) (sym (lookupESubst-cons-there eσ EBox z (n ⟨ k ⟩))) (h' z (n ⟨ k ⟩) eqΩ))

  -- Helper: extending `QSubstRel` for a forced `Q0` branch (`extendQtyEnvR rF Q0 q₁`) — EVERY new binder is `Q0`!
  @0 QForced-extSubst :
      ∀ {E : ErasableSpec} {q₁ : QtyEnv α} (rF : Singleton rβ)
        {σ : α ⇒ mempty} {eσ : ESubst α mempty}
        (args : TermS mempty rβ)
    → QSubstRel E q₁ QEEmpty σ eσ
    → QSubstRel E (extendQtyEnvR rF Q0 q₁) QEEmpty (extSubst σ args) (extESubstBoxes rF eσ)
  QForced-extSubst ([] ⟨ refl ⟩) TSNil h = h
  QForced-extSubst {E = E} {q₁ = q₁} ((Erased y ∷ s) ⟨ refl ⟩) {σ = σ} {eσ = eσ} (TSCons a args) h =
    QForced-extSubst (s ⟨ refl ⟩) args (stepFn h)
    where
      @0 stepFn : QSubstRel E q₁ QEEmpty σ eσ
                → QSubstRel E (QEExtend {x = y} Q0 q₁) QEEmpty (σ ▹ y ↦ a) (ESCons {x = y} eσ EBox)
      stepFn _  _ (Zero ⟨ IsZero refl ⟩) ()
      stepFn h' z (Suc n ⟨ IsSuc k ⟩) eqΩ =
        transport (λ t → QErases E QEEmpty t _) (sym (lookupSubst-cons-there σ a z (n ⟨ k ⟩)))
                  (transport (QErases E QEEmpty _) (sym (lookupESubst-cons-there eσ EBox z (n ⟨ k ⟩))) (h' z (n ⟨ k ⟩) eqΩ))

  -- Helper: single top substitution `QSubstRel` for `QOmega` and `Q0`!
  @0 qSubstRel-top-Ω :
      ∀ {E : ErasableSpec} {a : Term mempty} {ea : ETerm mempty}
    → QErases E QEEmpty a ea
    → QSubstRel E (QEExtend {x = y} QOmega QEEmpty) QEEmpty (SNil ▹ y ↦ a) (ESCons {x = y} (ESWk subRefl) ea)
  qSubstRel-top-Ω ea _ (Zero ⟨ IsZero refl ⟩) _ = ea
  qSubstRel-top-Ω _  _ (Suc _ ⟨ IsSuc () ⟩)   _

  @0 qSubstRel-top-0 :
      ∀ {E : ErasableSpec} (a : Term mempty) (ea : ETerm mempty)
    → QSubstRel E (QEExtend {x = y} Q0 QEEmpty) QEEmpty (SNil ▹ y ↦ a) (ESCons {x = y} (ESWk subRefl) ea)
  qSubstRel-top-0 _ _ _ (Zero ⟨ IsZero refl ⟩) ()
  qSubstRel-top-0 _ _ _ (Suc _ ⟨ IsSuc () ⟩)   _

  -- | Theorem 3.1: Core-to-`λ□` Big-Step Erasure Simulation Theorem (`ErasureCorrectness` — MetaRocq Analogue)!
  --   For ANY `ErasableSpec` `E`, ANY certified erased signature (`∀ f → QDefErased E f (esig f)`),
  --   and ANY closed Core term `u` erasing to `e`:
  --   if `u` evaluates in Core (`EvalC u v`), then `e` evaluates in `λ□` (`EvalE esig e e'`)
  --   to an erased counterpart `e'` of `v` (`QErases E QEEmpty v e'`)!
  @0 QErases-sim :
      ∀ {E : ErasableSpec} {esig : ESignature}
    → (∀ f → QDefErased E f (esig f))
    → ∀ {u v e} → EvalC u v → QErases E QEEmpty u e
    → Σ[ e' ∈ ETerm mempty ] (EvalE esig e e' × QErases E QEEmpty v e')

  -- Erasable subterm (`QEBox`): `EBox` evaluates to `EBox` immediately, and `v` remains erasable!
  QErases-sim {E = E} _ d (QEBox isEr) = EBox , (EvBox , QEBox (erasable-eval E isEr d))

  -- Values:
  QErases-sim _ EvCLam     (QELam0 eb)         = _ , (EvLam , QELam0 eb)
  QErases-sim _ EvCLam     (QELamΩ qΩ eb)      = _ , (EvLam , QELamΩ qΩ eb)
  QErases-sim _ EvCDataCon (QEDataCon d c es)  = _ , (EvCon , QEDataCon d c es)
  QErases-sim _ EvCRecCon  (QERecCon rn es)    = _ , (EvRecCon , QERecCon rn es)
  QErases-sim _ EvCLit     (QELit lit)         = _ , (EvLit , QELit lit)

  -- Top-level definitions (`TDef f`):
  QErases-sim hs (EvCDefSome {f = f} jb d) (QEDef _ qΩ) =
    let (eb , ej , er) = QDefErased-just (hs f) qΩ jb
        (e' , ev' , r') = QErases-sim hs d er
    in e' , (EvDefSome ej ev' , r')
  QErases-sim hs (EvCDefNone {f = f} nb) (QEDef _ qΩ) =
    EDef f , (EvDefNone (QDefErased-nothing (hs f) qΩ nb) , QEDef f qΩ)

  -- Local `let` bindings (`TLet` — both relevant `QELet` and `@0` `QELet0`!):
  QErases-sim hs (EvCLet {u = a} d) (QELet eu ev) =
    let (e' , ev' , r') = QErases-sim hs d (QErases-subst (qSubstRel-top-Ω eu) ev)
    in e' , (EvLet ev' , r')
  QErases-sim hs (EvCLet {u = a} d) (QELet0 ev) =
    let (e' , ev' , r') = QErases-sim hs d (QErases-subst (qSubstRel-top-0 a EBox) ev)
    in e' , (EvLet ev' , r')

  -- Type annotations (`TAnn`):
  QErases-sim hs (EvCAnn d) (QEAnn eu) = QErases-sim hs d eu

  -- Function β-reduction (`TApp u a` — both relevant `QEApp` and `@0` `QEApp0`!):
  QErases-sim {E = E} hs (EvCAppBeta {a = a} du db) (QEApp eu ev) with QErases-sim hs du eu
  ... | (EBox , evu , QEBox isEr) =
    EBox , (EvAppBox evu , QEBox (erasable-eval E (erasable-beta E isEr) db))
  ... | (ELam _ eb , evu , QELam0 rb) =
    let (e' , ev' , r') = QErases-sim hs db (QErases-subst (qSubstRel-top-0 a _) rb)
    in e' , (EvAppBeta evu ev' , r')
  ... | (ELam _ eb , evu , QELamΩ _ rb) =
    let (e' , ev' , r') = QErases-sim hs db (QErases-subst (qSubstRel-top-Ω ev) rb)
    in e' , (EvAppBeta evu ev' , r')

  QErases-sim {E = E} hs (EvCAppBeta {a = a} du db) (QEApp0 q0u eu) with QErases-sim hs du eu
  ... | (EBox , evu , QEBox isEr) =
    EBox , (EvAppBox evu , QEBox (erasable-eval E (erasable-beta E isEr) db))
  ... | (ELam _ eb , evu , QELam0 rb) =
    let (e' , ev' , r') = QErases-sim hs db (QErases-subst (qSubstRel-top-0 a EBox) rb)
    in e' , (EvAppBeta evu ev' , r')
  ... | (ELam _ _ , _ , QELamΩ qΩ _) =
    ⊥-elim (q0-qomega-disjoint E (q0fn-eval E q0u du) qΩ)

  -- Record projection (`TProj u f`):
  QErases-sim {E = E} hs (EvCProjRec {f = f} du df) (QEProj _ eqΩ eu) with QErases-sim hs du eu
  ... | (EBox , evu , QEBox isEr) =
    EBox , (EvProjBox evu , QEBox (erasable-eval E (erasable-proj E isEr) df))
  ... | (ERecCon _ es , evu , QERecCon rn res) =
    let (ef , lf , rf) = QErasesTermS-proj (recConArgTel (sigRecs sig rn)) f res eqΩ
        (e' , ev' , r') = QErases-sim hs df rf
    in e' , (EvProjRec evu lf ev' , r')

  -- Pattern matching (`TCase` — relevant `QECase`, empty `QECaseEmpty`, and forced `@0` `QECaseForced`!):
  QErases-sim {E = E} hs (EvCCaseBranch {rF = rF} {body = body} du lb db) (QECase _ eu ebs) with QErases-sim hs du eu
  ... | (EBox , evu , QEBox isEr) =
    EBox , (EvCaseBox evu , QEBox (erasable-eval E (erasable-case E {body = body} isEr) db))
  ... | (ECon _ _ es , evu , QEDataCon _ _ res) =
    let (erhs , elb , erb) = QErasesBrs-lookup ebs lb
        (eσ' , ex , rσ)    = QErasesTermS-extSubst {q₁ = QEEmpty} {rF = rF} {σ = SNil} {eσ = ESNil} (λ where _ (_ ⟨ () ⟩) _) res
        (e' , ev' , r')    = QErases-sim hs db (QErases-subst rσ erb)
    in e' , (EvCaseBranch evu elb ex ev' , r')

  QErases-sim _ (EvCCaseBranch {c = c} _ lb _) (QECaseEmpty _ abs) with trans (sym lb) (allAbsurd-lookupBranch-nothing abs c)
  ... | ()

  QErases-sim {esig = esig} hs (EvCCaseBranch {args = args} {rF = rF} {body = body} _ lb db) (QECaseForced _ fb) =
    let (erhs , eeq , erb) = QForcedBranch-lookup fb lb
        (e' , ev' , r')    = QErases-sim hs db (QErases-subst (QForced-extSubst {q₁ = QEEmpty} rF {σ = SNil} {eσ = ESWk subRefl} args (λ where _ (_ ⟨ () ⟩) _)) erb)
    in e' , (transport (λ t → EvalE esig t e') (sym eeq) ev' , r')

  -- | Corollary 3.2: Exact Observable Preservation for Primitive Literals!
  --   Erasing ANY closed Core program evaluating to `TLit lit` evaluates in `λ□` to the EXACT same `ELit lit`!
  @0 QErases-preserves-lit :
      ∀ {E : ErasableSpec} {esig : ESignature}
    → (∀ f → QDefErased E f (esig f))
    → ∀ {u e lit} → QErases E QEEmpty u e → EvalC u (TLit lit)
    → EvalE esig e (ELit lit)
  QErases-preserves-lit {E = E} hs er d with QErases-sim hs d er
  ... | (EBox   , _  , QEBox isEr) = ⊥-elim (erasable-not-lit E isEr)
  ... | (ELit _ , ev , QELit _)    = ev

  @0 nullary-erases-nil : ∀ {E : ErasableSpec} {qenv : QtyEnv α} {rγ : RScope Name}
                            {qs : List Qty} {args : TermS α rγ} {es : List (ETerm α)}
                        → QErasesTermS E qenv qs args es → rγ ≡ mempty → es ≡ []
  nullary-erases-nil QENil        _  = refl
  nullary-erases-nil (QECons _ _) ()
  nullary-erases-nil (QECons0 _)  ()

  -- | Corollary 3.3: Exact Observable Preservation for Nullary Constructors (e.g. `Bool`, `Nat.zero`, `List.[]`)!
  @0 QErases-preserves-nullary :
      ∀ {E : ErasableSpec} {esig : ESignature}
    → (∀ f → QDefErased E f (esig f))
    → ∀ {d} (c : NameDataCon d) {args : TermS mempty (dataFieldScope c)}
    → dataFieldScope c ≡ mempty
    → ∀ {u e} → QErases E QEEmpty u e → EvalC u (TDataCon {d = d} c args)
    → EvalE esig e (ECon d c [])
  QErases-preserves-nullary {E = E} {esig = esig} hs {d = d} c nullary er d' with QErases-sim hs d' er
  ... | (EBox , _ , QEBox isEr) = ⊥-elim (erasable-not-nullary E isEr nullary)
  ... | (ECon _ _ es , ev , QEDataCon _ _ res) =
    transport (EvalE esig _) (cong (ECon d c) (nullary-erases-nil res nullary)) ev

  -- | Corollary 3.4: Unconditional ZERO-AXIOM Pure QTT `@0` Erasure Simulation!
  @0 pureQtt-sim :
      ∀ {esig : ESignature}
    → (∀ f → QDefErased pureQttSpec f (esig f))
    → ∀ {u v e} → EvalC u v → QErases pureQttSpec QEEmpty u e
    → Σ[ e' ∈ ETerm mempty ] (EvalE esig e e' × QErases pureQttSpec QEEmpty v e')
  pureQtt-sim = QErases-sim

  @0 pureQtt-preserves-lit :
      ∀ {esig : ESignature}
    → (∀ f → QDefErased pureQttSpec f (esig f))
    → ∀ {u e lit} → QErases pureQttSpec QEEmpty u e → EvalC u (TLit lit)
    → EvalE esig e (ELit lit)
  pureQtt-preserves-lit = QErases-preserves-lit

  @0 pureQtt-preserves-nullary :
      ∀ {esig : ESignature}
    → (∀ f → QDefErased pureQttSpec f (esig f))
    → ∀ {d} (c : NameDataCon d) {args : TermS mempty (dataFieldScope c)}
    → dataFieldScope c ≡ mempty
    → ∀ {u e} → QErases pureQttSpec QEEmpty u e → EvalC u (TDataCon {d = d} c args)
    → EvalE esig e (ECon d c [])
  pureQtt-preserves-nullary = QErases-preserves-nullary
