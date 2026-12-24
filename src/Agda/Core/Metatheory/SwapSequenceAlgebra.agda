{-# OPTIONS --erasure #-}

-- | Part III of C06: Swap Sequence Algebra & Substitution Factorization.
--
-- Develops reusable algebraic lemmas for applying `RSwapSeq` sequences to
-- terms, types, term spines, telescopic equations, and `UnificationSteps`,
-- avoiding repeated full normalization of `applyRSwapSeq` and generated
-- substitutions at every use site.
--
-- Key results:
--   1. `rSwapSeqSubst`: induced substitution of an `RSwapSeq`.
--   2. Monoid & reindexing laws: `composeSubst-idL`, `composeSubst-assoc`,
--      `rSwapSeqSubst-append`, `rSwapSeqSubst-reindex` (exact bridge to
--      `IndexSolution.reindex`).
--   3. Variable action: `rSwapSeqSubst-ren-agree`, `substTerm-rSwapSeq-var`,
--      `swapThenCut-var` (after swap sequence `ss` followed by cut `θ`, the
--      image of any variable `zp` is `lookupSubst θ z (rSwapSeqRen ss zp)`).
--   4. Homomorphism laws: `substTerm-rSwapSeq-append`, `substType-rSwapSeq-append`,
--      `substTermS-rSwapSeq-append`, `substTelescopicEq-comp`,
--      `substTelescopicEq-id`, `substTelescopicEq-rSwapSeq-append`.
--   5. Production `applyRSwapSeq` factorization:
--      - `applyRSwapSeq-eqs`: `appliedEqs (applyRSwapSeq Γ eqs ss) ≡ substTelescopicEq (rSwapSeqSubst Γ ss) eqs`
--      - `unifStepsSubst-applyRSwapSeq`: `unifStepsSubst (singScope Γ) (appliedSteps (applyRSwapSeq Γ eqs ss)) ≡ rSwapSeqSubst Γ ss`
--   6. `swapThenCut-factor` & `swapThenCut-type-factor` for factoring
--      reordering-then-elimination substitutions.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
import Agda.Core.Metatheory.IndexSolution as V
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using
  ( _≈S_
  ; lookup-composeSubst
  ; lookupSubst-cons-there-c; lookupSubst-weaken-c
  ; substTerm-id; substType-id
  ; substTerm-comp; substTermS-comp; substType-comp; substTelescope-comp
  ; substTerm-ext; substTermS-ext; substType-ext; substTelescope-ext
  )
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl)
open import Agda.Core.Metatheory.ContextReorderingCompleteness

module Agda.Core.Metatheory.SwapSequenceAlgebra
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private variable
  @0 x y z : Name
  @0 α α' α'' β γ δ : Scope Name
  @0 rβ : RScope Name

private
  @0 cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a₁ a₂ b₁ b₂ c₁ c₂} →
             a₁ ≡ a₂ → b₁ ≡ b₂ → c₁ ≡ c₂ → f a₁ b₁ c₁ ≡ f a₂ b₂ c₂
  cong₃ _ refl refl refl = refl

------------------------------------------------------------------------
-- 1. Substitution Composition Helpers (No Function Extensionality)

@0 composeSubst-assoc :
  (σ₁ : α ⇒ β) (σ₂ : β ⇒ γ) (σ₃ : γ ⇒ δ) →
  composeSubst (composeSubst σ₁ σ₂) σ₃ ≡ composeSubst σ₁ (composeSubst σ₂ σ₃)
composeSubst-assoc SNil _ _ = refl
composeSubst-assoc (SCons σ₁ u) σ₂ σ₃ =
  cong₂ SCons (composeSubst-assoc σ₁ σ₂ σ₃) (substTerm-comp σ₂ σ₃ u)

opaque
  unfolding _≈S_ ScopeThings

  @0 composeSubst-idL-ext :
    (r : Singleton α) (σ : α ⇒ β) →
    composeSubst (idSubst r) σ ≈S σ
  composeSubst-idL-ext r σ w k =
    trans (lookup-composeSubst (idSubst r) σ w k)
          (cong (substTerm σ) (lookupSubst-idSubst r w k))

  @0 composeSubst-extL :
    {σ₁ σ₂ : α ⇒ β} → σ₁ ≈S σ₂ → (τ : β ⇒ γ) →
    composeSubst σ₁ τ ≈S composeSubst σ₂ τ
  composeSubst-extL {σ₁ = σ₁} {σ₂ = σ₂} h τ w k =
    trans (lookup-composeSubst σ₁ τ w k)
          (trans (cong (substTerm τ) (h w k))
                 (sym (lookup-composeSubst σ₂ τ w k)))

  @0 liftBindSubst-id-ext :
    (r : Singleton α) →
    liftBindSubst {x = x} {y = x} (idSubst r) ≈S idSubst (singBind {x = x} r)
  liftBindSubst-id-ext r w (Zero ⟨ IsZero refl ⟩) = sym (lookupSubst-idSubst (singBind r) w inHere)
  liftBindSubst-id-ext {x = x} r w (Suc n ⟨ IsSuc k ⟩) =
    trans (lookupSubst-cons-there-c {y = x} (weakenSubst (subBindDrop subRefl) (idSubst r)) (TVar (⟨ x ⟩ inHere)) w (n ⟨ k ⟩))
      (trans (lookupSubst-weaken-c (subBindDrop subRefl) (idSubst r) w (n ⟨ k ⟩))
        (trans (cong (weakenTerm (subBindDrop subRefl)) (lookupSubst-idSubst r w (n ⟨ k ⟩)))
          (trans (cong (λ j → TVar (⟨ w ⟩ inThere j)) (coerce-subRefl (n ⟨ k ⟩)))
                 (sym (lookupSubst-idSubst (singBind r) w (inThere (n ⟨ k ⟩)))))))

@0 composeSubst-idR :
  (σ : α ⇒ β) (r : Singleton β) →
  composeSubst σ (idSubst r) ≡ σ
composeSubst-idR SNil _ = refl
composeSubst-idR (SCons σ u) r =
  cong₂ SCons (composeSubst-idR σ r) (substTerm-id r u)

@0 substTermS-id :
  (r : Singleton α) (ts : TermS α rβ) →
  substTermS (idSubst r) ts ≡ ts
substTermS-id _ TSNil = refl
substTermS-id r (TSCons u ts) = cong₂ TSCons (substTerm-id r u) (substTermS-id r ts)

@0 substTelescope-id :
  (r : Singleton α) (tel : Telescope α rβ) →
  substTelescope (idSubst r) tel ≡ tel
substTelescope-id _ EmptyTel = refl
substTelescope-id r (ExtendTel q w a tel) =
  cong₂ (ExtendTel q w) (substType-id r a)
    (trans (substTelescope-ext (liftBindSubst-id-ext r) tel)
           (substTelescope-id (singBind r) tel))

@0 substTelescopicEq-id :
  (r : Singleton α) (eqs : TelescopicEq α rβ) →
  substTelescopicEq (idSubst r) eqs ≡ eqs
substTelescopicEq-id r (TelEq d1 d2 tel) =
  cong₃ TelEq (substTermS-id r d1) (substTermS-id r d2) (substTelescope-id r tel)

------------------------------------------------------------------------
-- 2. Telescopic Equation Substitution Laws

@0 substTelescopicEq-comp :
  (σ : α ⇒ β) (τ : β ⇒ γ) (eqs : TelescopicEq α rβ) →
  substTelescopicEq τ (substTelescopicEq σ eqs) ≡ substTelescopicEq (composeSubst σ τ) eqs
substTelescopicEq-comp σ τ (TelEq d1 d2 tel) =
  cong₃ TelEq (substTermS-comp σ τ d1) (substTermS-comp σ τ d2) (substTelescope-comp σ τ tel)

@0 substTelescopicEq-ext :
  {σ₁ σ₂ : α ⇒ β} → σ₁ ≈S σ₂ → (eqs : TelescopicEq α rβ) →
  substTelescopicEq σ₁ eqs ≡ substTelescopicEq σ₂ eqs
substTelescopicEq-ext h (TelEq d1 d2 tel) =
  cong₃ TelEq (substTermS-ext h d1) (substTermS-ext h d2) (substTelescope-ext h tel)

------------------------------------------------------------------------
-- 3. Induced Substitution of an `RSwapSeq` (`rSwapSeqSubst`)

@0 rSwapSeqSubst : (Γ : Context α) {@0 Δ : Context β} → RSwapSeq Γ Δ → (α ⇒ β)
rSwapSeqSubst Γ RSNil = idSubst (singScope Γ)
rSwapSeqSubst Γ (RSCons pos Γ₁ _ rest) =
  composeSubst (swapPosSubst (singScope Γ) pos) (rSwapSeqSubst Γ₁ rest)

@0 rSwapSeqSubst-nil :
  (Γ : Context α) →
  rSwapSeqSubst Γ RSNil ≡ idSubst (singScope Γ)
rSwapSeqSubst-nil _ = refl

opaque
  unfolding _≈S_

  @0 rSwapSeqSubst-reindex :
    (Γ : Context α) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ) (τ : β ⇒ γ) →
    V.reindex ss τ ≈S composeSubst (rSwapSeqSubst Γ ss) τ
  rSwapSeqSubst-reindex Γ RSNil τ w k =
    sym (composeSubst-idL-ext (singScope Γ) τ w k)
  rSwapSeqSubst-reindex Γ (RSCons pos Γ₁ _ rest) τ w k =
    trans (lookup-composeSubst (swapPosSubst (singScope Γ) pos) (V.reindex rest τ) w k)
      (trans (cong (substTerm (V.reindex rest τ)) (swapPosSubst-ren-agree (singScope Γ) pos k))
        (trans (rSwapSeqSubst-reindex Γ₁ rest τ w (swapPosRen pos k))
          (trans (sym (cong (substTerm (composeSubst (rSwapSeqSubst Γ₁ rest) τ)) (swapPosSubst-ren-agree (singScope Γ) pos k)))
            (trans (sym (lookup-composeSubst (swapPosSubst (singScope Γ) pos) (composeSubst (rSwapSeqSubst Γ₁ rest) τ) w k))
                   (cong (λ σ → lookupSubst σ w k) (sym (composeSubst-assoc (swapPosSubst (singScope Γ) pos) (rSwapSeqSubst Γ₁ rest) τ)))))))

  @0 rSwapSeqSubst-append :
    (Γ : Context α) {Γ₁ : Context α'} {@0 Γ₂ : Context α''}
    (s1 : RSwapSeq Γ Γ₁) (s2 : RSwapSeq Γ₁ Γ₂) →
    rSwapSeqSubst Γ (rSwapSeqAppend s1 s2) ≈S composeSubst (rSwapSeqSubst Γ s1) (rSwapSeqSubst Γ₁ s2)
  rSwapSeqSubst-append Γ RSNil s2 w k =
    sym (composeSubst-idL-ext (singScope Γ) (rSwapSeqSubst Γ s2) w k)
  rSwapSeqSubst-append Γ (RSCons pos c1 _ rest) s2 w k =
    trans (lookup-composeSubst (swapPosSubst (singScope Γ) pos) (rSwapSeqSubst c1 (rSwapSeqAppend rest s2)) w k)
      (trans (cong (substTerm (rSwapSeqSubst c1 (rSwapSeqAppend rest s2))) (swapPosSubst-ren-agree (singScope Γ) pos k))
        (trans (rSwapSeqSubst-append c1 rest s2 w (swapPosRen pos k))
          (trans (sym (cong (substTerm (composeSubst (rSwapSeqSubst c1 rest) (rSwapSeqSubst _ s2))) (swapPosSubst-ren-agree (singScope Γ) pos k)))
            (trans (sym (lookup-composeSubst (swapPosSubst (singScope Γ) pos) (composeSubst (rSwapSeqSubst c1 rest) (rSwapSeqSubst _ s2)) w k))
                   (cong (λ σ → lookupSubst σ w k) (sym (composeSubst-assoc (swapPosSubst (singScope Γ) pos) (rSwapSeqSubst c1 rest) (rSwapSeqSubst _ s2))))))))

------------------------------------------------------------------------
-- 4. Variable Action of `rSwapSeqSubst` and `swapThenCut`

@0 rSwapSeqSubst-ren-agree :
  (Γ : Context α) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ) (@0 w : Name) (k : w ∈ α) →
  lookupSubst (rSwapSeqSubst Γ ss) w k ≡ TVar (⟨ w ⟩ rSwapSeqRen ss k)
rSwapSeqSubst-ren-agree Γ RSNil w k =
  lookupSubst-idSubst (singScope Γ) w k
rSwapSeqSubst-ren-agree Γ (RSCons pos Γ₁ _ rest) w k =
  trans (lookup-composeSubst (swapPosSubst (singScope Γ) pos) (rSwapSeqSubst Γ₁ rest) w k)
        (trans (cong (substTerm (rSwapSeqSubst Γ₁ rest)) (swapPosSubst-ren-agree (singScope Γ) pos k))
               (rSwapSeqSubst-ren-agree Γ₁ rest w (swapPosRen pos k)))

@0 substTerm-rSwapSeq-var :
  (Γ : Context α) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ) (@0 w : Name) (k : w ∈ α) →
  substTerm (rSwapSeqSubst Γ ss) (TVar (⟨ w ⟩ k)) ≡ TVar (⟨ w ⟩ rSwapSeqRen ss k)
substTerm-rSwapSeq-var = rSwapSeqSubst-ren-agree

@0 substTerm-rSwapSeq-append :
  (Γ : Context α) {Γ₁ : Context α'} {@0 Γ₂ : Context α''}
  (s1 : RSwapSeq Γ Γ₁) (s2 : RSwapSeq Γ₁ Γ₂) (t : Term α) →
  substTerm (rSwapSeqSubst Γ (rSwapSeqAppend s1 s2)) t
    ≡ substTerm (rSwapSeqSubst Γ₁ s2) (substTerm (rSwapSeqSubst Γ s1) t)
substTerm-rSwapSeq-append Γ s1 s2 t =
  trans (substTerm-ext (rSwapSeqSubst-append Γ s1 s2) t)
        (sym (substTerm-comp (rSwapSeqSubst Γ s1) (rSwapSeqSubst _ s2) t))

@0 substType-rSwapSeq-append :
  (Γ : Context α) {Γ₁ : Context α'} {@0 Γ₂ : Context α''}
  (s1 : RSwapSeq Γ Γ₁) (s2 : RSwapSeq Γ₁ Γ₂) (a : Type α) →
  substType (rSwapSeqSubst Γ (rSwapSeqAppend s1 s2)) a
    ≡ substType (rSwapSeqSubst Γ₁ s2) (substType (rSwapSeqSubst Γ s1) a)
substType-rSwapSeq-append Γ s1 s2 a =
  trans (substType-ext (rSwapSeqSubst-append Γ s1 s2) a)
        (sym (substType-comp (rSwapSeqSubst Γ s1) (rSwapSeqSubst _ s2) a))

@0 substTermS-rSwapSeq-append :
  (Γ : Context α) {Γ₁ : Context α'} {@0 Γ₂ : Context α''}
  (s1 : RSwapSeq Γ Γ₁) (s2 : RSwapSeq Γ₁ Γ₂) (ts : TermS α rβ) →
  substTermS (rSwapSeqSubst Γ (rSwapSeqAppend s1 s2)) ts
    ≡ substTermS (rSwapSeqSubst Γ₁ s2) (substTermS (rSwapSeqSubst Γ s1) ts)
substTermS-rSwapSeq-append Γ s1 s2 ts =
  trans (substTermS-ext (rSwapSeqSubst-append Γ s1 s2) ts)
        (sym (substTermS-comp (rSwapSeqSubst Γ s1) (rSwapSeqSubst _ s2) ts))

@0 substTelescopicEq-rSwapSeq-append :
  (Γ : Context α) {Γ₁ : Context α'} {@0 Γ₂ : Context α''}
  (s1 : RSwapSeq Γ Γ₁) (s2 : RSwapSeq Γ₁ Γ₂) (eqs : TelescopicEq α rβ) →
  substTelescopicEq (rSwapSeqSubst Γ (rSwapSeqAppend s1 s2)) eqs
    ≡ substTelescopicEq (rSwapSeqSubst Γ₁ s2) (substTelescopicEq (rSwapSeqSubst Γ s1) eqs)
substTelescopicEq-rSwapSeq-append Γ s1 s2 eqs =
  trans (substTelescopicEq-ext (rSwapSeqSubst-append Γ s1 s2) eqs)
        (sym (substTelescopicEq-comp (rSwapSeqSubst Γ s1) (rSwapSeqSubst _ s2) eqs))

-- | Reordering followed by a cut/residual substitution factors cleanly on terms,
--   types, and variables!
@0 swapThenCut-factor :
  (Γ : Context α) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ)
  (θ : β ⇒ γ) (τ : γ ⇒ δ) (t : Term α) →
  substTerm (V.reindex ss (composeSubst θ τ)) t
    ≡ substTerm τ (substTerm θ (substTerm (rSwapSeqSubst Γ ss) t))
swapThenCut-factor Γ ss θ τ t =
  trans (substTerm-ext (rSwapSeqSubst-reindex Γ ss (composeSubst θ τ)) t)
    (trans (sym (substTerm-comp (rSwapSeqSubst Γ ss) (composeSubst θ τ) t))
           (sym (substTerm-comp θ τ (substTerm (rSwapSeqSubst Γ ss) t))))

@0 swapThenCut-type-factor :
  (Γ : Context α) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ)
  (θ : β ⇒ γ) (τ : γ ⇒ δ) (a : Type α) →
  substType (V.reindex ss (composeSubst θ τ)) a
    ≡ substType τ (substType θ (substType (rSwapSeqSubst Γ ss) a))
swapThenCut-type-factor Γ ss θ τ a =
  trans (substType-ext (rSwapSeqSubst-reindex Γ ss (composeSubst θ τ)) a)
    (trans (sym (substType-comp (rSwapSeqSubst Γ ss) (composeSubst θ τ) a))
           (sym (substType-comp θ τ (substType (rSwapSeqSubst Γ ss) a))))

@0 swapThenCut-var :
  (Γ : Context α) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ)
  (θ : β ⇒ γ) (τ : γ ⇒ δ) (@0 w : Name) (k : w ∈ α) →
  substTerm (V.reindex ss (composeSubst θ τ)) (TVar (⟨ w ⟩ k))
    ≡ substTerm τ (lookupSubst θ w (rSwapSeqRen ss k))
swapThenCut-var Γ ss θ τ w k =
  trans (swapThenCut-factor Γ ss θ τ (TVar (⟨ w ⟩ k)))
        (cong (λ u → substTerm τ (substTerm θ u)) (rSwapSeqSubst-ren-agree Γ ss w k))

------------------------------------------------------------------------
-- 5. Production `applyRSwapSeq` and `unifStepsSubst` Factorization

@0 appliedEqs :
  {@0 Γ : Context α} {@0 eqs : TelescopicEq α rβ} {@0 Δ : Context β} →
  AppliedSwaps α rβ Γ eqs β Δ → TelescopicEq β rβ
appliedEqs (MkAppliedSwaps eqs' _) = eqs'

@0 appliedSteps :
  {@0 Γ : Context α} {@0 eqs : TelescopicEq α rβ} {@0 Δ : Context β} →
  (a : AppliedSwaps α rβ Γ eqs β Δ) → UnificationSteps Γ eqs Δ (appliedEqs a)
appliedSteps (MkAppliedSwaps _ steps) = steps

@0 applyRSwapSeq-eqs :
  (Γ : Context α) (eqs : TelescopicEq α rβ) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ) →
  appliedEqs (applyRSwapSeq Γ eqs ss) ≡ substTelescopicEq (rSwapSeqSubst Γ ss) eqs
applyRSwapSeq-eqs Γ eqs RSNil = sym (substTelescopicEq-id (singScope Γ) eqs)
applyRSwapSeq-eqs Γ eqs (RSCons pos Γ₁ sw rest) =
  let eqs₁ = substTelescopicEq (swapPosSubst (singScope Γ) pos) eqs
  in trans (go (applyRSwapSeq Γ₁ eqs₁ rest) (applyRSwapSeq-eqs Γ₁ eqs₁ rest))
           (substTelescopicEq-comp (swapPosSubst (singScope Γ) pos) (rSwapSeqSubst Γ₁ rest) eqs)
  where
    @0 go : (a : AppliedSwaps _ _ Γ₁ (substTelescopicEq (swapPosSubst (singScope Γ) pos) eqs) _ _) →
            appliedEqs a ≡ substTelescopicEq (rSwapSeqSubst Γ₁ rest) (substTelescopicEq (swapPosSubst (singScope Γ) pos) eqs) →
            appliedEqs (prefixSwap (USwap pos sw) a) ≡ substTelescopicEq (rSwapSeqSubst Γ₁ rest) (substTelescopicEq (swapPosSubst (singScope Γ) pos) eqs)
    go (MkAppliedSwaps _ _) ih = ih

private
  @0 sing-unique : ∀ {A : Set} {@0 a : A} (r₁ r₂ : Singleton a) → r₁ ≡ r₂
  sing-unique (v ⟨ refl ⟩) (.v ⟨ refl ⟩) = refl

@0 unifStepsSubst-applyRSwapSeq :
  (Γ : Context α) (eqs : TelescopicEq α rβ) {@0 Δ : Context β} (ss : RSwapSeq Γ Δ) →
  unifStepsSubst (singScope Γ) (appliedSteps (applyRSwapSeq Γ eqs ss)) ≡ rSwapSeqSubst Γ ss
unifStepsSubst-applyRSwapSeq _ _ RSNil = refl
unifStepsSubst-applyRSwapSeq Γ eqs (RSCons pos Γ₁ sw rest) =
  let eqs₁ = substTelescopicEq (swapPosSubst (singScope Γ) pos) eqs
  in go (applyRSwapSeq Γ₁ eqs₁ rest) (unifStepsSubst-applyRSwapSeq Γ₁ eqs₁ rest)
  where
    @0 go : (a : AppliedSwaps _ _ Γ₁ (substTelescopicEq (swapPosSubst (singScope Γ) pos) eqs) _ _) →
            unifStepsSubst (singScope Γ₁) (appliedSteps a) ≡ rSwapSeqSubst Γ₁ rest →
            unifStepsSubst (singScope Γ) (appliedSteps (prefixSwap (USwap pos sw) a))
              ≡ composeSubst (swapPosSubst (singScope Γ) pos) (rSwapSeqSubst Γ₁ rest)
    go (MkAppliedSwaps _ UStepsNil) ih =
      trans (sym (composeSubst-idR (swapPosSubst (singScope Γ) pos) (singScope Γ₁)))
            (cong (composeSubst (swapPosSubst (singScope Γ) pos)) ih)
    go (MkAppliedSwaps _ steps@(UStepsCons _ _)) ih =
      cong (composeSubst (swapPosSubst (singScope Γ) pos))
        (trans (cong (λ r → unifStepsSubst r steps) (sing-unique (swapPosSing (singScope Γ) pos) (singScope Γ₁))) ih)
