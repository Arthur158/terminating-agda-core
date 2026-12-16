{-# OPTIONS --erasure #-}

-- | Mechanized Metatheory Stage 2 (Companion): Full Big-Step Simulation Theorems for
--   Pass 2 (`applyMasksE` + `stripLamMask` — MetaRocq `EArity` analogue) and
--   Pass 3 (`stripFieldsE` — MetaRocq `ERemoveParams` analogue) of `OptimizeErased.agda`!
--   ZERO postulates, ZERO `trustMe`, ZERO `{-# TERMINATING #-}` — every theorem is proved
--   constructively and verified natively by Agda!
--
--   Together with Stage 1 (`ErasedCorrectness.agda`: Pass 1 `OptRel-sim`) and
--   `ErasureCorrectness.agda` (`Erases-Q0-unused` + `QErases-sim`), EVERY stage of the
--   `Core → λ□ → Pass 1 → Pass 2 → Pass 3` pipeline now has a machine-checked big-step
--   simulation theorem inside Agda!
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Erased
open import Agda.Core.Checkers.OptimizeErased
open import Agda.Core.Metatheory.ErasedCorrectness

module Agda.Core.Metatheory.OptimizePassesCorrectness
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

---------------------------------------------------------------------------------------------------
                 {- Shared Helper: `Nat` Ordering for Well-Founded `EvalE` Size -}
---------------------------------------------------------------------------------------------------

data _≤ℕ_ : Nat → Nat → Set where
  z≤n : ∀ {n} → 0 ≤ℕ n
  s≤s : ∀ {m n} → m ≤ℕ n → suc m ≤ℕ suc n

@0 ≤ℕ-refl : ∀ {n} → n ≤ℕ n
≤ℕ-refl {0}     = z≤n
≤ℕ-refl {suc _} = s≤s ≤ℕ-refl

@0 ≤ℕ-trans : ∀ {a b c} → a ≤ℕ b → b ≤ℕ c → a ≤ℕ c
≤ℕ-trans z≤n     _       = z≤n
≤ℕ-trans (s≤s p) (s≤s q) = s≤s (≤ℕ-trans p q)

@0 ≤ℕ-step : ∀ {a b} → a ≤ℕ b → a ≤ℕ suc b
≤ℕ-step z≤n     = z≤n
≤ℕ-step (s≤s p) = s≤s (≤ℕ-step p)

@0 ≤ℕ-add-l : ∀ (a b : Nat) → a ≤ℕ (a + b)
≤ℕ-add-l 0       _ = z≤n
≤ℕ-add-l (suc a) b = s≤s (≤ℕ-add-l a b)

@0 ≤ℕ-add-r : ∀ (a b : Nat) → b ≤ℕ (a + b)
≤ℕ-add-r 0       _ = ≤ℕ-refl
≤ℕ-add-r (suc a) b = ≤ℕ-step (≤ℕ-add-r a b)

@0 ≤ℕ-mono-+ : ∀ {a₁ a₂ b₁ b₂} → a₁ ≤ℕ a₂ → b₁ ≤ℕ b₂ → (a₁ + b₁) ≤ℕ (a₂ + b₂)
≤ℕ-mono-+ z≤n     q = ≤ℕ-trans q (≤ℕ-add-r _ _)
≤ℕ-mono-+ (s≤s p) q = s≤s (≤ℕ-mono-+ p q)

@0 ≤ℕ-step-inv : ∀ {a b} → suc a ≤ℕ b → a ≤ℕ b
≤ℕ-step-inv p = ≤ℕ-trans (≤ℕ-step ≤ℕ-refl) p

@0 s≤s-inv : ∀ {a b} → suc a ≤ℕ suc b → a ≤ℕ b
s≤s-inv (s≤s p) = p

-- Structural derivation size of `EvalE` (strictly decreases on every unfolding / β-step!).
@0 evalESize : ∀ {esig : ESignature} {t v : ETerm mempty} → EvalE esig t v → Nat
evalESize EvBox                    = 1
evalESize EvCon                    = 1
evalESize EvRecCon                 = 1
evalESize EvLam                    = 1
evalESize EvLit                    = 1
evalESize (EvDefSome _ d)          = suc (evalESize d)
evalESize (EvDefNone _)            = 1
evalESize (EvLet d)                = suc (evalESize d)
evalESize (EvAppBox d)             = suc (evalESize d)
evalESize (EvAppBeta d1 d2)        = suc (evalESize d1 + evalESize d2)
evalESize (EvAppNeut d _ _)        = suc (evalESize d)
evalESize (EvProjBox d)            = suc (evalESize d)
evalESize (EvProjRec d1 _ d2)      = suc (evalESize d1 + evalESize d2)
evalESize (EvProjNeut d _ _)       = suc (evalESize d)
evalESize (EvCaseBox d)            = suc (evalESize d)
evalESize (EvCaseBranch d1 _ _ d2) = suc (evalESize d1 + evalESize d2)
evalESize (EvCaseAbsurd d _)       = suc (evalESize d)
evalESize (EvCaseNeut d _ _)       = suc (evalESize d)

@0 evalESize-transport : ∀ {esig : ESignature} {t₁ t₂ v : ETerm mempty} (eq : t₁ ≡ t₂) (d : EvalE esig t₁ v)
                       → evalESize (transport (λ t → EvalE esig t v) eq d) ≡ evalESize d
evalESize-transport refl _ = refl

@0 evalESize-nonzero : ∀ {esig : ESignature} {t v : ETerm mempty} (d : EvalE esig t v) → evalESize d ≤ℕ 0 → ⊥
evalESize-nonzero EvBox ()
evalESize-nonzero EvCon ()
evalESize-nonzero EvRecCon ()
evalESize-nonzero EvLam ()
evalESize-nonzero EvLit ()
evalESize-nonzero (EvDefSome _ _) ()
evalESize-nonzero (EvDefNone _) ()
evalESize-nonzero (EvLet _) ()
evalESize-nonzero (EvAppBox _) ()
evalESize-nonzero (EvAppBeta _ _) ()
evalESize-nonzero (EvAppNeut _ _ _) ()
evalESize-nonzero (EvProjBox _) ()
evalESize-nonzero (EvProjRec _ _ _) ()
evalESize-nonzero (EvProjNeut _ _ _) ()
evalESize-nonzero (EvCaseBox _) ()
evalESize-nonzero (EvCaseBranch _ _ _ _) ()
evalESize-nonzero (EvCaseAbsurd _ _) ()
evalESize-nonzero (EvCaseNeut _ _ _) ()

---------------------------------------------------------------------------------------------------
        {- Part 1: Pass 3 Full Big-Step Simulation (`stripFieldsE` — MetaRocq `ERemoveParams`) -}
---------------------------------------------------------------------------------------------------

conMaskOf : List (List (List Bool)) → (d : NameData) → NameDataCon d → List Bool
conMaskOf cm d c = lookupConMask (value (proj₂ d)) (value (proj₂ c)) cm

recMaskOf : List (List Bool) → NameRec → List Bool
recMaskOf rm rn = lookupMask (value (proj₂ rn)) rm

-- | Every `False` position in constructor field mask `m` is unused in branch body `b`
--   (exact invariant guaranteed by `OptimizeErased.markBranchMask` / `collectUsedFieldsAll`!).
opaque
  unfolding ScopeThings RScope rScopeLenIdx
  @0 UnusedConMask : (r : Singleton rβ) → List Bool → ETerm (α ◂▸ rβ) → Set
  UnusedConMask _                         []           _ = ⊤
  UnusedConMask ([] ⟨ refl ⟩)             (_ ∷ _)      _ = ⊤
  UnusedConMask ((Erased _ ∷ s) ⟨ refl ⟩) (True  ∷ ms) b = UnusedConMask (s ⟨ refl ⟩) ms b
  UnusedConMask ((Erased _ ∷ s) ⟨ refl ⟩) (False ∷ ms) b =
    isVarUsedE (rScopeLenIdx (s ⟨ refl ⟩)) b ≡ False × UnusedConMask (s ⟨ refl ⟩) ms b

-- | Whole-term Pass 3 safety precondition (established by `collectUsedFieldsAll`):
--   every projected record field is kept (`True`) and every stripped branch field is unused.
data FieldsSafe     (cm : List (List (List Bool))) (rm : List (List Bool)) : ETerm α → Set
data FieldsSafeList (cm : List (List (List Bool))) (rm : List (List Bool)) : List (ETerm α) → Set
data FieldsSafeBr   (cm : List (List (List Bool))) (rm : List (List Bool)) : EBranch α {d = d} c → Set
data FieldsSafeBrs  (cm : List (List (List Bool))) (rm : List (List Bool)) : EBranches α d cs → Set

data FieldsSafe cm rm where
  FSBox    : FieldsSafe cm rm {α = α} EBox
  FSVar    : ∀ {y} → FieldsSafe cm rm {α = α} (EVar y)
  FSDef    : ∀ {f} → FieldsSafe cm rm {α = α} (EDef f)
  FSCon    : ∀ {d c us} → FieldsSafeList cm rm {α = α} us → FieldsSafe cm rm (ECon d c us)
  FSRecCon : ∀ {rn us} → FieldsSafeList cm rm {α = α} us → FieldsSafe cm rm (ERecCon rn us)
  FSLam    : ∀ {@0 y} {b : ETerm (α ▸ y)} → FieldsSafe cm rm b → FieldsSafe cm rm (ELam y b)
  FSApp    : ∀ {u v} → FieldsSafe cm rm {α = α} u → FieldsSafe cm rm v → FieldsSafe cm rm (EApp u v)
  FSProj   : ∀ {rn u f} → lookupBoolAt (recMaskOf rm rn) f ≡ True → FieldsSafe cm rm {α = α} u → FieldsSafe cm rm (EProj rn u f)
  FSCase   : ∀ {d u bs} → FieldsSafe cm rm {α = α} u → FieldsSafeBrs cm rm bs → FieldsSafe cm rm (ECase d u bs)
  FSLit    : ∀ {lit} → FieldsSafe cm rm {α = α} (ELit lit)
  FSLet    : ∀ {@0 y} {u : ETerm α} {v : ETerm (α ▸ y)} → FieldsSafe cm rm u → FieldsSafe cm rm v → FieldsSafe cm rm (ELet y u v)

data FieldsSafeList cm rm where
  FSNil  : FieldsSafeList cm rm {α = α} []
  FSCons : ∀ {u us} → FieldsSafe cm rm {α = α} u → FieldsSafeList cm rm us → FieldsSafeList cm rm (u ∷ us)

data FieldsSafeBr cm rm where
  FSBranch : ∀ {@0 d c rF} {rc : Singleton c} {r : Singleton rF} {b : ETerm (α ◂▸ rF)}
           → UnusedConMask r (conMaskOf cm d c) (stripFieldsE cm rm b)
           → FieldsSafe cm rm b
           → FieldsSafeBr cm rm {d = d} (EBBranch rc r b)
  FSAbsurd : ∀ {@0 d c} {rc : Singleton c} {r : Singleton (dataFieldScope c)}
           → FieldsSafeBr cm rm {α = α} {d = d} (EBAbsurd rc r)

data FieldsSafeBrs cm rm where
  FSBsNil  : FieldsSafeBrs cm rm {α = α} {d = d} EBsNil
  FSBsCons : ∀ {@0 d c cs} {b : EBranch α c} {bs : EBranches α d cs}
           → FieldsSafeBr cm rm b → FieldsSafeBrs cm rm bs → FieldsSafeBrs cm rm (EBsCons b bs)

-- | Pass 3 Simulation Relation (`StripRel cm rm`):
--   Relates unstripped `λ□` terms to Pass-3 field-stripped `λ□` terms!
data StripRel     (cm : List (List (List Bool))) (rm : List (List Bool)) : ETerm α → ETerm α → Set
data StripRelList (cm : List (List (List Bool))) (rm : List (List Bool)) : List (ETerm α) → List (ETerm α) → Set
data StripRelBr   (cm : List (List (List Bool))) (rm : List (List Bool)) : EBranch α {d = d} c → EBranch α {d = d} c → Set
data StripRelBrs  (cm : List (List (List Bool))) (rm : List (List Bool)) : EBranches α d cs → EBranches α d cs → Set

data StripRel cm rm where
  SRBox    : StripRel cm rm {α = α} EBox EBox
  SRVar    : ∀ {y} → StripRel cm rm {α = α} (EVar y) (EVar y)
  SRDef    : ∀ {f} → StripRel cm rm {α = α} (EDef f) (EDef f)
  SRCon    : ∀ {d c us us'} → StripRelList cm rm {α = α} us us'
           → StripRel cm rm (ECon d c us) (ECon d c (filterByMask (conMaskOf cm d c) us'))
  SRRecCon : ∀ {rn us us'} → StripRelList cm rm {α = α} us us'
           → StripRel cm rm (ERecCon rn us) (ERecCon rn (filterByMask (recMaskOf rm rn) us'))
  SRLam    : ∀ {@0 y} {b b' : ETerm (α ▸ y)} → StripRel cm rm b b' → StripRel cm rm (ELam y b) (ELam y b')
  SRApp    : ∀ {u u' v v'} → StripRel cm rm {α = α} u u' → StripRel cm rm v v' → StripRel cm rm (EApp u v) (EApp u' v')
  SRProj   : ∀ {rn u u' f} → lookupBoolAt (recMaskOf rm rn) f ≡ True → StripRel cm rm {α = α} u u'
           → StripRel cm rm (EProj rn u f) (EProj rn u' (remapProjIdx (recMaskOf rm rn) f))
  SRCase   : ∀ {d u u' bs bs'} → StripRel cm rm {α = α} u u' → StripRelBrs cm rm bs bs'
           → StripRel cm rm (ECase d u bs) (ECase d u' bs')
  SRLit    : ∀ {lit} → StripRel cm rm {α = α} (ELit lit) (ELit lit)
  SRLet    : ∀ {@0 y} {u u' : ETerm α} {v v' : ETerm (α ▸ y)} → StripRel cm rm u u' → StripRel cm rm v v'
           → StripRel cm rm (ELet y u v) (ELet y u' v')

data StripRelList cm rm where
  SRNil  : StripRelList cm rm {α = α} [] []
  SRCons : ∀ {u u' us us'} → StripRel cm rm {α = α} u u' → StripRelList cm rm us us'
         → StripRelList cm rm (u ∷ us) (u' ∷ us')

data StripRelBr cm rm where
  SRBranch : ∀ {@0 d c rF} {rc : Singleton c} {r : Singleton rF} {b b' : ETerm (α ◂▸ rF)}
           → UnusedConMask r (conMaskOf cm d c) b'
           → StripRel cm rm b b'
           → StripRelBr cm rm {d = d} (EBBranch rc r b)
               (EBBranch rc (maskSingRScope (conMaskOf cm d c) r) (substETerm (extESubstMask r (conMaskOf cm d c) (ESWk subRefl)) b'))
  SRAbsurd : ∀ {@0 d c} {rc : Singleton c} {r : Singleton (dataFieldScope c)}
           → StripRelBr cm rm {α = α} {d = d} (EBAbsurd rc r) (EBAbsurd rc r)

data StripRelBrs cm rm where
  SRBsNil  : StripRelBrs cm rm {α = α} {d = d} EBsNil EBsNil
  SRBsCons : ∀ {@0 d c cs} {b b' : EBranch α c} {bs bs' : EBranches α d cs}
           → StripRelBr cm rm b b' → StripRelBrs cm rm bs bs' → StripRelBrs cm rm (EBsCons b bs) (EBsCons b' bs')

data StripRelMaybe (cm : List (List (List Bool))) (rm : List (List Bool)) : Maybe (ETerm mempty) → Maybe (ETerm mempty) → Set where
  SRMNothing : StripRelMaybe cm rm Nothing Nothing
  SRMJust    : ∀ {e e'} → StripRel cm rm e e' → StripRelMaybe cm rm (Just e) (Just e')

@0 stripSigMaybe : List (List (List Bool)) → List (List Bool) → Maybe (ETerm mempty) → Maybe (ETerm mempty)
stripSigMaybe _  _  Nothing  = Nothing
stripSigMaybe cm rm (Just e) = Just (stripFieldsE cm rm e)

opaque
  unfolding ScopeThings RScope rScopeLenIdx _≈ES_ UnusedConMask
            extESubstKeep extESubstList maskRScope maskSingRScope extESubstMask

  -- | Theorem 1.1: `stripFieldsE` produces a valid `StripRel` refinement whenever `FieldsSafe` holds!
  @0 stripFieldsE-rel     : ∀ {cm rm} {t : ETerm α} → FieldsSafe cm rm t → StripRel cm rm t (stripFieldsE cm rm t)
  @0 stripFieldsEList-rel : ∀ {cm rm} {ts : List (ETerm α)} → FieldsSafeList cm rm ts → StripRelList cm rm ts (stripFieldsEList cm rm ts)
  @0 stripFieldsEBr-rel   : ∀ {cm rm} {b : EBranch α {d = d} c} → FieldsSafeBr cm rm b → StripRelBr cm rm b (stripFieldsEBranch cm rm (value (proj₂ d)) b)
  @0 stripFieldsEBrs-rel  : ∀ {cm rm} {bs : EBranches α d cs} → FieldsSafeBrs cm rm bs → StripRelBrs cm rm bs (stripFieldsEBranches cm rm (value (proj₂ d)) bs)

  stripFieldsE-rel FSBox              = SRBox
  stripFieldsE-rel FSVar              = SRVar
  stripFieldsE-rel FSDef              = SRDef
  stripFieldsE-rel (FSCon fs)         = SRCon (stripFieldsEList-rel fs)
  stripFieldsE-rel (FSRecCon fs)      = SRRecCon (stripFieldsEList-rel fs)
  stripFieldsE-rel (FSLam fb)         = SRLam (stripFieldsE-rel fb)
  stripFieldsE-rel (FSApp fu fv)      = SRApp (stripFieldsE-rel fu) (stripFieldsE-rel fv)
  stripFieldsE-rel (FSProj keep fu)   = SRProj keep (stripFieldsE-rel fu)
  stripFieldsE-rel (FSCase fu fbs)    = SRCase (stripFieldsE-rel fu) (stripFieldsEBrs-rel fbs)
  stripFieldsE-rel FSLit              = SRLit
  stripFieldsE-rel (FSLet fu fv)      = SRLet (stripFieldsE-rel fu) (stripFieldsE-rel fv)

  stripFieldsEList-rel FSNil          = SRNil
  stripFieldsEList-rel (FSCons f fs)  = SRCons (stripFieldsE-rel f) (stripFieldsEList-rel fs)

  stripFieldsEBr-rel (FSBranch {rc = _ ⟨ refl ⟩} u fb) = SRBranch u (stripFieldsE-rel fb)
  stripFieldsEBr-rel FSAbsurd         = SRAbsurd

  stripFieldsEBrs-rel FSBsNil         = SRBsNil
  stripFieldsEBrs-rel (FSBsCons b bs) = SRBsCons (stripFieldsEBr-rel b) (stripFieldsEBrs-rel bs)

  -- Helpers: `filterByMask` commutes with `weakenETermList` and `substETermList`!
  @0 weakenETermList-filterByMask : (p : α ⊆ β) (ms : List Bool) (ts : List (ETerm α))
                                  → weakenETermList p (filterByMask ms ts) ≡ filterByMask ms (weakenETermList p ts)
  weakenETermList-filterByMask _ []           _        = refl
  weakenETermList-filterByMask _ (True  ∷ _)  []       = refl
  weakenETermList-filterByMask _ (False ∷ _)  []       = refl
  weakenETermList-filterByMask p (True  ∷ ms) (u ∷ us) = cong (weakenETerm p u ∷_) (weakenETermList-filterByMask p ms us)
  weakenETermList-filterByMask p (False ∷ ms) (_ ∷ us) = weakenETermList-filterByMask p ms us

  @0 substETermList-filterByMask : (σ : ESubst α β) (ms : List Bool) (ts : List (ETerm α))
                                 → substETermList σ (filterByMask ms ts) ≡ filterByMask ms (substETermList σ ts)
  substETermList-filterByMask _ []           _        = refl
  substETermList-filterByMask _ (True  ∷ _)  []       = refl
  substETermList-filterByMask _ (False ∷ _)  []       = refl
  substETermList-filterByMask σ (True  ∷ ms) (u ∷ us) = cong (substETerm σ u ∷_) (substETermList-filterByMask σ ms us)
  substETermList-filterByMask σ (False ∷ ms) (_ ∷ us) = substETermList-filterByMask σ ms us

  -- Helper: `compESubst` commutes through `extESubstMask`!
  @0 compESubst-extMask-keep :
      (r : Singleton rβ) (m : List Bool) (τ : ESubst γ δ) (σ : ESubst α γ) (ρ : ESubst α δ)
    → compESubst τ σ ≈ES ρ
    → compESubst (extESubstKeep (maskSingRScope m r) τ) (extESubstMask r m σ)
      ≈ES extESubstMask r m ρ
  compESubst-extMask-keep ([] ⟨ refl ⟩) _ _ _ _ h = h
  compESubst-extMask-keep ((Erased y ∷ s) ⟨ refl ⟩) [] τ σ ρ h =
    compESubst-extKeep-gen ((Erased y ∷ s) ⟨ refl ⟩) τ σ ρ h
    where
      @0 compESubst-extKeep-gen : ∀ {@0 α γ δ : Scope Name} {@0 rγ : RScope Name}
                                    (r' : Singleton rγ) (τ' : ESubst γ δ) (σ' : ESubst α γ) (ρ' : ESubst α δ)
                                  → compESubst τ' σ' ≈ES ρ'
                                  → compESubst (extESubstKeep r' τ') (extESubstKeep r' σ') ≈ES extESubstKeep r' ρ'
      compESubst-extKeep-gen ([] ⟨ refl ⟩) _ _ _ eq = eq
      compESubst-extKeep-gen ((Erased y0 ∷ s') ⟨ refl ⟩) τ' σ' ρ' eq =
        compESubst-extKeep-gen (s' ⟨ refl ⟩) (liftBindESubst {x = y0} τ') (liftBindESubst {x = y0} σ') (liftBindESubst {x = y0} ρ')
          (λ z k → trans (compESubst-liftBind τ' σ' z k) (liftBindESubst-ext {σ₁ = compESubst τ' σ'} {σ₂ = ρ'} eq z k))
  compESubst-extMask-keep ((Erased y ∷ s) ⟨ refl ⟩) (True ∷ ms) τ σ ρ h =
    compESubst-extMask-keep (s ⟨ refl ⟩) ms (liftBindESubst {x = y} τ) (liftBindESubst {x = y} σ) (liftBindESubst {x = y} ρ)
      (λ z k → trans (compESubst-liftBind τ σ z k) (liftBindESubst-ext {σ₁ = compESubst τ σ} {σ₂ = ρ} h z k))
  compESubst-extMask-keep ((Erased y ∷ s) ⟨ refl ⟩) (False ∷ ms) τ σ ρ h =
    compESubst-extMask-keep (s ⟨ refl ⟩) ms τ (ESCons {x = y} σ EBox) (ESCons {x = y} ρ EBox)
      (compESubst-cons-box τ σ ρ h)

  @0 compESubst-extMask-right :
      (r : Singleton rβ) (m : List Bool) (τ : ESubst γ δ) (σ : ESubst α γ) (ρ : ESubst α δ)
    → compESubst τ σ ≈ES ρ
    → compESubst (extESubstMask r m τ) (extESubstKeep r σ)
      ≈ES extESubstMask r m ρ
  compESubst-extMask-right ([] ⟨ refl ⟩) _ _ _ _ h = h
  compESubst-extMask-right ((Erased y ∷ s) ⟨ refl ⟩) [] τ σ ρ h =
    compESubst-extKeep-gen ((Erased y ∷ s) ⟨ refl ⟩) τ σ ρ h
    where
      @0 compESubst-extKeep-gen : ∀ {@0 α γ δ : Scope Name} {@0 rγ : RScope Name}
                                    (r' : Singleton rγ) (τ' : ESubst γ δ) (σ' : ESubst α γ) (ρ' : ESubst α δ)
                                  → compESubst τ' σ' ≈ES ρ'
                                  → compESubst (extESubstKeep r' τ') (extESubstKeep r' σ') ≈ES extESubstKeep r' ρ'
      compESubst-extKeep-gen ([] ⟨ refl ⟩) _ _ _ eq = eq
      compESubst-extKeep-gen ((Erased y0 ∷ s') ⟨ refl ⟩) τ' σ' ρ' eq =
        compESubst-extKeep-gen (s' ⟨ refl ⟩) (liftBindESubst {x = y0} τ') (liftBindESubst {x = y0} σ') (liftBindESubst {x = y0} ρ')
          (λ z k → trans (compESubst-liftBind τ' σ' z k) (liftBindESubst-ext {σ₁ = compESubst τ' σ'} {σ₂ = ρ'} eq z k))
  compESubst-extMask-right ((Erased y ∷ s) ⟨ refl ⟩) (True ∷ ms) τ σ ρ h =
    compESubst-extMask-right (s ⟨ refl ⟩) ms (liftBindESubst {x = y} τ) (liftBindESubst {x = y} σ) (liftBindESubst {x = y} ρ)
      (λ z k → trans (compESubst-liftBind τ σ z k) (liftBindESubst-ext {σ₁ = compESubst τ σ} {σ₂ = ρ} h z k))
  compESubst-extMask-right ((Erased y ∷ s) ⟨ refl ⟩) (False ∷ ms) τ σ ρ h =
    compESubst-extMask-right (s ⟨ refl ⟩) ms (ESCons {x = y} τ EBox) (liftBindESubst {x = y} σ) (ESCons {x = y} ρ EBox)
      (compESubst-cons-lift τ σ ρ EBox h)

  -- Key commutation law for `SRBranch` under substitution!
  @0 substETerm-extMask-comm :
      (r : Singleton rβ) (m : List Bool) (σ : ESubst α β) (b : ETerm (α ◂▸ rβ))
    → substETerm (extESubstKeep (maskSingRScope m r) σ) (substETerm (extESubstMask r m (ESWk {α = α} subRefl)) b)
      ≡ substETerm (extESubstMask r m (ESWk {α = β} subRefl)) (substETerm (extESubstKeep r σ) b)
  substETerm-extMask-comm {α = α} {β = β} r m σ b =
    trans (substETerm-comp (extESubstKeep (maskSingRScope m r) σ) (extESubstMask r m (ESWk {α = α} subRefl)) b)
          (trans (substETerm-ext {σ₂ = extESubstMask r m σ} (compESubst-extMask-keep r m σ (ESWk {α = α} subRefl) σ
                   (λ w k → trans (lookup-compESubst σ (ESWk {α = α} subRefl) w k)
                                  (cong (lookupESubst σ w) (coerce-subRefl k)))) b)
                 (sym (trans (substETerm-comp (extESubstMask r m (ESWk {α = β} subRefl)) (extESubstKeep r σ) b)
                             (substETerm-ext {σ₂ = extESubstMask r m σ} (compESubst-extMask-right r m (ESWk {α = β} subRefl) σ σ
                               (λ w k → trans (lookup-compESubst (ESWk {α = β} subRefl) σ w k)
                                              (substETerm-id (lookupESubst σ w k)))) b))))

  -- Key commutation law for `SRBranch` under weakening (derived directly via `ESWk p`!)
  @0 weakenETerm-extMask-comm :
      (r : Singleton rβ) (m : List Bool) (p : α ⊆ β) (b : ETerm (α ◂▸ rβ))
    → weakenETerm (subExtScopeKeep (maskSingRScope m r) p) (substETerm (extESubstMask r m (ESWk {α = α} subRefl)) b)
      ≡ substETerm (extESubstMask r m (ESWk {α = β} subRefl)) (weakenETerm (subExtScopeKeep r p) b)
  weakenETerm-extMask-comm {α = α} {β = β} r m p b =
    let t0 = substETerm (extESubstMask r m (ESWk {α = α} subRefl)) b
    in trans (sym (substETerm-wk (subExtScopeKeep (maskSingRScope m r) p) t0))
             (trans (substETerm-ext (symES {σ₁ = extESubstKeep (maskSingRScope m r) (ESWk p)} {σ₂ = ESWk (subExtScopeKeep (maskSingRScope m r) p)} (extESubstKeep-wk (maskSingRScope m r) p)) t0)
                    (trans (substETerm-extMask-comm r m (ESWk p) b)
                           (cong (substETerm (extESubstMask r m (ESWk {α = β} subRefl)))
                                 (trans (substETerm-ext (extESubstKeep-wk r p) b)
                                        (substETerm-wk (subExtScopeKeep r p) b)))))
    where
      @0 symES : ∀ {σ₁ σ₂ : ESubst γ δ} → σ₁ ≈ES σ₂ → σ₂ ≈ES σ₁
      symES h w k = sym (h w k)

  -- Clean direct proof: for any `r = r₁ ++ (y ∷ s)`, `PresUnused (rScopeLenIdx s) (extESubstKeep r σ)`!
  @0 presUnused-extKeep-zero :
      (s : Singleton rβ) (σ : ESubst α β)
    → PresUnused (rScopeLenIdx s) (extESubstKeep s (liftBindESubst {x = y} σ))
  presUnused-extKeep-zero {y = y} s σ =
    subst0 (λ idx → PresUnused idx (extESubstKeep s (liftBindESubst {x = y} σ)))
           (addIdx-zero (rScopeLenIdx s))
           (presUnused-extKeep s (presUnused-liftBind-zero σ))
    where
      @0 addIdx-zero : (m : Index) → addIdx m Zero ≡ m
      addIdx-zero Zero    = refl
      addIdx-zero (Suc m) = cong Suc (addIdx-zero m)

  @0 UnusedConMask-subst :
      (r : Singleton rβ) (m : List Bool) (σ : ESubst α β) (b : ETerm (α ◂▸ rβ))
    → UnusedConMask r m b → UnusedConMask r m (substETerm (extESubstKeep r σ) b)
  UnusedConMask-subst _                         []           _ _ _        = tt
  UnusedConMask-subst ([] ⟨ refl ⟩)             (_ ∷ _)      _ _ _        = tt
  UnusedConMask-subst ((Erased y ∷ s) ⟨ refl ⟩) (True  ∷ ms) σ b u        =
    UnusedConMask-subst (s ⟨ refl ⟩) ms (liftBindESubst {x = y} σ) b u
  UnusedConMask-subst ((Erased y ∷ s) ⟨ refl ⟩) (False ∷ ms) σ b (u0 , u) =
    isVarUsedE-subst-unused (presUnused-extKeep-zero (s ⟨ refl ⟩) σ) b u0
    , UnusedConMask-subst (s ⟨ refl ⟩) ms (liftBindESubst {x = y} σ) b u

  @0 UnusedConMask-weaken :
      (r : Singleton rβ) (m : List Bool) (p : α ⊆ β) (b : ETerm (α ◂▸ rβ))
    → UnusedConMask r m b → UnusedConMask r m (weakenETerm (subExtScopeKeep r p) b)
  UnusedConMask-weaken r m p b u =
    transport (UnusedConMask r m)
              (trans (substETerm-ext (extESubstKeep-wk r p) b) (substETerm-wk (subExtScopeKeep r p) b))
              (UnusedConMask-subst r m (ESWk p) b u)

  -- | Lemma 1.2: Weakening & Substitution Closure of `StripRel`!
  @0 StripRel-weaken     : ∀ {cm rm} (p : α ⊆ β) {u u' : ETerm α} → StripRel cm rm u u' → StripRel cm rm (weakenETerm p u) (weakenETerm p u')
  @0 StripRelList-weaken : ∀ {cm rm} (p : α ⊆ β) {us us' : List (ETerm α)} → StripRelList cm rm us us' → StripRelList cm rm (weakenETermList p us) (weakenETermList p us')
  @0 StripRelBr-weaken   : ∀ {cm rm} (p : α ⊆ β) {b b' : EBranch α {d = d} c} → StripRelBr cm rm b b' → StripRelBr cm rm (weakenEBranch p b) (weakenEBranch p b')
  @0 StripRelBrs-weaken  : ∀ {cm rm} (p : α ⊆ β) {bs bs' : EBranches α d cs} → StripRelBrs cm rm bs bs' → StripRelBrs cm rm (weakenEBranches p bs) (weakenEBranches p bs')

  StripRel-weaken _ SRBox              = SRBox
  StripRel-weaken _ SRVar              = SRVar
  StripRel-weaken _ SRDef              = SRDef
  StripRel-weaken {cm = cm} p (SRCon {d = d} {c = c} {us' = us'} rs) =
    transport (StripRel _ _ _) (sym (cong (ECon d c) (weakenETermList-filterByMask p (conMaskOf cm d c) us')))
              (SRCon (StripRelList-weaken p rs))
  StripRel-weaken {rm = rm} p (SRRecCon {rn = rn} {us' = us'} rs) =
    transport (StripRel _ _ _) (sym (cong (ERecCon rn) (weakenETermList-filterByMask p (recMaskOf rm rn) us')))
              (SRRecCon (StripRelList-weaken p rs))
  StripRel-weaken p (SRLam rb)         = SRLam (StripRel-weaken (subBindKeep p) rb)
  StripRel-weaken p (SRApp r1 r2)      = SRApp (StripRel-weaken p r1) (StripRel-weaken p r2)
  StripRel-weaken p (SRProj keep ru)   = SRProj keep (StripRel-weaken p ru)
  StripRel-weaken p (SRCase ru rbs)    = SRCase (StripRel-weaken p ru) (StripRelBrs-weaken p rbs)
  StripRel-weaken _ SRLit              = SRLit
  StripRel-weaken p (SRLet r1 r2)      = SRLet (StripRel-weaken p r1) (StripRel-weaken (subBindKeep p) r2)

  StripRelList-weaken _ SRNil          = SRNil
  StripRelList-weaken p (SRCons r rs)  = SRCons (StripRel-weaken p r) (StripRelList-weaken p rs)

  StripRelBr-weaken {cm = cm} p (SRBranch {d = d} {c = c} {rc = rc} {r = r} {b' = b'} u rb) =
    transport (StripRelBr _ _ _)
              (sym (cong (EBBranch rc (maskSingRScope (conMaskOf cm d c) r)) (weakenETerm-extMask-comm r (conMaskOf cm d c) p b')))
              (SRBranch (UnusedConMask-weaken r (conMaskOf cm d c) p b' u) (StripRel-weaken (subExtScopeKeep r p) rb))
  StripRelBr-weaken _ SRAbsurd = SRAbsurd

  StripRelBrs-weaken _ SRBsNil         = SRBsNil
  StripRelBrs-weaken p (SRBsCons b bs) = SRBsCons (StripRelBr-weaken p b) (StripRelBrs-weaken p bs)

  @0 StripRelSubst : List (List (List Bool)) → List (List Bool) → ESubst α β → ESubst α β → Set
  StripRelSubst {α = α} cm rm σ₁ σ₂ =
    ∀ (@0 z : Name) (k : z ∈ α) → StripRel cm rm (lookupESubst σ₁ z k) (lookupESubst σ₂ z k)

  @0 stripRelSubst-lift : ∀ {cm rm} {σ₁ σ₂ : ESubst α β}
                        → StripRelSubst cm rm σ₁ σ₂
                        → StripRelSubst cm rm (liftBindESubst {x = y} σ₁) (liftBindESubst {x = y} σ₂)
  stripRelSubst-lift _ _ (Zero ⟨ IsZero refl ⟩) = SRVar
  stripRelSubst-lift {y = y} {σ₁ = σ₁} {σ₂ = σ₂} h z (Suc n ⟨ IsSuc k ⟩) =
    transport (λ a → StripRel _ _ a _)
              (sym (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₁) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
                          (lookupESubst-weaken (subBindDrop subRefl) σ₁ z (n ⟨ k ⟩))))
              (transport (StripRel _ _ _)
                         (sym (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₂) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
                                     (lookupESubst-weaken (subBindDrop subRefl) σ₂ z (n ⟨ k ⟩))))
                         (StripRel-weaken (subBindDrop subRefl) (h z (n ⟨ k ⟩))))

  @0 stripRelSubst-extKeep : ∀ {cm rm} (r : Singleton rβ) {σ₁ σ₂ : ESubst α β}
                           → StripRelSubst cm rm σ₁ σ₂
                           → StripRelSubst cm rm (extESubstKeep r σ₁) (extESubstKeep r σ₂)
  stripRelSubst-extKeep ([] ⟨ refl ⟩) h = h
  stripRelSubst-extKeep ((Erased y ∷ s) ⟨ refl ⟩) {σ₁ = σ₁} {σ₂ = σ₂} h =
    stripRelSubst-extKeep (s ⟨ refl ⟩) (stripRelSubst-lift {y = y} {σ₁ = σ₁} {σ₂ = σ₂} h)

  @0 StripRel-subst     : ∀ {cm rm} {σ₁ σ₂ : ESubst α β} → StripRelSubst cm rm σ₁ σ₂ → {u u' : ETerm α} → StripRel cm rm u u' → StripRel cm rm (substETerm σ₁ u) (substETerm σ₂ u')
  @0 StripRelList-subst : ∀ {cm rm} {σ₁ σ₂ : ESubst α β} → StripRelSubst cm rm σ₁ σ₂ → {us us' : List (ETerm α)} → StripRelList cm rm us us' → StripRelList cm rm (substETermList σ₁ us) (substETermList σ₂ us')
  @0 StripRelBr-subst   : ∀ {cm rm} {σ₁ σ₂ : ESubst α β} → StripRelSubst cm rm σ₁ σ₂ → {b b' : EBranch α {d = d} c} → StripRelBr cm rm b b' → StripRelBr cm rm (substEBranch σ₁ b) (substEBranch σ₂ b')
  @0 StripRelBrs-subst  : ∀ {cm rm} {σ₁ σ₂ : ESubst α β} → StripRelSubst cm rm σ₁ σ₂ → {bs bs' : EBranches α d cs} → StripRelBrs cm rm bs bs' → StripRelBrs cm rm (substEBranches σ₁ bs) (substEBranches σ₂ bs')

  StripRel-subst _ SRBox              = SRBox
  StripRel-subst h (SRVar {y = ⟨ z ⟩ k}) = h z k
  StripRel-subst _ SRDef              = SRDef
  StripRel-subst {cm = cm} {σ₂ = σ₂} h (SRCon {d = d} {c = c} {us' = us'} rs) =
    transport (StripRel _ _ _) (sym (cong (ECon d c) (substETermList-filterByMask σ₂ (conMaskOf cm d c) us')))
              (SRCon (StripRelList-subst h rs))
  StripRel-subst {rm = rm} {σ₂ = σ₂} h (SRRecCon {rn = rn} {us' = us'} rs) =
    transport (StripRel _ _ _) (sym (cong (ERecCon rn) (substETermList-filterByMask σ₂ (recMaskOf rm rn) us')))
              (SRRecCon (StripRelList-subst h rs))
  StripRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (SRLam rb) = SRLam (StripRel-subst (stripRelSubst-lift {σ₁ = σ₁} {σ₂ = σ₂} h) rb)
  StripRel-subst h (SRApp r1 r2)      = SRApp (StripRel-subst h r1) (StripRel-subst h r2)
  StripRel-subst h (SRProj keep ru)   = SRProj keep (StripRel-subst h ru)
  StripRel-subst h (SRCase ru rbs)    = SRCase (StripRel-subst h ru) (StripRelBrs-subst h rbs)
  StripRel-subst _ SRLit              = SRLit
  StripRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (SRLet r1 r2) = SRLet (StripRel-subst h r1) (StripRel-subst (stripRelSubst-lift {σ₁ = σ₁} {σ₂ = σ₂} h) r2)

  StripRelList-subst _ SRNil          = SRNil
  StripRelList-subst h (SRCons r rs)  = SRCons (StripRel-subst h r) (StripRelList-subst h rs)

  StripRelBr-subst {cm = cm} {σ₁ = σ₁} {σ₂ = σ₂} h (SRBranch {d = d} {c = c} {rc = rc} {r = r} {b' = b'} u rb) =
    transport (StripRelBr _ _ _)
              (sym (cong (EBBranch rc (maskSingRScope (conMaskOf cm d c) r)) (substETerm-extMask-comm r (conMaskOf cm d c) σ₂ b')))
              (SRBranch (UnusedConMask-subst r (conMaskOf cm d c) σ₂ b' u) (StripRel-subst (stripRelSubst-extKeep r {σ₁ = σ₁} {σ₂ = σ₂} h) rb))
  StripRelBr-subst _ SRAbsurd = SRAbsurd

  StripRelBrs-subst _ SRBsNil         = SRBsNil
  StripRelBrs-subst h (SRBsCons b bs) = SRBsCons (StripRelBr-subst h b) (StripRelBrs-subst h bs)

  @0 StripRel-substETop : ∀ {cm rm} {u u' : ETerm α} {b b' : ETerm (α ▸ x)}
                        → StripRel cm rm u u' → StripRel cm rm b b'
                        → StripRel cm rm (substETop u b) (substETop u' b')
  StripRel-substETop {x = x} {cm = cm} {rm = rm} {u = u} {u' = u'} ru rb = StripRel-subst subStep rb
    where
      @0 subStep : StripRelSubst cm rm (ESCons {x = x} (ESWk subRefl) u) (ESCons {x = x} (ESWk subRefl) u')
      subStep _ (Zero ⟨ IsZero refl ⟩) = ru
      subStep z (Suc n ⟨ IsSuc k ⟩) =
        transport (λ a → StripRel cm rm a (lookupESubst (ESCons {x = x} (ESWk subRefl) u') z (Suc n ⟨ IsSuc k ⟩)))
                  (sym (lookupESubst-cons-there (ESWk subRefl) u z (n ⟨ k ⟩)))
                  (transport (StripRel cm rm (EVar (⟨ z ⟩ coerce subRefl (n ⟨ k ⟩))))
                             (sym (lookupESubst-cons-there (ESWk subRefl) u' z (n ⟨ k ⟩))) SRVar)

  -- Key Pass 3 Lemma: Under `UnusedConMask r m body`, `boxMasked m args` substitutes identically to `args`!
  @0 extESubstList-boxMasked-exists :
      (r : Singleton rβ) (m : List Bool) (σ₁ : ESubst α mempty) (σ : ESubst γ mempty) (args : List (ETerm mempty)) (σ₂ : ESubst (α ◂▸ rβ) mempty)
    → extESubstList r σ₁ args ≡ Just σ₂
    → Σ[ σ₀ ∈ ESubst (γ ◂▸ rβ) mempty ] (extESubstList r σ (boxMasked m args) ≡ Just σ₀)
  extESubstList-boxMasked-exists ([] ⟨ refl ⟩) [] _ _ [] _ _ = _ , refl
  extESubstList-boxMasked-exists ([] ⟨ refl ⟩) [] _ _ (_ ∷ _) _ ()
  extESubstList-boxMasked-exists ([] ⟨ refl ⟩) (True ∷ _) _ _ [] _ _ = _ , refl
  extESubstList-boxMasked-exists ([] ⟨ refl ⟩) (True ∷ _) _ _ (_ ∷ _) _ ()
  extESubstList-boxMasked-exists ([] ⟨ refl ⟩) (False ∷ _) _ _ [] _ _ = _ , refl
  extESubstList-boxMasked-exists ([] ⟨ refl ⟩) (False ∷ _) _ _ (_ ∷ _) _ ()
  extESubstList-boxMasked-exists ((Erased _ ∷ _) ⟨ refl ⟩) [] _ _ [] _ ()
  extESubstList-boxMasked-exists ((Erased y ∷ s) ⟨ refl ⟩) [] σ₁ σ (a ∷ as) σ₂ eq =
    extESubstList-boxMasked-exists (s ⟨ refl ⟩) [] (ESCons {x = y} σ₁ a) (ESCons {x = y} σ a) as σ₂ eq
  extESubstList-boxMasked-exists ((Erased _ ∷ _) ⟨ refl ⟩) (True ∷ _) _ _ [] _ ()
  extESubstList-boxMasked-exists ((Erased y ∷ s) ⟨ refl ⟩) (True ∷ ms) σ₁ σ (a ∷ as) σ₂ eq =
    extESubstList-boxMasked-exists (s ⟨ refl ⟩) ms (ESCons {x = y} σ₁ a) (ESCons {x = y} σ a) as σ₂ eq
  extESubstList-boxMasked-exists ((Erased _ ∷ _) ⟨ refl ⟩) (False ∷ _) _ _ [] _ ()
  extESubstList-boxMasked-exists ((Erased y ∷ s) ⟨ refl ⟩) (False ∷ ms) σ₁ σ (a ∷ as) σ₂ eq =
    extESubstList-boxMasked-exists (s ⟨ refl ⟩) ms (ESCons {x = y} σ₁ a) (ESCons {x = y} σ EBox) as σ₂ eq

  @0 extESubstList-exists :
      (r : Singleton rβ) (σ₁ : ESubst α mempty) (σ : ESubst γ mempty) (args : List (ETerm mempty)) (σ₂ : ESubst (α ◂▸ rβ) mempty)
    → extESubstList r σ₁ args ≡ Just σ₂
    → Σ[ τ' ∈ ESubst (γ ◂▸ rβ) mempty ] (extESubstList r σ args ≡ Just τ')
  extESubstList-exists ([] ⟨ refl ⟩) _ _ [] _ _ = _ , refl
  extESubstList-exists ([] ⟨ refl ⟩) _ _ (_ ∷ _) _ ()
  extESubstList-exists ((Erased _ ∷ _) ⟨ refl ⟩) _ _ [] _ ()
  extESubstList-exists ((Erased y ∷ s) ⟨ refl ⟩) σ₁ σ (a ∷ as) σ₂ eq =
    extESubstList-exists (s ⟨ refl ⟩) (ESCons {x = y} σ₁ a) (ESCons {x = y} σ a) as σ₂ eq

  @0 extESubstList-filterByMask-exists :
      (r : Singleton rβ) (m : List Bool) (σ₁ : ESubst α mempty) (σ : ESubst γ mempty) (args : List (ETerm mempty)) (σ₂ : ESubst (α ◂▸ rβ) mempty)
    → extESubstList r σ₁ args ≡ Just σ₂
    → Σ[ τ' ∈ ESubst (γ ◂▸ maskRScope m rβ) mempty ] (extESubstList (maskSingRScope m r) σ (filterByMask m args) ≡ Just τ')
  extESubstList-filterByMask-exists ([] ⟨ refl ⟩) [] _ _ [] _ _ = _ , refl
  extESubstList-filterByMask-exists ([] ⟨ refl ⟩) [] _ _ (_ ∷ _) _ ()
  extESubstList-filterByMask-exists ([] ⟨ refl ⟩) (True ∷ _) _ _ [] _ _ = _ , refl
  extESubstList-filterByMask-exists ([] ⟨ refl ⟩) (True ∷ _) _ _ (_ ∷ _) _ ()
  extESubstList-filterByMask-exists ([] ⟨ refl ⟩) (False ∷ _) _ _ [] _ _ = _ , refl
  extESubstList-filterByMask-exists ([] ⟨ refl ⟩) (False ∷ _) _ _ (_ ∷ _) _ ()
  extESubstList-filterByMask-exists ((Erased _ ∷ _) ⟨ refl ⟩) [] _ _ [] _ ()
  extESubstList-filterByMask-exists ((Erased y ∷ s) ⟨ refl ⟩) [] σ₁ σ (a ∷ as) σ₂ eq =
    extESubstList-exists (s ⟨ refl ⟩) (ESCons {x = y} σ₁ a) (ESCons {x = y} σ a) as σ₂ eq
  extESubstList-filterByMask-exists ((Erased _ ∷ _) ⟨ refl ⟩) (True ∷ _) _ _ [] _ ()
  extESubstList-filterByMask-exists ((Erased y ∷ s) ⟨ refl ⟩) (True ∷ ms) σ₁ σ (a ∷ as) σ₂ eq =
    extESubstList-filterByMask-exists (s ⟨ refl ⟩) ms (ESCons {x = y} σ₁ a) (ESCons {x = y} σ a) as σ₂ eq
  extESubstList-filterByMask-exists ((Erased _ ∷ _) ⟨ refl ⟩) (False ∷ _) _ _ [] _ ()
  extESubstList-filterByMask-exists ((Erased y ∷ s) ⟨ refl ⟩) (False ∷ ms) σ₁ σ (a ∷ as) σ₂ eq =
    extESubstList-filterByMask-exists (s ⟨ refl ⟩) ms (ESCons {x = y} σ₁ a) σ as σ₂ eq

  -- Helper: `extESubstList r σ₁ (boxMasked m args)` and `extESubstList r σ₂ args` agree on every variable used in `body`!
  @0 extESubstList-boxMasked-agree :
      (r : Singleton rβ) (m : List Bool) (σ₁ σ₂ : ESubst α mempty) (args : List (ETerm mempty))
      (τ₁ τ₂ : ESubst (α ◂▸ rβ) mempty) (body : ETerm (α ◂▸ rβ))
    → UnusedConMask r m body
    → (∀ (@0 w : Name) (j : w ∈ α) → isVarUsedE (addIdx (rScopeLenIdx r) (value j)) body ≡ True → lookupESubst σ₁ w j ≡ lookupESubst σ₂ w j)
    → extESubstList r σ₁ (boxMasked m args) ≡ Just τ₁
    → extESubstList r σ₂ args ≡ Just τ₂
    → ∀ (@0 z : Name) (k : z ∈ (α ◂▸ rβ)) → isVarUsedE (value k) body ≡ True → lookupESubst τ₁ z k ≡ lookupESubst τ₂ z k
  extESubstList-boxMasked-agree ([] ⟨ refl ⟩) [] _ _ [] _ _ _ _ h e1 e2 z k used with just-inj e1 | just-inj e2
  ... | refl | refl = h z k used
  extESubstList-boxMasked-agree ([] ⟨ refl ⟩) [] _ _ (_ ∷ _) _ _ _ _ _ () _ _ _ _
  extESubstList-boxMasked-agree ([] ⟨ refl ⟩) (True ∷ _) _ _ [] _ _ _ _ h e1 e2 z k used with just-inj e1 | just-inj e2
  ... | refl | refl = h z k used
  extESubstList-boxMasked-agree ([] ⟨ refl ⟩) (True ∷ _) _ _ (_ ∷ _) _ _ _ _ _ () _ _ _ _
  extESubstList-boxMasked-agree ([] ⟨ refl ⟩) (False ∷ _) _ _ [] _ _ _ _ h e1 e2 z k used with just-inj e1 | just-inj e2
  ... | refl | refl = h z k used
  extESubstList-boxMasked-agree ([] ⟨ refl ⟩) (False ∷ _) _ _ (_ ∷ _) _ _ _ _ _ () _ _ _ _
  extESubstList-boxMasked-agree ((Erased _ ∷ _) ⟨ refl ⟩) [] _ _ [] _ _ _ _ _ () _ _ _ _
  extESubstList-boxMasked-agree {α = α} ((Erased y ∷ s) ⟨ refl ⟩) [] σ₁ σ₂ (a ∷ as) τ₁ τ₂ body _ h e1 e2 =
    extESubstList-boxMasked-agree (s ⟨ refl ⟩) [] (ESCons {x = y} σ₁ a) (ESCons {x = y} σ₂ a) as τ₁ τ₂ body tt stepFn e1 e2
    where
      @0 addIdx-suc : (m n : Index) → addIdx m (Suc n) ≡ Suc (addIdx m n)
      addIdx-suc Zero    _ = refl
      addIdx-suc (Suc m) n = cong Suc (addIdx-suc m n)
      @0 stepFn : ∀ (@0 w : Name) (j : w ∈ (α ▸ y)) → isVarUsedE (addIdx (rScopeLenIdx (s ⟨ refl ⟩)) (value j)) body ≡ True
                → lookupESubst (ESCons {x = y} σ₁ a) w j ≡ lookupESubst (ESCons {x = y} σ₂ a) w j
      stepFn _ (Zero ⟨ IsZero refl ⟩) _ = refl
      stepFn w (Suc n ⟨ IsSuc j ⟩) used =
        trans (lookupESubst-cons-there σ₁ a w (n ⟨ j ⟩))
              (trans (h w (n ⟨ j ⟩) (subst0 (λ idx → isVarUsedE idx body ≡ True) (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) n) used))
                     (sym (lookupESubst-cons-there σ₂ a w (n ⟨ j ⟩))))
  extESubstList-boxMasked-agree ((Erased _ ∷ _) ⟨ refl ⟩) (True ∷ _) _ _ [] _ _ _ _ _ () _ _ _ _
  extESubstList-boxMasked-agree {α = α} ((Erased y ∷ s) ⟨ refl ⟩) (True ∷ ms) σ₁ σ₂ (a ∷ as) τ₁ τ₂ body u h e1 e2 =
    extESubstList-boxMasked-agree (s ⟨ refl ⟩) ms (ESCons {x = y} σ₁ a) (ESCons {x = y} σ₂ a) as τ₁ τ₂ body u stepFn e1 e2
    where
      @0 addIdx-suc : (m n : Index) → addIdx m (Suc n) ≡ Suc (addIdx m n)
      addIdx-suc Zero    _ = refl
      addIdx-suc (Suc m) n = cong Suc (addIdx-suc m n)
      @0 stepFn : ∀ (@0 w : Name) (j : w ∈ (α ▸ y)) → isVarUsedE (addIdx (rScopeLenIdx (s ⟨ refl ⟩)) (value j)) body ≡ True
                → lookupESubst (ESCons {x = y} σ₁ a) w j ≡ lookupESubst (ESCons {x = y} σ₂ a) w j
      stepFn _ (Zero ⟨ IsZero refl ⟩) _ = refl
      stepFn w (Suc n ⟨ IsSuc j ⟩) used =
        trans (lookupESubst-cons-there σ₁ a w (n ⟨ j ⟩))
              (trans (h w (n ⟨ j ⟩) (subst0 (λ idx → isVarUsedE idx body ≡ True) (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) n) used))
                     (sym (lookupESubst-cons-there σ₂ a w (n ⟨ j ⟩))))
  extESubstList-boxMasked-agree ((Erased _ ∷ _) ⟨ refl ⟩) (False ∷ _) _ _ [] _ _ _ _ _ () _ _ _ _
  extESubstList-boxMasked-agree {α = α} ((Erased y ∷ s) ⟨ refl ⟩) (False ∷ ms) σ₁ σ₂ (a ∷ as) τ₁ τ₂ body (u0 , u) h e1 e2 =
    extESubstList-boxMasked-agree (s ⟨ refl ⟩) ms (ESCons {x = y} σ₁ EBox) (ESCons {x = y} σ₂ a) as τ₁ τ₂ body u stepFn e1 e2
    where
      @0 addIdx-zero : (m : Index) → addIdx m Zero ≡ m
      addIdx-zero Zero    = refl
      addIdx-zero (Suc m) = cong Suc (addIdx-zero m)
      @0 addIdx-suc : (m n : Index) → addIdx m (Suc n) ≡ Suc (addIdx m n)
      addIdx-suc Zero    _ = refl
      addIdx-suc (Suc m) n = cong Suc (addIdx-suc m n)
      @0 true-neq-false : True ≡ False → ⊥
      true-neq-false ()
      @0 stepFn : ∀ (@0 w : Name) (j : w ∈ (α ▸ y)) → isVarUsedE (addIdx (rScopeLenIdx (s ⟨ refl ⟩)) (value j)) body ≡ True
                → lookupESubst (ESCons {x = y} σ₁ EBox) w j ≡ lookupESubst (ESCons {x = y} σ₂ a) w j
      stepFn _ (Zero ⟨ IsZero refl ⟩) used =
        ⊥-elim (true-neq-false (trans (sym (subst0 (λ idx → isVarUsedE idx body ≡ True) (addIdx-zero (rScopeLenIdx (s ⟨ refl ⟩))) used)) u0))
      stepFn w (Suc n ⟨ IsSuc j ⟩) used =
        trans (lookupESubst-cons-there σ₁ EBox w (n ⟨ j ⟩))
              (trans (h w (n ⟨ j ⟩) (subst0 (λ idx → isVarUsedE idx body ≡ True) (addIdx-suc (rScopeLenIdx (s ⟨ refl ⟩)) n) used))
                     (sym (lookupESubst-cons-there σ₂ a w (n ⟨ j ⟩))))

  -- Helper: `StripRelMaybe`, `StripRelList` lookup/extSubst, `StripRelBrs` lookup
  @0 StripRelMaybe-just : ∀ {cm rm} {m₁ m₂ : Maybe (ETerm mempty)} {b₁}
                        → StripRelMaybe cm rm m₁ m₂ → m₁ ≡ Just b₁
                        → Σ[ b₂ ∈ ETerm mempty ] (m₂ ≡ Just b₂ × StripRel cm rm b₁ b₂)
  StripRelMaybe-just (SRMJust rb) refl = _ , (refl , rb)

  @0 StripRelMaybe-nothing : ∀ {cm rm} {m₁ m₂ : Maybe (ETerm mempty)}
                           → StripRelMaybe cm rm m₁ m₂ → m₁ ≡ Nothing → m₂ ≡ Nothing
  StripRelMaybe-nothing SRMNothing refl = refl

  @0 StripRelList-lookupIdx : ∀ {cm rm} {us us' : List (ETerm α)} {f : Index} {fld : ETerm α}
                            → StripRelList cm rm us us' → lookupEListIdx us f ≡ Just fld
                            → Σ[ fld' ∈ ETerm α ] (lookupEListIdx us' f ≡ Just fld' × StripRel cm rm fld fld')
  StripRelList-lookupIdx SRNil ()
  StripRelList-lookupIdx {f = Zero}  (SRCons ru _) refl = _ , (refl , ru)
  StripRelList-lookupIdx {f = Suc _} (SRCons _ rs) eq   = StripRelList-lookupIdx rs eq

  @0 StripRelBrs-lookup : ∀ {cm rm} {c} {bs bs' : EBranches α d cs} {br : EBranch α c}
                        → StripRelBrs cm rm bs bs' → lookupEBranch c bs ≡ Just br
                        → Σ[ br' ∈ EBranch α c ] (lookupEBranch c bs' ≡ Just br' × StripRelBr cm rm br br')
  StripRelBrs-lookup SRBsNil ()
  StripRelBrs-lookup {c = c} (SRBsCons (SRBranch {rc = sing c'} u rb) rbs) eq with decNamesInR c c'
  ... | (True  ⟨ refl ⟩) with just-inj eq
  ...   | refl = _ , (refl , SRBranch u rb)
  StripRelBrs-lookup {c = c} (SRBsCons (SRBranch {rc = sing c'} _ _) rbs) eq | (False ⟨ _ ⟩) = StripRelBrs-lookup rbs eq
  StripRelBrs-lookup {c = c} (SRBsCons (SRAbsurd {rc = sing c'}) rbs) eq with decNamesInR c c'
  ... | (True  ⟨ refl ⟩) with just-inj eq
  ...   | refl = _ , (refl , SRAbsurd)
  StripRelBrs-lookup {c = c} (SRBsCons (SRAbsurd {rc = sing c'}) rbs) eq | (False ⟨ _ ⟩) = StripRelBrs-lookup rbs eq

  @0 StripRel-extESubstList :
      ∀ {cm rm} (r : Singleton rβ) {σ₁ σ₂ : ESubst α mempty} {args args' : List (ETerm mempty)} {σ₁' : ESubst (α ◂▸ rβ) mempty}
    → StripRelSubst cm rm σ₁ σ₂ → StripRelList cm rm args args' → extESubstList r σ₁ args ≡ Just σ₁'
    → Σ[ σ₂' ∈ ESubst (α ◂▸ rβ) mempty ] (extESubstList r σ₂ args' ≡ Just σ₂' × StripRelSubst cm rm σ₁' σ₂')
  StripRel-extESubstList ([] ⟨ refl ⟩) h SRNil eq with just-inj eq
  ... | refl = _ , (refl , h)
  StripRel-extESubstList ([] ⟨ refl ⟩) _ (SRCons _ _) ()
  StripRel-extESubstList ((Erased _ ∷ _) ⟨ refl ⟩) _ SRNil ()
  StripRel-extESubstList {cm = cm} {rm = rm} ((Erased y ∷ s) ⟨ refl ⟩) {σ₁ = σ₁} {σ₂ = σ₂} h (SRCons {u = u} {u' = u'} ru rs) eq =
    StripRel-extESubstList (s ⟨ refl ⟩) agree rs eq
    where
      @0 agree : StripRelSubst cm rm (ESCons {x = y} σ₁ u) (ESCons {x = y} σ₂ u')
      agree _ (Zero ⟨ IsZero refl ⟩) = ru
      agree z (Suc n ⟨ IsSuc k ⟩) =
        transport (λ a → StripRel cm rm a _) (sym (lookupESubst-cons-there σ₁ u z (n ⟨ k ⟩)))
                  (transport (StripRel cm rm _) (sym (lookupESubst-cons-there σ₂ u' z (n ⟨ k ⟩))) (h z (n ⟨ k ⟩)))

  @0 StripRel-not-box : ∀ {cm rm} {a b : ETerm mempty} → StripRel cm rm a b → (a ≡ EBox → ⊥) → b ≡ EBox → ⊥
  StripRel-not-box SRBox h _ = h refl
  StripRel-not-box SRVar _ ()
  StripRel-not-box SRDef _ ()
  StripRel-not-box (SRCon _) _ ()
  StripRel-not-box (SRRecCon _) _ ()
  StripRel-not-box (SRLam _) _ ()
  StripRel-not-box (SRApp _ _) _ ()
  StripRel-not-box (SRProj _ _) _ ()
  StripRel-not-box (SRCase _ _) _ ()
  StripRel-not-box SRLit _ ()
  StripRel-not-box (SRLet _ _) _ ()

  @0 StripRel-not-lam : ∀ {cm rm} {a b : ETerm mempty} {@0 y} {t : ETerm (mempty ▸ y)}
                      → StripRel cm rm a b → (∀ {@0 y' t'} → a ≡ ELam y' t' → ⊥) → b ≡ ELam y t → ⊥
  StripRel-not-lam (SRLam _) h _ = h refl
  StripRel-not-lam SRBox _ ()
  StripRel-not-lam SRVar _ ()
  StripRel-not-lam SRDef _ ()
  StripRel-not-lam (SRCon _) _ ()
  StripRel-not-lam (SRRecCon _) _ ()
  StripRel-not-lam (SRApp _ _) _ ()
  StripRel-not-lam (SRProj _ _) _ ()
  StripRel-not-lam (SRCase _ _) _ ()
  StripRel-not-lam SRLit _ ()
  StripRel-not-lam (SRLet _ _) _ ()

  @0 StripRel-not-rec : ∀ {cm rm} {a b : ETerm mempty} {rn' fs'}
                      → StripRel cm rm a b → (∀ {rn0 fs0} → a ≡ ERecCon rn0 fs0 → ⊥) → b ≡ ERecCon rn' fs' → ⊥
  StripRel-not-rec (SRRecCon _) h _ = h refl
  StripRel-not-rec SRBox _ ()
  StripRel-not-rec SRVar _ ()
  StripRel-not-rec SRDef _ ()
  StripRel-not-rec (SRCon _) _ ()
  StripRel-not-rec (SRLam _) _ ()
  StripRel-not-rec (SRApp _ _) _ ()
  StripRel-not-rec (SRProj _ _) _ ()
  StripRel-not-rec (SRCase _ _) _ ()
  StripRel-not-rec SRLit _ ()
  StripRel-not-rec (SRLet _ _) _ ()

  @0 StripRel-not-con : ∀ {cm rm} {a b : ETerm mempty} {d' c' args'}
                      → StripRel cm rm a b → (∀ {d0 c0 args0} → a ≡ ECon d0 c0 args0 → ⊥) → b ≡ ECon d' c' args' → ⊥
  StripRel-not-con (SRCon _) h _ = h refl
  StripRel-not-con SRBox _ ()
  StripRel-not-con SRVar _ ()
  StripRel-not-con SRDef _ ()
  StripRel-not-con (SRRecCon _) _ ()
  StripRel-not-con (SRLam _) _ ()
  StripRel-not-con (SRApp _ _) _ ()
  StripRel-not-con (SRProj _ _) _ ()
  StripRel-not-con (SRCase _ _) _ ()
  StripRel-not-con SRLit _ ()
  StripRel-not-con (SRLet _ _) _ ()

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

  -- | Theorem 1.2: Full Big-Step Simulation Theorem for Pass 3 (`stripFieldsE` — MetaRocq `ERemoveParams` Analogue)!
  @0 StripRel-sim :
      ∀ {cm rm} {esig₁ esig₂ : ESignature}
    → (∀ f → StripRelMaybe cm rm (esig₁ f) (esig₂ f))
    → ∀ {t₁ t₂ v₁} → EvalE esig₁ t₁ v₁ → StripRel cm rm t₁ t₂
    → Σ[ v₂ ∈ ETerm mempty ] (EvalE esig₂ t₂ v₂ × StripRel cm rm v₁ v₂)
  StripRel-sim _ EvBox    SRBox          = EBox , (EvBox , SRBox)
  StripRel-sim _ EvCon    (SRCon rs)     = _ , (EvCon , SRCon rs)
  StripRel-sim _ EvRecCon (SRRecCon rs)  = _ , (EvRecCon , SRRecCon rs)
  StripRel-sim _ EvLam    (SRLam rb)     = _ , (EvLam , SRLam rb)
  StripRel-sim _ EvLit    SRLit          = _ , (EvLit , SRLit)
  StripRel-sim hs (EvDefSome {f = f} ef d) SRDef =
    let (b₂ , ef₂ , rb) = StripRelMaybe-just (hs f) ef
        (v₂ , ev₂ , rv) = StripRel-sim hs d rb
    in v₂ , (EvDefSome ef₂ ev₂ , rv)
  StripRel-sim hs (EvDefNone {f = f} ef) SRDef =
    EDef f , (EvDefNone (StripRelMaybe-nothing (hs f) ef) , SRDef)
  StripRel-sim hs (EvLet d) (SRLet ru rv) =
    let (v₂ , ev₂ , rr) = StripRel-sim hs d (StripRel-substETop ru rv)
    in v₂ , (EvLet ev₂ , rr)
  StripRel-sim hs (EvAppBox du) (SRApp ru _) with StripRel-sim hs du ru
  ... | (EBox , evu , SRBox) = EBox , (EvAppBox evu , SRBox)
  StripRel-sim hs (EvAppBeta du db) (SRApp ru rv) with StripRel-sim hs du ru
  ... | (ELam _ _ , evu , SRLam rb) =
    let (v₂ , ev₂ , rr) = StripRel-sim hs db (StripRel-substETop rv rb)
    in v₂ , (EvAppBeta evu ev₂ , rr)
  StripRel-sim hs (EvAppNeut du nb nl) (SRApp ru rv) with StripRel-sim hs du ru
  ... | (u₂' , evu , ru') =
    EApp u₂' _ , (EvAppNeut evu (StripRel-not-box ru' nb) (StripRel-not-lam ru' nl) , SRApp ru' rv)
  StripRel-sim hs (EvProjBox du) (SRProj _ ru) with StripRel-sim hs du ru
  ... | (EBox , evu , SRBox) = EBox , (EvProjBox evu , SRBox)
  StripRel-sim {rm = rm} hs (EvProjRec {rn = rn} {f = f} du lf df) (SRProj keep ru) with StripRel-sim hs du ru
  ... | (ERecCon _ _ , evu , SRRecCon {us' = fs'} rfs) =
    let (fld' , lf' , rfld) = StripRelList-lookupIdx rfs lf
        lfStrip = trans (remapProjIdx-correct (recMaskOf rm rn) f fs' keep) lf'
        (v₂ , ev₂ , rv) = StripRel-sim hs df rfld
    in v₂ , (EvProjRec evu lfStrip ev₂ , rv)
  StripRel-sim hs (EvProjNeut du nb nr) (SRProj keep ru) with StripRel-sim hs du ru
  ... | (u₂' , evu , ru') =
    EProj _ u₂' _ , (EvProjNeut evu (StripRel-not-box ru' nb) (StripRel-not-rec ru' nr) , SRProj keep ru')
  StripRel-sim hs (EvCaseBox du) (SRCase ru _) with StripRel-sim hs du ru
  ... | (EBox , evu , SRBox) = EBox , (EvCaseBox evu , SRBox)
  StripRel-sim {cm = cm} {rm = rm} {esig₂ = esig₂} hs (EvCaseBranch {d = d} {c = c} du lb ex db) (SRCase ru rbs) with StripRel-sim hs du ru
  ... | (ECon _ _ _ , evu , SRCon {us' = args'} rargs) with StripRelBrs-lookup rbs lb
  ...   | (EBBranch _ _ _ , lb₂ , SRBranch {r = rF} {b' = b'} u rb) =
    let m = conMaskOf cm d c
        (σ₂ , ex₂ , rσ) = StripRel-extESubstList rF (λ where _ (_ ⟨ () ⟩)) rargs ex
        (σ₀ , ex₀)      = extESubstList-boxMasked-exists rF m ESNil ESNil args' σ₂ ex₂
        (τ' , exStrip)  = extESubstList-filterByMask-exists rF m ESNil ESNil args' σ₂ ex₂
        eqBody          = trans (extESubstMask-correct rF m args' τ' σ₀ exStrip ex₀ b')
                                (isVarUsedE-irrel-all {σ₁ = σ₀} {σ₂ = σ₂} b' (extESubstList-boxMasked-agree rF m ESNil ESNil args' σ₀ σ₂ b' u (λ where _ (_ ⟨ () ⟩) _) ex₀ ex₂))
        (v₂ , ev₂ , rv) = StripRel-sim hs db (StripRel-subst rσ rb)
    in v₂ , (EvCaseBranch evu lb₂ exStrip (transport (λ t → EvalE esig₂ t v₂) (sym eqBody) ev₂) , rv)
  StripRel-sim hs (EvCaseAbsurd du lb) (SRCase ru rbs) with StripRel-sim hs du ru
  ... | (ECon _ _ _ , evu , SRCon _) with StripRelBrs-lookup rbs lb
  ...   | (EBAbsurd _ _ , lb₂ , SRAbsurd) = EBox , (EvCaseAbsurd evu lb₂ , SRBox)
  StripRel-sim hs (EvCaseNeut du nb nc) (SRCase ru rbs) with StripRel-sim hs du ru
  ... | (u₂' , evu , ru') =
    ECase _ u₂' _ , (EvCaseNeut evu (StripRel-not-box ru' nb) (StripRel-not-con ru' nc) , SRCase ru' rbs)

  -- | Corollary 1.3: Pass 3 (`stripFieldsE`) Preserves Exact Literal & Nullary-Constructor Outputs!
  @0 stripSigRelGo : ∀ {cm rm} (esig : ESignature)
                   → (∀ f {e} → esig f ≡ Just e → FieldsSafe cm rm e)
                   → (f : NameIn defScope) (m : Maybe (ETerm mempty)) → esig f ≡ m
                   → StripRelMaybe cm rm m (stripSigMaybe cm rm m)
  stripSigRelGo _ _   _ Nothing  _  = SRMNothing
  stripSigRelGo _ hfs f (Just e) eq = SRMJust (stripFieldsE-rel (hfs f eq))

  @0 stripFieldsE-preserves-lit :
      ∀ {cm rm} (esig : ESignature)
    → (∀ f {e} → esig f ≡ Just e → FieldsSafe cm rm e)
    → ∀ (t : ETerm mempty) (lit : Literal) → FieldsSafe cm rm t
    → EvalE esig t (ELit lit)
    → EvalE (λ f → stripSigMaybe cm rm (esig f)) (stripFieldsE cm rm t) (ELit lit)
  stripFieldsE-preserves-lit esig hfs t lit ft d with StripRel-sim (λ f → stripSigRelGo esig hfs f (esig f) refl) d (stripFieldsE-rel ft)
  ... | (ELit _ , ev₂ , SRLit) = ev₂

  @0 stripFieldsE-preserves-nullary :
      ∀ {cm rm} (esig : ESignature)
    → (∀ f {e} → esig f ≡ Just e → FieldsSafe cm rm e)
    → ∀ (t : ETerm mempty) (d : NameData) (c : NameDataCon d) → FieldsSafe cm rm t
    → EvalE esig t (ECon d c [])
    → EvalE (λ f → stripSigMaybe cm rm (esig f)) (stripFieldsE cm rm t) (ECon d c [])
  stripFieldsE-preserves-nullary {cm = cm} esig hfs t d c ft ev with StripRel-sim (λ f → stripSigRelGo esig hfs f (esig f) refl) ev (stripFieldsE-rel ft)
  ... | (ECon _ _ _ , ev₂ , SRCon SRNil) =
    transport (EvalE _ _) (cong (ECon d c) (filterByMask-nil (conMaskOf cm d c))) ev₂
    where
      @0 filterByMask-nil : (m : List Bool) → filterByMask {α = []} m [] ≡ []
      filterByMask-nil []          = refl
      filterByMask-nil (True ∷ _)  = refl
      filterByMask-nil (False ∷ _) = refl

---------------------------------------------------------------------------------------------------
     {- Part 2: Pass 2 Full Big-Step Simulation (`applyMasksE` + `stripLamMask` — `EArity`) -}
---------------------------------------------------------------------------------------------------

defMaskOf : List (List Bool) → NameIn defScope → List Bool
defMaskOf masks f = lookupMask (value (proj₂ f)) masks

-- | Safety invariant for `stripLamMask m e` (established by `computeRawMask` + `finalizeMask`):
--   every `False` bit in `m` strips an unused leading lambda binder (`isVarUsedE Zero b ≡ False`)!
data StripLamSafe : List Bool → ETerm α → Set where
  SLSNil   : ∀ {t : ETerm α} → StripLamSafe [] t
  SLSTrue  : ∀ {@0 y} {ms} {b : ETerm (α ▸ y)} → StripLamSafe ms b → StripLamSafe (True ∷ ms) (ELam y b)
  SLSFalse : ∀ {@0 y} {ms} {b : ETerm (α ▸ y)}
           → isVarUsedE Zero b ≡ False → StripLamSafe ms b → StripLamSafe (False ∷ ms) (ELam y b)

-- | Saturation invariant: argument list `args` has at least `length m` arguments!
data HasMaskLen {A : Set} : List Bool → List A → Set where
  HMLNil  : ∀ {xs} → HasMaskLen [] xs
  HMLCons : ∀ {b ms x xs} → HasMaskLen ms xs → HasMaskLen (b ∷ ms) (x ∷ xs)

-- | Pass 2 Simulation Relation (`SpecRel masks`):
--   Relates unspecialized `λ□` terms to arity-specialized `λ□` terms!
--   Crucially, `SpecDefApp` relates any saturated call `rebuildEApp (EDef f) args` to
--   `rebuildEApp (EDef f) (filterByMask (defMaskOf masks f) args')`!
data SpecRel     (masks : List (List Bool)) : ETerm α → ETerm α → Set
data SpecRelList (masks : List (List Bool)) : List (ETerm α) → List (ETerm α) → Set
data SpecRelBr   (masks : List (List Bool)) : EBranch α {d = d} c → EBranch α {d = d} c → Set
data SpecRelBrs  (masks : List (List Bool)) : EBranches α d cs → EBranches α d cs → Set

data SpecRel masks where
  SpBox    : SpecRel masks {α = α} EBox EBox
  SpVar    : ∀ {y} → SpecRel masks {α = α} (EVar y) (EVar y)
  SpDefApp : (f : NameIn defScope) {args args' : List (ETerm α)}
           → HasMaskLen (defMaskOf masks f) args
           → SpecRelList masks args args'
           → SpecRel masks (rebuildEApp (EDef f) args) (rebuildEApp (EDef f) (filterByMask (defMaskOf masks f) args'))
  SpCon    : ∀ {d c us us'} → SpecRelList masks {α = α} us us' → SpecRel masks (ECon d c us) (ECon d c us')
  SpRecCon : ∀ {rn us us'} → SpecRelList masks {α = α} us us' → SpecRel masks (ERecCon rn us) (ERecCon rn us')
  SpLam    : ∀ {@0 y} {b b' : ETerm (α ▸ y)} → SpecRel masks b b' → SpecRel masks (ELam y b) (ELam y b')
  SpApp    : ∀ {u u' v v'} → SpecRel masks {α = α} u u' → SpecRel masks v v' → SpecRel masks (EApp u v) (EApp u' v')
  SpProj   : ∀ {rn u u' f} → SpecRel masks {α = α} u u' → SpecRel masks (EProj rn u f) (EProj rn u' f)
  SpCase   : ∀ {d u u' bs bs'} → SpecRel masks {α = α} u u' → SpecRelBrs masks bs bs' → SpecRel masks (ECase d u bs) (ECase d u' bs')
  SpLit    : ∀ {lit} → SpecRel masks {α = α} (ELit lit) (ELit lit)
  SpLet    : ∀ {@0 y} {u u' : ETerm α} {v v' : ETerm (α ▸ y)} → SpecRel masks u u' → SpecRel masks v v' → SpecRel masks (ELet y u v) (ELet y u' v')

data SpecRelList masks where
  SpNil  : SpecRelList masks {α = α} [] []
  SpCons : ∀ {u u' us us'} → SpecRel masks {α = α} u u' → SpecRelList masks us us' → SpecRelList masks (u ∷ us) (u' ∷ us')

data SpecRelBr masks where
  SpBranch : ∀ {@0 d c rF} {rc : Singleton c} {r : Singleton rF} {b b' : ETerm (α ◂▸ rF)}
           → SpecRel masks b b' → SpecRelBr masks {d = d} (EBBranch rc r b) (EBBranch rc r b')
  SpAbsurd : ∀ {@0 d c} {rc : Singleton c} {r : Singleton (dataFieldScope c)}
           → SpecRelBr masks {α = α} {d = d} (EBAbsurd rc r) (EBAbsurd rc r)

data SpecRelBrs masks where
  SpBsNil  : SpecRelBrs masks {α = α} {d = d} EBsNil EBsNil
  SpBsCons : ∀ {@0 d c cs} {b b' : EBranch α c} {bs bs' : EBranches α d cs}
           → SpecRelBr masks b b' → SpecRelBrs masks bs bs' → SpecRelBrs masks (EBsCons b bs) (EBsCons b' bs')

-- | Pass 2 signature relation:
--   For every definition `f`, either both are `Nothing` (axiom), OR `esig₁ f = Just b₁` and
--   `esig₂ f = Just (stripLamMask (defMaskOf masks f) b₂)` with `StripLamSafe` and `SpecRel masks b₁ b₂`!
data SpecRelDef (masks : List (List Bool)) (f : NameIn defScope) : Maybe (ETerm mempty) → Maybe (ETerm mempty) → Set where
  SpDefNone : defMaskOf masks f ≡ [] → SpecRelDef masks f Nothing Nothing
  SpDefJust : ∀ {b₁ b₂ : ETerm mempty}
            → StripLamSafe (defMaskOf masks f) b₂
            → SpecRel masks b₁ b₂
            → SpecRelDef masks f (Just b₁) (Just (stripLamMask (defMaskOf masks f) b₂))

-- | Whole-term saturation precondition (`SatAt masks t`, established by `collectMinE` + `finalizeMask`):
--   every occurrence of `EDef f` is applied to at least `length (defMaskOf masks f)` arguments!
data SatAt     (masks : List (List Bool)) : ETerm α → Set
data SatAtApp  (masks : List (List Bool)) : ETerm α → Nat → Set
data SatAtList (masks : List (List Bool)) : List (ETerm α) → Set
data SatAtBr   (masks : List (List Bool)) : EBranch α {d = d} c → Set
data SatAtBrs  (masks : List (List Bool)) : EBranches α d cs → Set

@0 listLenNat : {A : Set} → List A → Nat
listLenNat []       = 0
listLenNat (_ ∷ xs) = suc (listLenNat xs)

data SatAtApp masks where
  SAAApp : ∀ {u v n} → SatAt masks {α = α} v → SatAtApp masks u (suc n) → SatAtApp masks (EApp u v) n
  SAADef : ∀ {f n} → listLenNat (defMaskOf masks f) ≤ℕ n → SatAtApp masks {α = α} (EDef f) n
  SAABox : ∀ {n} → SatAtApp masks {α = α} EBox n
  SAAVar : ∀ {y n} → SatAtApp masks {α = α} (EVar y) n
  SAACon : ∀ {d c us n} → SatAtList masks {α = α} us → SatAtApp masks (ECon d c us) n
  SAARec : ∀ {rn us n} → SatAtList masks {α = α} us → SatAtApp masks (ERecCon rn us) n
  SAALam : ∀ {@0 y} {b : ETerm (α ▸ y)} {n} → SatAt masks b → SatAtApp masks (ELam y b) n
  SAAProj : ∀ {rn u f n} → SatAt masks {α = α} u → SatAtApp masks (EProj rn u f) n
  SAACase : ∀ {d u bs n} → SatAt masks {α = α} u → SatAtBrs masks bs → SatAtApp masks (ECase d u bs) n
  SAALit : ∀ {lit n} → SatAtApp masks {α = α} (ELit lit) n
  SAALet : ∀ {@0 y} {u : ETerm α} {v : ETerm (α ▸ y)} {n} → SatAt masks u → SatAt masks v → SatAtApp masks (ELet y u v) n

data SatAt masks where
  SABox    : SatAt masks {α = α} EBox
  SAVar    : ∀ {y} → SatAt masks {α = α} (EVar y)
  SADef    : ∀ {f} → defMaskOf masks f ≡ [] → SatAt masks {α = α} (EDef f)
  SACon    : ∀ {d c us} → SatAtList masks {α = α} us → SatAt masks (ECon d c us)
  SARecCon : ∀ {rn us} → SatAtList masks {α = α} us → SatAt masks (ERecCon rn us)
  SALam    : ∀ {@0 y} {b : ETerm (α ▸ y)} → SatAt masks b → SatAt masks (ELam y b)
  SAApp    : ∀ {u v} → SatAt masks {α = α} v → SatAtApp masks u 1 → SatAt masks (EApp u v)
  SAProj   : ∀ {rn u f} → SatAt masks {α = α} u → SatAt masks (EProj rn u f)
  SACase   : ∀ {d u bs} → SatAt masks {α = α} u → SatAtBrs masks bs → SatAt masks (ECase d u bs)
  SALit    : ∀ {lit} → SatAt masks {α = α} (ELit lit)
  SALet    : ∀ {@0 y} {u : ETerm α} {v : ETerm (α ▸ y)} → SatAt masks u → SatAt masks v → SatAt masks (ELet y u v)

data SatAtList masks where
  SANil  : SatAtList masks {α = α} []
  SACons : ∀ {u us} → SatAt masks {α = α} u → SatAtList masks us → SatAtList masks (u ∷ us)

data SatAtBr masks where
  SABranch : ∀ {@0 d c rF} {rc : Singleton c} {r : Singleton rF} {b : ETerm (α ◂▸ rF)}
           → SatAt masks b → SatAtBr masks {d = d} (EBBranch rc r b)
  SAAbsurd : ∀ {@0 d c} {rc : Singleton c} {r : Singleton (dataFieldScope c)}
           → SatAtBr masks {α = α} {d = d} (EBAbsurd rc r)

data SatAtBrs masks where
  SABsNil  : SatAtBrs masks {α = α} {d = d} EBsNil
  SABsCons : ∀ {@0 d c cs} {b : EBranch α c} {bs : EBranches α d cs}
           → SatAtBr masks b → SatAtBrs masks bs → SatAtBrs masks (EBsCons b bs)

@0 specSigMaybe : List (List Bool) → NameIn defScope → Maybe (ETerm mempty) → Maybe (ETerm mempty)
specSigMaybe _     _ Nothing  = Nothing
specSigMaybe masks f (Just e) = Just (stripLamMask (defMaskOf masks f) (applyMasksE masks e))

@0 specSig : List (List Bool) → ESignature → ESignature
specSig masks esig f = specSigMaybe masks f (esig f)

opaque
  unfolding ScopeThings RScope rScopeLenIdx _≈ES_ extESubstKeep extESubstList

  -- Helper: `HasMaskLen` from `listLenNat m ≤ℕ listLenNat args`
  @0 hasMaskLen-from-≤ : ∀ {A : Set} (m : List Bool) (xs : List A) → listLenNat m ≤ℕ listLenNat xs → HasMaskLen m xs
  hasMaskLen-from-≤ []      _        _       = HMLNil
  hasMaskLen-from-≤ (_ ∷ _) []       ()
  hasMaskLen-from-≤ (_ ∷ m) (_ ∷ xs) (s≤s p) = HMLCons (hasMaskLen-from-≤ m xs p)

  -- Helper: `SpecRel` lifts over `rebuildEApp`
  @0 SpecRel-rebuild : ∀ {masks} {u u' : ETerm α} {args args' : List (ETerm α)}
                     → SpecRel masks u u' → SpecRelList masks args args'
                     → SpecRel masks (rebuildEApp u args) (rebuildEApp u' args')
  SpecRel-rebuild ru SpNil          = ru
  SpecRel-rebuild ru (SpCons ra rs) = SpecRel-rebuild (SpApp ru ra) rs

  -- | Theorem 2.1: `applyMasksE` produces a valid `SpecRel` refinement whenever `SatAt` holds!
  @0 applyMasksE-rel     : ∀ {masks} {t : ETerm α} → SatAt masks t → SpecRel masks t (applyMasksE masks t)
  @0 applyMasksApp-rel   : ∀ {masks} {hd : ETerm α} {args args' : List (ETerm α)}
                         → SatAtApp masks hd (listLenNat args) → SpecRelList masks args args'
                         → SpecRel masks (rebuildEApp hd args) (applyMasksApp masks hd args')
  @0 applyMasksEList-rel : ∀ {masks} {ts : List (ETerm α)} → SatAtList masks ts → SpecRelList masks ts (applyMasksEList masks ts)
  @0 applyMasksEBr-rel   : ∀ {masks} {b : EBranch α {d = d} c} → SatAtBr masks b → SpecRelBr masks b (applyMasksEBranch masks b)
  @0 applyMasksEBrs-rel  : ∀ {masks} {bs : EBranches α d cs} → SatAtBrs masks bs → SpecRelBrs masks bs (applyMasksEBranches masks bs)

  applyMasksApp-rel (SAAApp sv sh) rargs = applyMasksApp-rel sh (SpCons (applyMasksE-rel sv) rargs)
  applyMasksApp-rel {masks = masks} {args = args} (SAADef {f = f} le) rargs = SpDefApp f (hasMaskLen-from-≤ (defMaskOf masks f) args le) rargs
  applyMasksApp-rel SAABox rargs = SpecRel-rebuild SpBox rargs
  applyMasksApp-rel SAAVar rargs = SpecRel-rebuild SpVar rargs
  applyMasksApp-rel (SAACon ss) rargs = SpecRel-rebuild (SpCon (applyMasksEList-rel ss)) rargs
  applyMasksApp-rel (SAARec ss) rargs = SpecRel-rebuild (SpRecCon (applyMasksEList-rel ss)) rargs
  applyMasksApp-rel (SAALam sb) rargs = SpecRel-rebuild (SpLam (applyMasksE-rel sb)) rargs
  applyMasksApp-rel (SAAProj su) rargs = SpecRel-rebuild (SpProj (applyMasksE-rel su)) rargs
  applyMasksApp-rel (SAACase su sbs) rargs = SpecRel-rebuild (SpCase (applyMasksE-rel su) (applyMasksEBrs-rel sbs)) rargs
  applyMasksApp-rel SAALit rargs = SpecRel-rebuild SpLit rargs
  applyMasksApp-rel (SAALet su sv) rargs = SpecRel-rebuild (SpLet (applyMasksE-rel su) (applyMasksE-rel sv)) rargs

  applyMasksE-rel SABox              = SpBox
  applyMasksE-rel SAVar              = SpVar
  applyMasksE-rel (SADef {f = f} eq) =
    transport (SpecRel _ (EDef f)) (cong (λ m → rebuildEApp (EDef f) (filterByMask m [])) eq)
              (SpDefApp f (transport (λ m → HasMaskLen m []) (sym eq) HMLNil) SpNil)
  applyMasksE-rel (SACon ss)         = SpCon (applyMasksEList-rel ss)
  applyMasksE-rel (SARecCon ss)      = SpRecCon (applyMasksEList-rel ss)
  applyMasksE-rel (SALam sb)         = SpLam (applyMasksE-rel sb)
  applyMasksE-rel (SAApp sv sh)      = applyMasksApp-rel sh (SpCons (applyMasksE-rel sv) SpNil)
  applyMasksE-rel (SAProj su)        = SpProj (applyMasksE-rel su)
  applyMasksE-rel (SACase su sbs)    = SpCase (applyMasksE-rel su) (applyMasksEBrs-rel sbs)
  applyMasksE-rel SALit              = SpLit
  applyMasksE-rel (SALet su sv)      = SpLet (applyMasksE-rel su) (applyMasksE-rel sv)

  applyMasksEList-rel SANil          = SpNil
  applyMasksEList-rel (SACons s ss)  = SpCons (applyMasksE-rel s) (applyMasksEList-rel ss)

  applyMasksEBr-rel (SABranch sb)    = SpBranch (applyMasksE-rel sb)
  applyMasksEBr-rel SAAbsurd         = SpAbsurd

  applyMasksEBrs-rel SABsNil         = SpBsNil
  applyMasksEBrs-rel (SABsCons b bs) = SpBsCons (applyMasksEBr-rel b) (applyMasksEBrs-rel bs)

  -- Helpers: `rebuildEApp` commutes with `weakenETerm` and `substETerm`!
  @0 weakenETerm-rebuild : (p : α ⊆ β) (hd : ETerm α) (args : List (ETerm α))
                         → weakenETerm p (rebuildEApp hd args) ≡ rebuildEApp (weakenETerm p hd) (weakenETermList p args)
  weakenETerm-rebuild _ _ []       = refl
  weakenETerm-rebuild p h (a ∷ as) = weakenETerm-rebuild p (EApp h a) as

  @0 substETerm-rebuild : (σ : ESubst α β) (hd : ETerm α) (args : List (ETerm α))
                        → substETerm σ (rebuildEApp hd args) ≡ rebuildEApp (substETerm σ hd) (substETermList σ args)
  substETerm-rebuild _ _ []       = refl
  substETerm-rebuild σ h (a ∷ as) = substETerm-rebuild σ (EApp h a) as

  @0 hasMaskLen-weaken : (p : α ⊆ β) {m : List Bool} {args : List (ETerm α)} → HasMaskLen m args → HasMaskLen m (weakenETermList p args)
  hasMaskLen-weaken _ HMLNil      = HMLNil
  hasMaskLen-weaken p (HMLCons h) = HMLCons (hasMaskLen-weaken p h)

  @0 hasMaskLen-subst : (σ : ESubst α β) {m : List Bool} {args : List (ETerm α)} → HasMaskLen m args → HasMaskLen m (substETermList σ args)
  hasMaskLen-subst _ HMLNil      = HMLNil
  hasMaskLen-subst σ (HMLCons h) = HMLCons (hasMaskLen-subst σ h)

  -- | Lemma 2.2: Weakening & Substitution Closure of `SpecRel`!
  @0 SpecRel-weaken     : ∀ {masks} (p : α ⊆ β) {u u' : ETerm α} → SpecRel masks u u' → SpecRel masks (weakenETerm p u) (weakenETerm p u')
  @0 SpecRelList-weaken : ∀ {masks} (p : α ⊆ β) {us us' : List (ETerm α)} → SpecRelList masks us us' → SpecRelList masks (weakenETermList p us) (weakenETermList p us')
  @0 SpecRelBr-weaken   : ∀ {masks} (p : α ⊆ β) {b b' : EBranch α {d = d} c} → SpecRelBr masks b b' → SpecRelBr masks (weakenEBranch p b) (weakenEBranch p b')
  @0 SpecRelBrs-weaken  : ∀ {masks} (p : α ⊆ β) {bs bs' : EBranches α d cs} → SpecRelBrs masks bs bs' → SpecRelBrs masks (weakenEBranches p bs) (weakenEBranches p bs')

  SpecRel-weaken _ SpBox = SpBox
  SpecRel-weaken _ SpVar = SpVar
  SpecRel-weaken {masks = masks} p (SpDefApp f {args = args} {args' = args'} hml rargs) =
    transport (λ t → SpecRel masks t _) (sym (weakenETerm-rebuild p (EDef f) args))
      (transport (SpecRel masks _)
                 (sym (trans (weakenETerm-rebuild p (EDef f) (filterByMask (defMaskOf masks f) args'))
                             (cong (rebuildEApp (EDef f)) (weakenETermList-filterByMask p (defMaskOf masks f) args'))))
                 (SpDefApp f (hasMaskLen-weaken p hml) (SpecRelList-weaken p rargs)))
  SpecRel-weaken p (SpCon rs)      = SpCon (SpecRelList-weaken p rs)
  SpecRel-weaken p (SpRecCon rs)   = SpRecCon (SpecRelList-weaken p rs)
  SpecRel-weaken p (SpLam rb)      = SpLam (SpecRel-weaken (subBindKeep p) rb)
  SpecRel-weaken p (SpApp r1 r2)   = SpApp (SpecRel-weaken p r1) (SpecRel-weaken p r2)
  SpecRel-weaken p (SpProj ru)     = SpProj (SpecRel-weaken p ru)
  SpecRel-weaken p (SpCase ru rbs) = SpCase (SpecRel-weaken p ru) (SpecRelBrs-weaken p rbs)
  SpecRel-weaken _ SpLit           = SpLit
  SpecRel-weaken p (SpLet r1 r2)   = SpLet (SpecRel-weaken p r1) (SpecRel-weaken (subBindKeep p) r2)

  SpecRelList-weaken _ SpNil         = SpNil
  SpecRelList-weaken p (SpCons r rs) = SpCons (SpecRel-weaken p r) (SpecRelList-weaken p rs)

  SpecRelBr-weaken p (SpBranch {r = rF} rb) = SpBranch (SpecRel-weaken (subExtScopeKeep rF p) rb)
  SpecRelBr-weaken _ SpAbsurd               = SpAbsurd

  SpecRelBrs-weaken _ SpBsNil         = SpBsNil
  SpecRelBrs-weaken p (SpBsCons b bs) = SpBsCons (SpecRelBr-weaken p b) (SpecRelBrs-weaken p bs)

  @0 SpecRelSubst : List (List Bool) → ESubst α β → ESubst α β → Set
  SpecRelSubst {α = α} masks σ₁ σ₂ =
    ∀ (@0 z : Name) (k : z ∈ α) → SpecRel masks (lookupESubst σ₁ z k) (lookupESubst σ₂ z k)

  @0 specRelSubst-lift : ∀ {masks} {σ₁ σ₂ : ESubst α β}
                       → SpecRelSubst masks σ₁ σ₂
                       → SpecRelSubst masks (liftBindESubst {x = y} σ₁) (liftBindESubst {x = y} σ₂)
  specRelSubst-lift _ _ (Zero ⟨ IsZero refl ⟩) = SpVar
  specRelSubst-lift {y = y} {σ₁ = σ₁} {σ₂ = σ₂} h z (Suc n ⟨ IsSuc k ⟩) =
    transport (λ a → SpecRel _ a _)
              (sym (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₁) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
                          (lookupESubst-weaken (subBindDrop subRefl) σ₁ z (n ⟨ k ⟩))))
              (transport (SpecRel _ _)
                         (sym (trans (lookupESubst-cons-there (weakenESubst (subBindDrop subRefl) σ₂) (EVar (⟨ y ⟩ inHere)) z (n ⟨ k ⟩))
                                     (lookupESubst-weaken (subBindDrop subRefl) σ₂ z (n ⟨ k ⟩))))
                         (SpecRel-weaken (subBindDrop subRefl) (h z (n ⟨ k ⟩))))

  @0 specRelSubst-extKeep : ∀ {masks} (r : Singleton rβ) {σ₁ σ₂ : ESubst α β}
                          → SpecRelSubst masks σ₁ σ₂
                          → SpecRelSubst masks (extESubstKeep r σ₁) (extESubstKeep r σ₂)
  specRelSubst-extKeep ([] ⟨ refl ⟩) h = h
  specRelSubst-extKeep ((Erased y ∷ s) ⟨ refl ⟩) {σ₁ = σ₁} {σ₂ = σ₂} h =
    specRelSubst-extKeep (s ⟨ refl ⟩) (specRelSubst-lift {y = y} {σ₁ = σ₁} {σ₂ = σ₂} h)

  @0 SpecRel-subst     : ∀ {masks} {σ₁ σ₂ : ESubst α β} → SpecRelSubst masks σ₁ σ₂ → {u u' : ETerm α} → SpecRel masks u u' → SpecRel masks (substETerm σ₁ u) (substETerm σ₂ u')
  @0 SpecRelList-subst : ∀ {masks} {σ₁ σ₂ : ESubst α β} → SpecRelSubst masks σ₁ σ₂ → {us us' : List (ETerm α)} → SpecRelList masks us us' → SpecRelList masks (substETermList σ₁ us) (substETermList σ₂ us')
  @0 SpecRelBr-subst   : ∀ {masks} {σ₁ σ₂ : ESubst α β} → SpecRelSubst masks σ₁ σ₂ → {b b' : EBranch α {d = d} c} → SpecRelBr masks b b' → SpecRelBr masks (substEBranch σ₁ b) (substEBranch σ₂ b')
  @0 SpecRelBrs-subst  : ∀ {masks} {σ₁ σ₂ : ESubst α β} → SpecRelSubst masks σ₁ σ₂ → {bs bs' : EBranches α d cs} → SpecRelBrs masks bs bs' → SpecRelBrs masks (substEBranches σ₁ bs) (substEBranches σ₂ bs')

  SpecRel-subst _ SpBox = SpBox
  SpecRel-subst h (SpVar {y = ⟨ z ⟩ k}) = h z k
  SpecRel-subst {masks = masks} {σ₁ = σ₁} {σ₂ = σ₂} h (SpDefApp f {args = args} {args' = args'} hml rargs) =
    transport (λ t → SpecRel masks t _) (sym (substETerm-rebuild σ₁ (EDef f) args))
      (transport (SpecRel masks _)
                 (sym (trans (substETerm-rebuild σ₂ (EDef f) (filterByMask (defMaskOf masks f) args'))
                             (cong (rebuildEApp (EDef f)) (substETermList-filterByMask σ₂ (defMaskOf masks f) args'))))
                 (SpDefApp f (hasMaskLen-subst σ₁ hml) (SpecRelList-subst h rargs)))
  SpecRel-subst h (SpCon rs)      = SpCon (SpecRelList-subst h rs)
  SpecRel-subst h (SpRecCon rs)   = SpRecCon (SpecRelList-subst h rs)
  SpecRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (SpLam rb) = SpLam (SpecRel-subst (specRelSubst-lift {σ₁ = σ₁} {σ₂ = σ₂} h) rb)
  SpecRel-subst h (SpApp r1 r2)   = SpApp (SpecRel-subst h r1) (SpecRel-subst h r2)
  SpecRel-subst h (SpProj ru)     = SpProj (SpecRel-subst h ru)
  SpecRel-subst h (SpCase ru rbs) = SpCase (SpecRel-subst h ru) (SpecRelBrs-subst h rbs)
  SpecRel-subst _ SpLit           = SpLit
  SpecRel-subst {σ₁ = σ₁} {σ₂ = σ₂} h (SpLet r1 r2) = SpLet (SpecRel-subst h r1) (SpecRel-subst (specRelSubst-lift {σ₁ = σ₁} {σ₂ = σ₂} h) r2)

  SpecRelList-subst _ SpNil         = SpNil
  SpecRelList-subst h (SpCons r rs) = SpCons (SpecRel-subst h r) (SpecRelList-subst h rs)

  SpecRelBr-subst {σ₁ = σ₁} {σ₂ = σ₂} h (SpBranch {r = rF} rb) = SpBranch (SpecRel-subst (specRelSubst-extKeep rF {σ₁ = σ₁} {σ₂ = σ₂} h) rb)
  SpecRelBr-subst _ SpAbsurd = SpAbsurd

  SpecRelBrs-subst _ SpBsNil         = SpBsNil
  SpecRelBrs-subst h (SpBsCons b bs) = SpBsCons (SpecRelBr-subst h b) (SpecRelBrs-subst h bs)

  @0 SpecRel-substETop : ∀ {masks} {u u' : ETerm α} {b b' : ETerm (α ▸ x)}
                       → SpecRel masks u u' → SpecRel masks b b'
                       → SpecRel masks (substETop u b) (substETop u' b')
  SpecRel-substETop {x = x} {masks = masks} {u = u} {u' = u'} ru rb = SpecRel-subst subStep rb
    where
      @0 subStep : SpecRelSubst masks (ESCons {x = x} (ESWk subRefl) u) (ESCons {x = x} (ESWk subRefl) u')
      subStep _ (Zero ⟨ IsZero refl ⟩) = ru
      subStep z (Suc n ⟨ IsSuc k ⟩) =
        transport (λ a → SpecRel masks a (lookupESubst (ESCons {x = x} (ESWk subRefl) u') z (Suc n ⟨ IsSuc k ⟩)))
                  (sym (lookupESubst-cons-there (ESWk subRefl) u z (n ⟨ k ⟩)))
                  (transport (SpecRel masks (EVar (⟨ z ⟩ coerce subRefl (n ⟨ k ⟩))))
                             (sym (lookupESubst-cons-there (ESWk subRefl) u' z (n ⟨ k ⟩))) SpVar)

  -- Key `stripLamMask` commutation & preservation under substitution!
  @0 substETerm-stripLamMask :
      (m : List Bool) (σ : ESubst α β) (t : ETerm α)
    → StripLamSafe m t
    → substETerm σ (stripLamMask m t) ≡ stripLamMask m (substETerm σ t)
  substETerm-stripLamMask []           _ _ SLSNil            = refl
  substETerm-stripLamMask (True ∷ ms)  σ _ (SLSTrue sls)     =
    cong (ELam _) (substETerm-stripLamMask ms (liftBindESubst σ) _ sls)
  substETerm-stripLamMask (False ∷ ms) σ _ (SLSFalse {b = b} _ sls) =
    trans (substETerm-stripLamMask ms σ (substETop EBox b) (StripLamSafe-subst (ESCons (ESWk subRefl) EBox) sls))
          (cong (stripLamMask ms) (substETop-comm σ EBox b))
    where
      @0 StripLamSafe-subst : ∀ {@0 α β : Scope Name} {m' : List Bool} {t' : ETerm α} (σ' : ESubst α β)
                            → StripLamSafe m' t' → StripLamSafe m' (substETerm σ' t')
      StripLamSafe-subst _  SLSNil                 = SLSNil
      StripLamSafe-subst σ' (SLSTrue s)            = SLSTrue (StripLamSafe-subst (liftBindESubst σ') s)
      StripLamSafe-subst σ' (SLSFalse {b = b'} u s) =
        SLSFalse (isVarUsedE-liftBind-zero σ' b' u) (StripLamSafe-subst (liftBindESubst σ') s)

  @0 StripLamSafe-substTop : ∀ {m : List Bool} {b : ETerm (α ▸ x)} (a : ETerm α)
                           → StripLamSafe m b → StripLamSafe m (substETop a b)
  StripLamSafe-substTop _ SLSNil                 = SLSNil
  StripLamSafe-substTop a (SLSTrue s)            = SLSTrue (StripLamSafe-subst (liftBindESubst (ESCons (ESWk subRefl) a)) s)
    where
      @0 StripLamSafe-subst : ∀ {@0 α β : Scope Name} {m' : List Bool} {t' : ETerm α} (σ' : ESubst α β)
                            → StripLamSafe m' t' → StripLamSafe m' (substETerm σ' t')
      StripLamSafe-subst _  SLSNil                  = SLSNil
      StripLamSafe-subst σ' (SLSTrue s')            = SLSTrue (StripLamSafe-subst (liftBindESubst σ') s')
      StripLamSafe-subst σ' (SLSFalse {b = b'} u s') =
        SLSFalse (isVarUsedE-liftBind-zero σ' b' u) (StripLamSafe-subst (liftBindESubst σ') s')
  StripLamSafe-substTop a (SLSFalse {b = b'} u s) =
    SLSFalse (isVarUsedE-liftBind-zero (ESCons (ESWk subRefl) a) b' u) (StripLamSafe-subst (liftBindESubst (ESCons (ESWk subRefl) a)) s)
    where
      @0 StripLamSafe-subst : ∀ {@0 α β : Scope Name} {m' : List Bool} {t' : ETerm α} (σ' : ESubst α β)
                            → StripLamSafe m' t' → StripLamSafe m' (substETerm σ' t')
      StripLamSafe-subst _  SLSNil                  = SLSNil
      StripLamSafe-subst σ' (SLSTrue s')            = SLSTrue (StripLamSafe-subst (liftBindESubst σ') s')
      StripLamSafe-subst σ' (SLSFalse {b = b0} u0 s') =
        SLSFalse (isVarUsedE-liftBind-zero σ' b0 u0) (StripLamSafe-subst (liftBindESubst σ') s')

  -- Spine head-replacement lemmas preserving / strictly shrinking `evalESize`!
  @0 EvalE-rebuild-head-shrink :
      ∀ {esig : ESignature} {u₁ u₂ : ETerm mempty} (args : List (ETerm mempty)) {v : ETerm mempty}
    → (∀ {w} (d : EvalE esig u₁ w) → Σ[ d' ∈ EvalE esig u₂ w ] (suc (evalESize d') ≤ℕ evalESize d))
    → (d : EvalE esig (rebuildEApp u₁ args) v)
    → Σ[ d' ∈ EvalE esig (rebuildEApp u₂ args) v ] (suc (evalESize d') ≤ℕ evalESize d)
  EvalE-rebuild-head-shrink [] h d = h d
  EvalE-rebuild-head-shrink {esig = esig} {u₁ = u₁} {u₂ = u₂} (a ∷ args) h d =
    EvalE-rebuild-head-shrink args stepApp d
    where
      @0 stepApp : ∀ {w} (da : EvalE esig (EApp u₁ a) w) → Σ[ da' ∈ EvalE esig (EApp u₂ a) w ] (suc (evalESize da') ≤ℕ evalESize da)
      stepApp (EvAppBox du) =
        let (du' , sz) = h du
        in EvAppBox du' , s≤s sz
      stepApp (EvAppBeta du db) =
        let (du' , sz) = h du
        in EvAppBeta du' db , s≤s (≤ℕ-mono-+ sz ≤ℕ-refl)
      stepApp (EvAppNeut du nb nl) =
        let (du' , sz) = h du
        in EvAppNeut du' nb nl , s≤s sz

  @0 EvalE-rebuild-head-grow :
      ∀ {esig : ESignature} {u₁ u₂ : ETerm mempty} (args : List (ETerm mempty)) {v : ETerm mempty}
    → (∀ {w} → EvalE esig u₁ w → EvalE esig u₂ w)
    → EvalE esig (rebuildEApp u₁ args) v
    → EvalE esig (rebuildEApp u₂ args) v
  EvalE-rebuild-head-grow [] h d = h d
  EvalE-rebuild-head-grow {esig = esig} {u₁ = u₁} {u₂ = u₂} (a ∷ args) h d =
    EvalE-rebuild-head-grow args stepApp d
    where
      @0 stepApp : ∀ {w} → EvalE esig (EApp u₁ a) w → EvalE esig (EApp u₂ a) w
      stepApp (EvAppBox du)        = EvAppBox (h du)
      stepApp (EvAppBeta du db)    = EvAppBeta (h du) db
      stepApp (EvAppNeut du nb nl) = EvAppNeut (h du) nb nl

  @0 EvalE-rebuild-unfold-def :
      ∀ {esig : ESignature} {f : NameIn defScope} {body : ETerm mempty} (args : List (ETerm mempty)) {v}
    → esig f ≡ Just body
    → (d : EvalE esig (rebuildEApp (EDef f) args) v)
    → Σ[ d' ∈ EvalE esig (rebuildEApp body args) v ] (suc (evalESize d') ≤ℕ evalESize d)
  EvalE-rebuild-unfold-def {esig = esig} {f = f} {body = body} args ef d = EvalE-rebuild-head-shrink args unfoldOne d
    where
      @0 unfoldOne : ∀ {w} (df : EvalE esig (EDef f) w) → Σ[ df' ∈ EvalE esig body w ] (suc (evalESize df') ≤ℕ evalESize df)
      unfoldOne {w = w} (EvDefSome ef' db) =
        let eq = just-inj (trans (sym ef') ef)
        in transport (λ t → EvalE esig t w) eq db
           , s≤s (subst0 (_≤ℕ evalESize db) (sym (evalESize-transport eq db)) ≤ℕ-refl)
      unfoldOne (EvDefNone nb) = ⊥-elim (nothing-neq-just (trans (sym nb) ef))
        where
          @0 nothing-neq-just : ∀ {A : Set} {x : A} → Nothing ≡ Just x → ⊥
          nothing-neq-just ()

  @0 EvalE-rebuild-fold-def :
      ∀ {esig : ESignature} {f : NameIn defScope} {body : ETerm mempty} (args : List (ETerm mempty)) {v}
    → esig f ≡ Just body
    → EvalE esig (rebuildEApp body args) v
    → EvalE esig (rebuildEApp (EDef f) args) v
  EvalE-rebuild-fold-def args ef d = EvalE-rebuild-head-grow args (EvDefSome ef) d

  @0 EvalE-rebuild-beta-shrink :
      ∀ {esig : ESignature} {@0 y} {b : ETerm (mempty ▸ y)} {a : ETerm mempty} (args : List (ETerm mempty)) {v}
    → (d : EvalE esig (rebuildEApp (ELam y b) (a ∷ args)) v)
    → Σ[ d' ∈ EvalE esig (rebuildEApp (substETop a b) args) v ] (suc (evalESize d') ≤ℕ evalESize d)
  EvalE-rebuild-beta-shrink {esig = esig} {y = y} {b = b} {a = a} args d = EvalE-rebuild-head-shrink args betaOne d
    where
      @0 betaOne : ∀ {w} (da : EvalE esig (EApp (ELam y b) a) w) → Σ[ da' ∈ EvalE esig (substETop a b) w ] (suc (evalESize da') ≤ℕ evalESize da)
      betaOne (EvAppBox ())
      betaOne (EvAppBeta EvLam db)   = db , s≤s (≤ℕ-step ≤ℕ-refl)
      betaOne (EvAppNeut EvLam _ nl) = ⊥-elim (nl refl)

  @0 EvalE-rebuild-beta-grow :
      ∀ {esig : ESignature} {@0 y} {b : ETerm (mempty ▸ y)} {a : ETerm mempty} (args : List (ETerm mempty)) {v : ETerm mempty}
    → EvalE esig (rebuildEApp (substETop a b) args) v
    → EvalE esig (rebuildEApp (ELam y b) (a ∷ args)) v
  EvalE-rebuild-beta-grow args d = EvalE-rebuild-head-grow args (EvAppBeta EvLam) d

  -- Head-preservation inversion for `SpecRel` (note: `rebuildEApp (EDef f) args` is NEVER `EBox`, `ELam`, `ERecCon`, `ECon`, or `ELit`!)
  @0 isNonDefHead : ETerm α → Bool
  isNonDefHead (EDef _)   = False
  isNonDefHead (EApp _ _) = False
  isNonDefHead _          = True

  @0 rebuildEApp-nonDef-false : (hd : ETerm α) (args : List (ETerm α))
                              → isNonDefHead hd ≡ False → isNonDefHead (rebuildEApp hd args) ≡ False
  rebuildEApp-nonDef-false _  []       eq = eq
  rebuildEApp-nonDef-false hd (a ∷ as) _  = rebuildEApp-nonDef-false (EApp hd a) as refl

  @0 false-neq-true : False ≡ True → ⊥
  false-neq-true ()

  @0 rebuild-def-neq : (f : NameIn defScope) (args : List (ETerm α)) {v : ETerm α}
                     → isNonDefHead v ≡ True → rebuildEApp (EDef f) args ≡ v → ⊥
  rebuild-def-neq f args hv eq =
    false-neq-true (trans (sym (rebuildEApp-nonDef-false (EDef f) args refl)) (trans (cong isNonDefHead eq) hv))

  -- Generalized equality-indexed inversions so Agda never gets stuck on `rebuildEApp`!
  @0 SpecRel-eq-lam-r : ∀ {masks} {u w : ETerm α} {@0 y} {b₂ : ETerm (α ▸ y)}
                      → SpecRel masks u w → w ≡ ELam y b₂
                      → Σ[ b₁ ∈ ETerm (α ▸ y) ] (u ≡ ELam y b₁ × SpecRel masks b₁ b₂)
  SpecRel-eq-lam-r (SpLam rb) refl = _ , (refl , rb)
  SpecRel-eq-lam-r {masks = masks} (SpDefApp f {args' = args'} _ _) eq = ⊥-elim (rebuild-def-neq f (filterByMask (defMaskOf masks f) args') refl eq)
  SpecRel-eq-lam-r SpBox ()
  SpecRel-eq-lam-r SpVar ()
  SpecRel-eq-lam-r (SpCon _) ()
  SpecRel-eq-lam-r (SpRecCon _) ()
  SpecRel-eq-lam-r (SpApp _ _) ()
  SpecRel-eq-lam-r (SpProj _) ()
  SpecRel-eq-lam-r (SpCase _ _) ()
  SpecRel-eq-lam-r SpLit ()
  SpecRel-eq-lam-r (SpLet _ _) ()

  @0 SpecRel-eq-box-l : ∀ {masks} {u w : ETerm α} → SpecRel masks u w → u ≡ EBox → w ≡ EBox
  SpecRel-eq-box-l SpBox refl = refl
  SpecRel-eq-box-l (SpDefApp f {args = args} _ _) eq = ⊥-elim (rebuild-def-neq f args refl eq)
  SpecRel-eq-box-l SpVar ()
  SpecRel-eq-box-l (SpCon _) ()
  SpecRel-eq-box-l (SpRecCon _) ()
  SpecRel-eq-box-l (SpLam _) ()
  SpecRel-eq-box-l (SpApp _ _) ()
  SpecRel-eq-box-l (SpProj _) ()
  SpecRel-eq-box-l (SpCase _ _) ()
  SpecRel-eq-box-l SpLit ()
  SpecRel-eq-box-l (SpLet _ _) ()

  @0 SpecRel-eq-lit-l : ∀ {masks} {u w : ETerm α} {lit} → SpecRel masks u w → u ≡ ELit lit → w ≡ ELit lit
  SpecRel-eq-lit-l SpLit refl = refl
  SpecRel-eq-lit-l (SpDefApp f {args = args} _ _) eq = ⊥-elim (rebuild-def-neq f args refl eq)
  SpecRel-eq-lit-l SpBox ()
  SpecRel-eq-lit-l SpVar ()
  SpecRel-eq-lit-l (SpCon _) ()
  SpecRel-eq-lit-l (SpRecCon _) ()
  SpecRel-eq-lit-l (SpLam _) ()
  SpecRel-eq-lit-l (SpApp _ _) ()
  SpecRel-eq-lit-l (SpProj _) ()
  SpecRel-eq-lit-l (SpCase _ _) ()
  SpecRel-eq-lit-l (SpLet _ _) ()

  @0 SpecRel-eq-lam-l : ∀ {masks} {u w : ETerm α} {@0 y} {b₁ : ETerm (α ▸ y)}
                      → SpecRel masks u w → u ≡ ELam y b₁
                      → Σ[ b₂ ∈ ETerm (α ▸ y) ] (w ≡ ELam y b₂ × SpecRel masks b₁ b₂)
  SpecRel-eq-lam-l (SpLam rb) refl = _ , (refl , rb)
  SpecRel-eq-lam-l (SpDefApp f {args = args} _ _) eq = ⊥-elim (rebuild-def-neq f args refl eq)
  SpecRel-eq-lam-l SpBox ()
  SpecRel-eq-lam-l SpVar ()
  SpecRel-eq-lam-l (SpCon _) ()
  SpecRel-eq-lam-l (SpRecCon _) ()
  SpecRel-eq-lam-l (SpApp _ _) ()
  SpecRel-eq-lam-l (SpProj _) ()
  SpecRel-eq-lam-l (SpCase _ _) ()
  SpecRel-eq-lam-l SpLit ()
  SpecRel-eq-lam-l (SpLet _ _) ()

  @0 SpecRel-eq-rec-l : ∀ {masks} {u w : ETerm α} {rn fs₁}
                      → SpecRel masks u w → u ≡ ERecCon rn fs₁
                      → Σ[ fs₂ ∈ List (ETerm α) ] (w ≡ ERecCon rn fs₂ × SpecRelList masks fs₁ fs₂)
  SpecRel-eq-rec-l (SpRecCon rs) refl = _ , (refl , rs)
  SpecRel-eq-rec-l (SpDefApp f {args = args} _ _) eq = ⊥-elim (rebuild-def-neq f args refl eq)
  SpecRel-eq-rec-l SpBox ()
  SpecRel-eq-rec-l SpVar ()
  SpecRel-eq-rec-l (SpCon _) ()
  SpecRel-eq-rec-l (SpLam _) ()
  SpecRel-eq-rec-l (SpApp _ _) ()
  SpecRel-eq-rec-l (SpProj _) ()
  SpecRel-eq-rec-l (SpCase _ _) ()
  SpecRel-eq-rec-l SpLit ()
  SpecRel-eq-rec-l (SpLet _ _) ()

  @0 SpecRel-eq-con-l : ∀ {masks} {u w : ETerm α} {d c us₁}
                      → SpecRel masks u w → u ≡ ECon d c us₁
                      → Σ[ us₂ ∈ List (ETerm α) ] (w ≡ ECon d c us₂ × SpecRelList masks us₁ us₂)
  SpecRel-eq-con-l (SpCon rs) refl = _ , (refl , rs)
  SpecRel-eq-con-l (SpDefApp f {args = args} _ _) eq = ⊥-elim (rebuild-def-neq f args refl eq)
  SpecRel-eq-con-l SpBox ()
  SpecRel-eq-con-l SpVar ()
  SpecRel-eq-con-l (SpRecCon _) ()
  SpecRel-eq-con-l (SpLam _) ()
  SpecRel-eq-con-l (SpApp _ _) ()
  SpecRel-eq-con-l (SpProj _) ()
  SpecRel-eq-con-l (SpCase _ _) ()
  SpecRel-eq-con-l SpLit ()
  SpecRel-eq-con-l (SpLet _ _) ()

  @0 SpecRel-not-box-r : ∀ {masks} {u w : ETerm α} → SpecRel masks u w → (u ≡ EBox → ⊥) → w ≡ EBox → ⊥
  SpecRel-not-box-r SpBox nb _ = nb refl
  SpecRel-not-box-r {masks = masks} (SpDefApp f {args' = args'} _ _) _ eq = rebuild-def-neq f (filterByMask (defMaskOf masks f) args') refl eq
  SpecRel-not-box-r SpVar _ ()
  SpecRel-not-box-r (SpCon _) _ ()
  SpecRel-not-box-r (SpRecCon _) _ ()
  SpecRel-not-box-r (SpLam _) _ ()
  SpecRel-not-box-r (SpApp _ _) _ ()
  SpecRel-not-box-r (SpProj _) _ ()
  SpecRel-not-box-r (SpCase _ _) _ ()
  SpecRel-not-box-r SpLit _ ()
  SpecRel-not-box-r (SpLet _ _) _ ()

  @0 SpecRel-not-lam-r : ∀ {masks} {u w : ETerm α} {@0 y} {b : ETerm (α ▸ y)}
                       → SpecRel masks u w → (∀ {@0 y' b'} → u ≡ ELam y' b' → ⊥) → w ≡ ELam y b → ⊥
  SpecRel-not-lam-r (SpLam _) nl _ = nl refl
  SpecRel-not-lam-r {masks = masks} (SpDefApp f {args' = args'} _ _) _ eq = rebuild-def-neq f (filterByMask (defMaskOf masks f) args') refl eq
  SpecRel-not-lam-r SpBox _ ()
  SpecRel-not-lam-r SpVar _ ()
  SpecRel-not-lam-r (SpCon _) _ ()
  SpecRel-not-lam-r (SpRecCon _) _ ()
  SpecRel-not-lam-r (SpApp _ _) _ ()
  SpecRel-not-lam-r (SpProj _) _ ()
  SpecRel-not-lam-r (SpCase _ _) _ ()
  SpecRel-not-lam-r SpLit _ ()
  SpecRel-not-lam-r (SpLet _ _) _ ()

  @0 SpecRel-not-rec-r : ∀ {masks} {u w : ETerm α} {rn fs}
                       → SpecRel masks u w → (∀ {rn' fs'} → u ≡ ERecCon rn' fs' → ⊥) → w ≡ ERecCon rn fs → ⊥
  SpecRel-not-rec-r (SpRecCon _) nr _ = nr refl
  SpecRel-not-rec-r {masks = masks} (SpDefApp f {args' = args'} _ _) _ eq = rebuild-def-neq f (filterByMask (defMaskOf masks f) args') refl eq
  SpecRel-not-rec-r SpBox _ ()
  SpecRel-not-rec-r SpVar _ ()
  SpecRel-not-rec-r (SpCon _) _ ()
  SpecRel-not-rec-r (SpLam _) _ ()
  SpecRel-not-rec-r (SpApp _ _) _ ()
  SpecRel-not-rec-r (SpProj _) _ ()
  SpecRel-not-rec-r (SpCase _ _) _ ()
  SpecRel-not-rec-r SpLit _ ()
  SpecRel-not-rec-r (SpLet _ _) _ ()

  @0 SpecRel-not-con-r : ∀ {masks} {u w : ETerm α} {d c us}
                       → SpecRel masks u w → (∀ {d' c' us'} → u ≡ ECon d' c' us' → ⊥) → w ≡ ECon d c us → ⊥
  SpecRel-not-con-r (SpCon _) nc _ = nc refl
  SpecRel-not-con-r {masks = masks} (SpDefApp f {args' = args'} _ _) _ eq = rebuild-def-neq f (filterByMask (defMaskOf masks f) args') refl eq
  SpecRel-not-con-r SpBox _ ()
  SpecRel-not-con-r SpVar _ ()
  SpecRel-not-con-r (SpRecCon _) _ ()
  SpecRel-not-con-r (SpLam _) _ ()
  SpecRel-not-con-r (SpApp _ _) _ ()
  SpecRel-not-con-r (SpProj _) _ ()
  SpecRel-not-con-r (SpCase _ _) _ ()
  SpecRel-not-con-r SpLit _ ()
  SpecRel-not-con-r (SpLet _ _) _ ()

  @0 SpecRelList-lookupIdx : ∀ {masks} {us us' : List (ETerm α)} {f : Index} {fld : ETerm α}
                           → SpecRelList masks us us' → lookupEListIdx us f ≡ Just fld
                           → Σ[ fld' ∈ ETerm α ] (lookupEListIdx us' f ≡ Just fld' × SpecRel masks fld fld')
  SpecRelList-lookupIdx SpNil ()
  SpecRelList-lookupIdx {f = Zero}  (SpCons ru _) refl = _ , (refl , ru)
  SpecRelList-lookupIdx {f = Suc _} (SpCons _ rs) eq   = SpecRelList-lookupIdx rs eq

  @0 SpecRelBrs-lookup : ∀ {masks} {c} {bs bs' : EBranches α d cs} {br : EBranch α c}
                       → SpecRelBrs masks bs bs' → lookupEBranch c bs ≡ Just br
                       → Σ[ br' ∈ EBranch α c ] (lookupEBranch c bs' ≡ Just br' × SpecRelBr masks br br')
  SpecRelBrs-lookup SpBsNil ()
  SpecRelBrs-lookup {c = c} (SpBsCons (SpBranch {rc = sing c'} rb) rbs) eq with decNamesInR c c'
  ... | (True  ⟨ refl ⟩) with just-inj eq
  ...   | refl = _ , (refl , SpBranch rb)
  SpecRelBrs-lookup {c = c} (SpBsCons (SpBranch {rc = sing c'} _) rbs) eq | (False ⟨ _ ⟩) = SpecRelBrs-lookup rbs eq
  SpecRelBrs-lookup {c = c} (SpBsCons (SpAbsurd {rc = sing c'}) rbs) eq with decNamesInR c c'
  ... | (True  ⟨ refl ⟩) with just-inj eq
  ...   | refl = _ , (refl , SpAbsurd)
  SpecRelBrs-lookup {c = c} (SpBsCons (SpAbsurd {rc = sing c'}) rbs) eq | (False ⟨ _ ⟩) = SpecRelBrs-lookup rbs eq

  @0 SpecRel-extESubstList :
      ∀ {masks} (r : Singleton rβ) {σ₁ σ₂ : ESubst α mempty} {args args' : List (ETerm mempty)} {σ₁' : ESubst (α ◂▸ rβ) mempty}
    → SpecRelSubst masks σ₁ σ₂ → SpecRelList masks args args' → extESubstList r σ₁ args ≡ Just σ₁'
    → Σ[ σ₂' ∈ ESubst (α ◂▸ rβ) mempty ] (extESubstList r σ₂ args' ≡ Just σ₂' × SpecRelSubst masks σ₁' σ₂')
  SpecRel-extESubstList ([] ⟨ refl ⟩) h SpNil eq with just-inj eq
  ... | refl = _ , (refl , h)
  SpecRel-extESubstList ([] ⟨ refl ⟩) _ (SpCons _ _) ()
  SpecRel-extESubstList ((Erased _ ∷ _) ⟨ refl ⟩) _ SpNil ()
  SpecRel-extESubstList {masks = masks} ((Erased y ∷ s) ⟨ refl ⟩) {σ₁ = σ₁} {σ₂ = σ₂} h (SpCons {u = u} {u' = u'} ru rs) eq =
    SpecRel-extESubstList (s ⟨ refl ⟩) agree rs eq
    where
      @0 agree : SpecRelSubst masks (ESCons {x = y} σ₁ u) (ESCons {x = y} σ₂ u')
      agree _ (Zero ⟨ IsZero refl ⟩) = ru
      agree z (Suc n ⟨ IsSuc k ⟩) =
        transport (λ a → SpecRel masks a _) (sym (lookupESubst-cons-there σ₁ u z (n ⟨ k ⟩)))
                  (transport (SpecRel masks _) (sym (lookupESubst-cons-there σ₂ u' z (n ⟨ k ⟩))) (h z (n ⟨ k ⟩)))

  -- Clean direct axiom spine helper:
  @0 EvalE-neutral-spine :
      ∀ {masks} {esig₁ esig₂ : ESignature} (h₁ h₂ : ETerm mempty)
    → EvalE esig₁ h₁ h₁ → EvalE esig₂ h₂ h₂
    → (h₁ ≡ EBox → ⊥) → (∀ {@0 y b} → h₁ ≡ ELam y b → ⊥)
    → SpecRel masks h₁ h₂
    → ∀ {as₁ as₂ : List (ETerm mempty)} {v₁} → SpecRelList masks as₁ as₂
    → EvalE esig₁ (rebuildEApp h₁ as₁) v₁
    → Σ[ v₂ ∈ ETerm mempty ] (EvalE esig₂ (rebuildEApp h₂ as₂) v₂ × SpecRel masks v₁ v₂)
  EvalE-neutral-spine _ h₂ ev1 ev2 _ _ rh SpNil d with EvalE-det ev1 d
  ... | refl = h₂ , (ev2 , rh)
  EvalE-neutral-spine h₁ h₂ ev1 ev2 nb nl rh (SpCons {u = a₁} {u' = a₂} ra rs) d =
    EvalE-neutral-spine (EApp h₁ a₁) (EApp h₂ a₂)
      (EvAppNeut ev1 nb nl)
      (EvAppNeut ev2 (SpecRel-not-box-r rh nb) (SpecRel-not-lam-r rh nl))
      (λ ()) (λ ()) (SpApp rh ra) rs d

  -- Peeling `stripLamMask m b₂` against `rebuildEApp b₁ args` (size-preserving/shrinking on `EvalE`!)
  @0 SpecRel-peel-mask :
      ∀ {masks} {esig₁ esig₂ : ESignature}
        (m : List Bool) (b₁ b₂ : ETerm mempty) (args args' : List (ETerm mempty)) {v₁}
    → StripLamSafe m b₂ → SpecRel masks b₁ b₂
    → HasMaskLen m args → SpecRelList masks args args'
    → (d : EvalE esig₁ (rebuildEApp b₁ args) v₁)
    → Σ[ b₁' ∈ ETerm mempty ] Σ[ b₂' ∈ ETerm mempty ] Σ[ rem₁ ∈ List (ETerm mempty) ] Σ[ rem₂ ∈ List (ETerm mempty) ]
        (SpecRel masks (rebuildEApp b₁' rem₁) (rebuildEApp b₂' rem₂)
         × ((Σ[ d' ∈ EvalE esig₁ (rebuildEApp b₁' rem₁) v₁ ] (evalESize d' ≤ℕ evalESize d))
            × (∀ {v₂} → EvalE esig₂ (rebuildEApp b₂' rem₂) v₂
                      → EvalE esig₂ (rebuildEApp (stripLamMask m b₂) (filterByMask m args')) v₂)))
  SpecRel-peel-mask [] b₁ b₂ args args' SLSNil rb HMLNil rargs d =
    b₁ , (b₂ , (args , (args' , (SpecRel-rebuild rb rargs , ((d , ≤ℕ-refl) , (λ ev → ev))))))
  SpecRel-peel-mask {esig₁ = esig₁} {esig₂ = esig₂} (True ∷ ms) b₁ (ELam y b₂) (a₁ ∷ rest₁) (a₂ ∷ rest₂) {v₁ = v₁} (SLSTrue sls) rb (HMLCons hml) (SpCons ra rrest) d =
    let (b₁0 , eq1 , rb0) = SpecRel-eq-lam-r rb refl
        eqApp = cong (λ t → rebuildEApp t (a₁ ∷ rest₁)) eq1
        dLam = transport (λ t → EvalE esig₁ t v₁) eqApp d
        (dBeta , szBeta) = EvalE-rebuild-beta-shrink rest₁ dLam
        (bf1 , bf2 , rem1 , rem2 , rfin , ((dfin , szfin) , liftEv)) =
          SpecRel-peel-mask ms (substETop a₁ b₁0) (substETop a₂ b₂) rest₁ rest₂
            (StripLamSafe-substTop a₂ sls) (SpecRel-substETop ra rb0) hml rrest dBeta
        szTot : evalESize dfin ≤ℕ evalESize d
        szTot = ≤ℕ-trans szfin (≤ℕ-step-inv (subst0 (suc (evalESize dBeta) ≤ℕ_) (evalESize-transport eqApp d) szBeta))
    in bf1 , (bf2 , (rem1 , (rem2 , (rfin , ((dfin , szTot) , (λ ev →
         EvalE-rebuild-beta-grow (filterByMask ms rest₂)
           (transport (λ t → EvalE esig₂ (rebuildEApp t (filterByMask ms rest₂)) _)
                      (sym (substETerm-stripLamMask ms (ESCons (ESWk subRefl) a₂) b₂ sls))
                      (liftEv ev))))))))
  SpecRel-peel-mask {esig₁ = esig₁} {esig₂ = esig₂} (False ∷ ms) b₁ (ELam y b₂) (a₁ ∷ rest₁) (a₂ ∷ rest₂) {v₁ = v₁} (SLSFalse unused sls) rb (HMLCons hml) (SpCons ra rrest) d =
    let (b₁0 , eq1 , rb0) = SpecRel-eq-lam-r rb refl
        eqApp = cong (λ t → rebuildEApp t (a₁ ∷ rest₁)) eq1
        dLam = transport (λ t → EvalE esig₁ t v₁) eqApp d
        (dBeta , szBeta) = EvalE-rebuild-beta-shrink rest₁ dLam
        (bf1 , bf2 , rem1 , rem2 , rfin , ((dfin , szfin) , liftEv)) =
          SpecRel-peel-mask ms (substETop a₁ b₁0) (substETop a₂ b₂) rest₁ rest₂
            (StripLamSafe-substTop a₂ sls) (SpecRel-substETop ra rb0) hml rrest dBeta
        szTot : evalESize dfin ≤ℕ evalESize d
        szTot = ≤ℕ-trans szfin (≤ℕ-step-inv (subst0 (suc (evalESize dBeta) ≤ℕ_) (evalESize-transport eqApp d) szBeta))
    in bf1 , (bf2 , (rem1 , (rem2 , (rfin , ((dfin , szTot) , (λ ev →
         transport (λ t → EvalE esig₂ (rebuildEApp (stripLamMask ms t) (filterByMask ms rest₂)) _)
                   (deadLet-substETop a₂ EBox b₂ unused)
                   (liftEv ev)))))))

  -- | Theorem 2.2: Full Big-Step Simulation Theorem for Pass 2 (`applyMasksE` + `stripLamMask` — MetaRocq `EArity` Analogue)!
  @0 SpecRel-sim-n :
      ∀ {masks} {esig₁ esig₂ : ESignature}
    → (∀ f → SpecRelDef masks f (esig₁ f) (esig₂ f))
    → (n : Nat) → ∀ {t₁ t₂ v₁} → SpecRel masks t₁ t₂ → (d : EvalE esig₁ t₁ v₁) → evalESize d ≤ℕ n
    → Σ[ v₂ ∈ ETerm mempty ] (EvalE esig₂ t₂ v₂ × SpecRel masks v₁ v₂)
  SpecRel-sim-n _ 0       _ d sz = ⊥-elim (evalESize-nonzero d sz)
  SpecRel-sim-n _ (suc _) SpBox         EvBox    _ = EBox , (EvBox , SpBox)
  SpecRel-sim-n _ (suc _) (SpVar {y = ⟨ _ ⟩ (_ ⟨ () ⟩)}) _ _
  SpecRel-sim-n _ (suc _) (SpCon rs)    EvCon    _ = _ , (EvCon , SpCon rs)
  SpecRel-sim-n _ (suc _) (SpRecCon rs) EvRecCon _ = _ , (EvRecCon , SpRecCon rs)
  SpecRel-sim-n _ (suc _) (SpLam rb)    EvLam    _ = _ , (EvLam , SpLam rb)
  SpecRel-sim-n _ (suc _) SpLit         EvLit    _ = _ , (EvLit , SpLit)

  -- Saturated `EDef f` spine (`SpDefApp`)!
  SpecRel-sim-n {masks = masks} {esig₁ = esig₁} {esig₂ = esig₂} hs (suc n) {v₁ = v₁} (SpDefApp f {args = args} {args' = args'} hml rargs) d sz =
    spDefGo (esig₁ f) (esig₂ f) refl refl (hs f)
    where
      @0 spDefGo : (m₁ m₂ : Maybe (ETerm [])) → esig₁ f ≡ m₁ → esig₂ f ≡ m₂
                 → SpecRelDef masks f m₁ m₂
                 → Σ[ v₂ ∈ ETerm [] ] (EvalE esig₂ (rebuildEApp (EDef f) (filterByMask (defMaskOf masks f) args')) v₂ × SpecRel masks v₁ v₂)
      spDefGo Nothing Nothing ef1 ef2 (SpDefNone eqNil) =
        transport (λ m → Σ[ v₂ ∈ ETerm [] ] (EvalE esig₂ (rebuildEApp (EDef f) (filterByMask m args')) v₂ × SpecRel masks v₁ v₂))
                  (sym eqNil)
                  (EvalE-neutral-spine (EDef f) (EDef f) (EvDefNone ef1) (EvDefNone ef2) (λ ()) (λ ())
                    (transport (λ m → SpecRel masks {α = []} (EDef f) (rebuildEApp (EDef f) (filterByMask {α = []} m []))) eqNil
                      (SpDefApp f (transport (λ m → HasMaskLen {A = ETerm []} m []) (sym eqNil) HMLNil) SpNil))
                    rargs d)
      spDefGo (Just b₁) (Just _) ef1 ef2 (SpDefJust {b₂ = b₂} sls rb) =
        let (dBody , szBody) = EvalE-rebuild-unfold-def args ef1 d
            (bf1 , bf2 , rem1 , rem2 , rfin , ((dfin , szfin) , liftEv)) =
              SpecRel-peel-mask (defMaskOf masks f) b₁ b₂ args args' sls rb hml rargs dBody
            szRec : evalESize dfin ≤ℕ n
            szRec = s≤s-inv (≤ℕ-trans (s≤s szfin) (≤ℕ-trans szBody sz))
            (v₂ , ev₂ , rv) = SpecRel-sim-n hs n rfin dfin szRec
        in v₂ , (EvalE-rebuild-fold-def (filterByMask (defMaskOf masks f) args') ef2 (liftEv ev₂) , rv)

  -- Standard congruences (`ELet`, `EApp`, `EProj`, `ECase`):
  SpecRel-sim-n hs (suc n) (SpLet ru rv) (EvLet d) (s≤s sz) =
    let (v₂ , ev₂ , rr) = SpecRel-sim-n hs n (SpecRel-substETop ru rv) d sz
    in v₂ , (EvLet ev₂ , rr)
  SpecRel-sim-n hs (suc n) (SpApp ru _) (EvAppBox du) (s≤s sz) with SpecRel-sim-n hs n ru du sz
  ... | (u₂ , evu , ru') =
    let eqBox = SpecRel-eq-box-l ru' refl
    in EBox , (EvAppBox (transport (EvalE _ _) eqBox evu) , SpBox)
  SpecRel-sim-n hs (suc n) (SpApp ru rv) (EvAppBeta du db) (s≤s sz) with SpecRel-sim-n hs n ru du (≤ℕ-trans (≤ℕ-add-l _ _) sz)
  ... | (u₂ , evu , ru') =
    let (b₂ , eqLam , rb) = SpecRel-eq-lam-l ru' refl
        (v₂ , ev₂ , rr)   = SpecRel-sim-n hs n (SpecRel-substETop rv rb) db (≤ℕ-trans (≤ℕ-add-r _ _) sz)
    in v₂ , (EvAppBeta (transport (EvalE _ _) eqLam evu) ev₂ , rr)
  SpecRel-sim-n hs (suc n) (SpApp ru rv) (EvAppNeut du nb nl) (s≤s sz) with SpecRel-sim-n hs n ru du sz
  ... | (u₂' , evu , ru') =
    EApp u₂' _ , (EvAppNeut evu (SpecRel-not-box-r ru' nb) (SpecRel-not-lam-r ru' nl) , SpApp ru' rv)
  SpecRel-sim-n hs (suc n) (SpProj ru) (EvProjBox du) (s≤s sz) with SpecRel-sim-n hs n ru du sz
  ... | (u₂ , evu , ru') =
    let eqBox = SpecRel-eq-box-l ru' refl
    in EBox , (EvProjBox (transport (EvalE _ _) eqBox evu) , SpBox)
  SpecRel-sim-n hs (suc n) (SpProj ru) (EvProjRec du lf df) (s≤s sz) with SpecRel-sim-n hs n ru du (≤ℕ-trans (≤ℕ-add-l _ _) sz)
  ... | (u₂ , evu , ru') =
    let (fs₂ , eqRec , rfs) = SpecRel-eq-rec-l ru' refl
        (fld₂ , lf₂ , rfld) = SpecRelList-lookupIdx rfs lf
        (v₂ , ev₂ , rv)     = SpecRel-sim-n hs n rfld df (≤ℕ-trans (≤ℕ-add-r _ _) sz)
    in v₂ , (EvProjRec (transport (EvalE _ _) eqRec evu) lf₂ ev₂ , rv)
  SpecRel-sim-n hs (suc n) (SpProj ru) (EvProjNeut du nb nr) (s≤s sz) with SpecRel-sim-n hs n ru du sz
  ... | (u₂' , evu , ru') =
    EProj _ u₂' _ , (EvProjNeut evu (SpecRel-not-box-r ru' nb) (SpecRel-not-rec-r ru' nr) , SpProj ru')
  SpecRel-sim-n hs (suc n) (SpCase ru _) (EvCaseBox du) (s≤s sz) with SpecRel-sim-n hs n ru du sz
  ... | (u₂ , evu , ru') =
    let eqBox = SpecRel-eq-box-l ru' refl
    in EBox , (EvCaseBox (transport (EvalE _ _) eqBox evu) , SpBox)
  SpecRel-sim-n hs (suc n) (SpCase ru rbs) (EvCaseBranch du lb ex db) (s≤s sz) with SpecRel-sim-n hs n ru du (≤ℕ-trans (≤ℕ-add-l _ _) sz)
  ... | (u₂ , evu , ru') with SpecRel-eq-con-l ru' refl | SpecRelBrs-lookup rbs lb
  ...   | (args₂ , eqCon , rargs) | (EBBranch _ rF body₂ , lb₂ , SpBranch rbody) =
    let (σ₂ , ex₂ , rσ) = SpecRel-extESubstList rF (λ where _ (_ ⟨ () ⟩)) rargs ex
        (v₂ , ev₂ , rv) = SpecRel-sim-n hs n (SpecRel-subst rσ rbody) db (≤ℕ-trans (≤ℕ-add-r _ _) sz)
    in v₂ , (EvCaseBranch (transport (EvalE _ _) eqCon evu) lb₂ ex₂ ev₂ , rv)
  SpecRel-sim-n hs (suc n) (SpCase ru rbs) (EvCaseAbsurd du lb) (s≤s sz) with SpecRel-sim-n hs n ru du sz
  ... | (u₂ , evu , ru') with SpecRel-eq-con-l ru' refl | SpecRelBrs-lookup rbs lb
  ...   | (_ , eqCon , _) | (EBAbsurd _ _ , lb₂ , SpAbsurd) =
    EBox , (EvCaseAbsurd (transport (EvalE _ _) eqCon evu) lb₂ , SpBox)
  SpecRel-sim-n hs (suc n) (SpCase ru rbs) (EvCaseNeut du nb nc) (s≤s sz) with SpecRel-sim-n hs n ru du sz
  ... | (u₂' , evu , ru') =
    ECase _ u₂' _ , (EvCaseNeut evu (SpecRel-not-box-r ru' nb) (SpecRel-not-con-r ru' nc) , SpCase ru' rbs)

  @0 SpecRel-sim :
      ∀ {masks} {esig₁ esig₂ : ESignature}
    → (∀ f → SpecRelDef masks f (esig₁ f) (esig₂ f))
    → ∀ {t₁ t₂ v₁} → EvalE esig₁ t₁ v₁ → SpecRel masks t₁ t₂
    → Σ[ v₂ ∈ ETerm mempty ] (EvalE esig₂ t₂ v₂ × SpecRel masks v₁ v₂)
  SpecRel-sim hs d r = SpecRel-sim-n hs (evalESize d) r d ≤ℕ-refl

  -- | Corollary 2.3: Pass 2 (`applyMasksE` + `stripLamMask`) Preserves Exact Literal & Nullary-Constructor Outputs!
  @0 specSigRelGo :
      ∀ {masks} (esig : ESignature)
    → (∀ f → esig f ≡ Nothing → defMaskOf masks f ≡ [])
    → (∀ f {e} → esig f ≡ Just e → SatAt masks e × StripLamSafe (defMaskOf masks f) (applyMasksE masks e))
    → (f : NameIn defScope) (m : Maybe (ETerm mempty)) → esig f ≡ m
    → SpecRelDef masks f m (specSigMaybe masks f m)
  specSigRelGo _ hNone _     f Nothing  eq = SpDefNone (hNone f eq)
  specSigRelGo _ _     hJust f (Just _) eq =
    let (sat , sls) = hJust f eq
    in SpDefJust sls (applyMasksE-rel sat)

  @0 applyMasksE-preserves-lit :
      ∀ {masks} (esig : ESignature)
    → (∀ f → esig f ≡ Nothing → defMaskOf masks f ≡ [])
    → (∀ f {e} → esig f ≡ Just e → SatAt masks e × StripLamSafe (defMaskOf masks f) (applyMasksE masks e))
    → ∀ (t : ETerm mempty) (lit : Literal) → SatAt masks t
    → EvalE esig t (ELit lit)
    → EvalE (specSig masks esig) (applyMasksE masks t) (ELit lit)
  applyMasksE-preserves-lit esig hNone hJust t lit st d with SpecRel-sim (λ f → specSigRelGo esig hNone hJust f (esig f) refl) d (applyMasksE-rel st)
  ... | (v₂ , ev₂ , rv) = transport (EvalE _ _) (SpecRel-eq-lit-l rv refl) ev₂

  @0 applyMasksE-preserves-nullary :
      ∀ {masks} (esig : ESignature)
    → (∀ f → esig f ≡ Nothing → defMaskOf masks f ≡ [])
    → (∀ f {e} → esig f ≡ Just e → SatAt masks e × StripLamSafe (defMaskOf masks f) (applyMasksE masks e))
    → ∀ (t : ETerm mempty) (d : NameData) (c : NameDataCon d) → SatAt masks t
    → EvalE esig t (ECon d c [])
    → EvalE (specSig masks esig) (applyMasksE masks t) (ECon d c [])
  applyMasksE-preserves-nullary esig hNone hJust t d c st ev with SpecRel-sim (λ f → specSigRelGo esig hNone hJust f (esig f) refl) ev (applyMasksE-rel st)
  ... | (v₂ , ev₂ , rv) with SpecRel-eq-con-l rv refl
  ...   | ([] , refl , SpNil) = ev₂
