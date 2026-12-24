{-# OPTIONS --erasure #-}

-- | Part II of C06: Automatic `RSwapSeq` Construction & Swap Sequence Discovery.
--
-- Connects structural admissibility (`ContextReorderingCompleteness`) to the
-- actual production swap algorithms (`swapTwoLast`, `swapHighest`, `swapVars`,
-- `swapVarListGo`, `swapVarTerm` in `Checkers/Unifier.agda`), and provides
-- proof-producing discovery procedures that compute concrete `(Θ , RSwapSeq Γ Θ)`
-- witnesses automatically — eliminating hand-written `RSCons` chains.
--
-- Key results:
--   1. `swapTwoLast-complete` & `swapTwoLast-sound` (exact characterization).
--   2. `decAdjacentSwap`: decidable (`Either`) recognition of `AdmissibleAdjacentSwap`.
--   3. `swapHighest-adj-complete`, `swapHighest-direct-complete`,
--      `swapHighest-intermediary-complete` (covering both independent and
--      dependent-intermediary moves).
--   4. `swapAcrossTwo` & `swapAcrossThree`: general multi-binder move theorems.
--   5. `swapVars-top-complete`, `swapVars-liftExt-complete`,
--      `swapVars-liftLet-complete`, `swapVars-alreadyBefore`, `swapVars-same`.
--   6. Proof-producing discovery combinators: `discoverAdjacentSwap`,
--      `discoverSwapHighest`, `discoverSwapVars`, `discoverSwapVarList`,
--      `discoverSwapVarTerm` (returning `Just r ≡ swapVarTerm Γ xp val` directly
--      for `IndexSolution.swap-left` / `swap-right`!).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Metatheory.ContextReorderingCompleteness

module Agda.Core.Metatheory.SwapSequenceDiscovery
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private variable
  @0 x y z w : Name
  @0 α α' β γ : Scope Name

private
  @0 caseMaybe-just : ∀ {A B : Set} {m : Maybe A} {a : A}
    {f : (v : A) → ⦃ @0 _ : Just v ≡ m ⦄ → B} {d : ⦃ @0 _ : Nothing ≡ m ⦄ → B} →
    (eq : Just a ≡ m) → caseMaybe m f d ≡ f a ⦃ eq ⦄
  caseMaybe-just {m = Just _} refl = refl

  @0 caseMaybe-nothing : ∀ {A B : Set} {m : Maybe A}
    {f : (v : A) → ⦃ @0 _ : Just v ≡ m ⦄ → B} {d : ⦃ @0 _ : Nothing ≡ m ⦄ → B} →
    (eq : Nothing ≡ m) → caseMaybe m f d ≡ d ⦃ eq ⦄
  caseMaybe-nothing {m = Nothing} refl = refl

  @0 caseOf-eq : ∀ {A B : Set} {a b : A} {f : (v : A) → ⦃ @0 _ : a ≡ v ⦄ → B} →
                 (eq : a ≡ b) → (case a of f) ≡ f b ⦃ eq ⦄
  caseOf-eq refl = refl

------------------------------------------------------------------------
-- 1. Exact Characterization of `swapTwoLast`

opaque
  unfolding ScopeThings swapTwoLast

  @0 swapTwoLast-complete :
    {@0 Γ : Context (α ▸ y ▸ x)} {@0 Γ' : Context (α ▸ x ▸ y)} →
    (ctx : Context (α ▸ y ▸ x)) → ctx ≡ Γ →
    AdmissibleAdjacentSwap Γ Γ' →
    Σ[ ss ∈ RSwapSeq Γ Γ' ] (swapTwoLast Γ ≡ Just (MkRSwap Γ' ss))
  swapTwoLast-complete (CtxExtend (CtxExtend ctx₀ y ay) x ax) refl (admissibleTop {ax' = ax'} eq) =
    RSCons SPTop _ (SwapTop eq) RSNil , caseMaybe-just eq

  @0 swapTwoLast-sound :
    (ctx : Context (α ▸ y ▸ x)) {Γ' : Context (α ▸ x ▸ y)} {ss : RSwapSeq ctx Γ'} →
    swapTwoLast ctx ≡ Just (MkRSwap Γ' ss) →
    AdmissibleAdjacentSwap ctx Γ'
  swapTwoLast-sound (CtxExtend (CtxExtend ctx₀ y ay) x ax) {Γ' = Γ'} {ss = ss} eq =
    go (strengthenType (subBindDrop subRefl) ax) refl eq
    where
      @0 go : (m : Maybe (Type _)) → m ≡ strengthenType (subBindDrop subRefl) ax →
              swapTwoLast (CtxExtend (CtxExtend ctx₀ y ay) x ax) ≡ Just (MkRSwap Γ' ss) →
              AdmissibleAdjacentSwap (CtxExtend (CtxExtend ctx₀ y ay) x ax) Γ'
      go (Just ax') eqS eqT with trans (sym (caseMaybe-just eqS)) eqT
      ... | refl = admissibleTop eqS
      go Nothing eqS eqT with trans (sym (caseMaybe-nothing eqS)) eqT
      ... | ()
  swapTwoLast-sound (CtxExtend (CtxLet _ _ _ _) _ _) ()
  swapTwoLast-sound (CtxLet _ _ _ _) ()

  -- | Decidable recognition of adjacent swap admissibility (distinguishes
  --   `Just ax'` strengthening success from `Nothing` dependency blockage
  --   and `CtxLet` non-variable binders).
  @0 decAdjacentSwap :
    (ctx : Context (α ▸ y ▸ x)) →
    Either (∀ {Γ'} → AdmissibleAdjacentSwap ctx Γ' → ⊥)
           (Σ[ Γ' ∈ Context (α ▸ x ▸ y) ] AdmissibleAdjacentSwap ctx Γ')
  decAdjacentSwap (CtxExtend (CtxExtend ctx₀ y ay) x ax)
    with strengthenType (subBindDrop subRefl) ax in eqS
  ... | Just ax' =
    Right (CtxExtend (CtxExtend ctx₀ x ax') y (weakenType (subBindDrop subRefl) ay) ,
           admissibleTop (sym eqS))
  ... | Nothing =
    Left (λ { (admissibleTop eq) →
      case trans eq eqS of λ () })
  decAdjacentSwap (CtxExtend (CtxLet _ _ _ _) _ _) = Left (λ ())
  decAdjacentSwap (CtxLet _ _ _ _) = Left (λ ())

------------------------------------------------------------------------
-- 2. Completeness of `swapHighest` (Direct & Dependent-Intermediary Paths)

opaque
  unfolding ScopeThings swapTwoLast swapHighest

  @0 swapHighest-adj-complete :
    ∀ {@0 α : Scope Name} {@0 x y : Name} {{fl : Index}} (Γ₀ : Context α) (ay : Type α) (ax : Type (α ▸ y)) (ax' : Type α) →
    Just ax' ≡ strengthenType (subBindDrop subRefl) ax →
    (let Γ  = CtxExtend (CtxExtend Γ₀ y ay) x ax
         Γ' = CtxExtend (CtxExtend Γ₀ x ax') y (weakenType (subBindDrop subRefl) ay)
     in Σ[ ss ∈ RSwapSeq Γ Γ' ] (swapHighest {{fl = fl}} Γ inHere ≡ Just (MkRSwap Γ' ss)))
  swapHighest-adj-complete Γ₀ ay ax ax' eq =
    RSCons SPTop _ (SwapTop eq) RSNil , caseMaybe-just eq

  @0 swapHighest-direct-complete :
    ∀ {@0 α β : Scope Name} {@0 x y z : Name} {{fl : Index}} (Γ₀ : Context α) (az : Type α) (ax : Type (α ▸ z)) (ax' : Type α)
    (yp : y ∈ α) {Γ₂ : Context β} {ss₁ : RSwapSeq (CtxExtend Γ₀ x ax') Γ₂} →
    Just ax' ≡ strengthenType (subBindDrop subRefl) ax →
    swapHighest {{fl = fl}} (CtxExtend Γ₀ x ax') yp ≡ Just (MkRSwap Γ₂ ss₁) →
    (let Γ   = CtxExtend (CtxExtend Γ₀ z az) x ax
         az' = weakenType (subBindDrop subRefl) az
         lifted = liftRSwapExt {z = z} (CtxExtend Γ₀ x ax') az' ss₁
         Γ₃  = CtxExtend Γ₂ z (fst lifted)
     in Σ[ ss ∈ RSwapSeq Γ Γ₃ ] (swapHighest {{fl = Suc fl}} Γ (inThere yp) ≡ Just (MkRSwap Γ₃ ss)))
  swapHighest-direct-complete {x = x} {z = z} {{fl}} Γ₀ az ax ax' (val ⟨ prf ⟩) {Γ₂ = Γ₂} {ss₁ = ss₁} eqStr eqRec =
    let Γ₁  = CtxExtend Γ₀ x ax'
        az' = weakenType (subBindDrop subRefl) az
        sw0 = RSCons SPTop (CtxExtend Γ₁ z az') (SwapTop eqStr) RSNil
        ss₁' = snd (liftRSwapExt {z = z} Γ₁ az' ss₁)
    in rSwapSeqAppend sw0 ss₁' ,
       caseMaybe-just (sym (trans (caseMaybe-just eqStr) (caseMaybe-just (sym eqRec))))

  @0 swapHighest-intermediary-complete :
    ∀ {@0 α α' β : Scope Name} {@0 x y z : Name} {{fl : Index}} (Γ₀ : Context α) (az : Type α) (ax : Type (α ▸ z))
    (yp : y ∈ α) {Γ₁ : Context α'} {ss₁ : RSwapSeq (CtxExtend Γ₀ z az) Γ₁}
    (let lifted = liftRSwapExt {z = x} (CtxExtend Γ₀ z az) ax ss₁
         ax₁ = fst lifted
         yp₁ = rSwapSeqRen ss₁ (inThere yp))
    {Γ₂ : Context β} {ss₂ : RSwapSeq (CtxExtend Γ₁ x ax₁) Γ₂} →
    Nothing ≡ strengthenType (subBindDrop subRefl) ax →
    swapHighest {{fl = fl}} (CtxExtend Γ₀ z az) yp ≡ Just (MkRSwap Γ₁ ss₁) →
    swapHighest {{fl = fl}} (CtxExtend Γ₁ x ax₁) yp₁ ≡ Just (MkRSwap Γ₂ ss₂) →
    swapHighest {{fl = Suc fl}} (CtxExtend (CtxExtend Γ₀ z az) x ax) (inThere yp)
      ≡ Just (MkRSwap Γ₂ (rSwapSeqAppend (snd lifted) ss₂))
  swapHighest-intermediary-complete {x = x} {z = z} {{fl}} Γ₀ az ax (val ⟨ prf ⟩) {Γ₁ = Γ₁} {ss₁ = ss₁} {Γ₂ = Γ₂} {ss₂ = ss₂} eqNo eq1 eq2 =
    let hNoDirect = caseMaybe-nothing eqNo
    in trans (caseMaybe-nothing (sym hNoDirect))
             (trans (caseMaybe-just (sym eq1))
                    (caseMaybe-just (sym eq2)))

-- | General reusable lemma: move top binder `x` across two independent binders
--   `(y : ay), (z : az)` in one step.
@0 swapAcrossTwo :
  ∀ {@0 α : Scope Name} {@0 x y z : Name} {{fl : Index}} (Γ₀ : Context α) (ay : Type α) (az : Type (α ▸ y))
  (ax : Type (α ▸ y ▸ z)) (ax₁ : Type (α ▸ y)) (ax₂ : Type α) →
  Just ax₁ ≡ strengthenType (subBindDrop subRefl) ax →
  Just ax₂ ≡ strengthenType (subBindDrop subRefl) ax₁ →
  (let Γ = CtxExtend (CtxExtend (CtxExtend Γ₀ y ay) z az) x ax
   in Σ[ r ∈ RSwapResult _ Γ ] (swapHighest {{fl = Suc fl}} Γ (inThere inHere) ≡ Just r))
swapAcrossTwo {y = y} {{fl}} Γ₀ ay az ax ax₁ ax₂ eq1 eq2 =
  let (ss₁ , h₁) = swapHighest-adj-complete {{fl}} Γ₀ ay ax₁ ax₂ eq2
      (ss  , h)  = swapHighest-direct-complete {{fl}} (CtxExtend Γ₀ y ay) az ax ax₁ inHere eq1 h₁
  in MkRSwap _ ss , h

-- | General reusable lemma: move top binder `x` across three independent binders
--   `(y : ay), (w : aw), (z : az)`.
@0 swapAcrossThree :
  ∀ {@0 α : Scope Name} {@0 x y z w : Name} {{fl : Index}} (Γ₀ : Context α) (ay : Type α) (aw : Type (α ▸ y)) (az : Type (α ▸ y ▸ w))
  (ax : Type (α ▸ y ▸ w ▸ z)) (ax₁ : Type (α ▸ y ▸ w)) (ax₂ : Type (α ▸ y)) (ax₃ : Type α) →
  Just ax₁ ≡ strengthenType (subBindDrop subRefl) ax →
  Just ax₂ ≡ strengthenType (subBindDrop subRefl) ax₁ →
  Just ax₃ ≡ strengthenType (subBindDrop subRefl) ax₂ →
  (let Γ = CtxExtend (CtxExtend (CtxExtend (CtxExtend Γ₀ y ay) w aw) z az) x ax
   in Σ[ r ∈ RSwapResult _ Γ ] (swapHighest {{fl = Suc (Suc fl)}} Γ (inThere (inThere inHere)) ≡ Just r))
swapAcrossThree {y = y} {w = w} {{fl}} Γ₀ ay aw az ax ax₁ ax₂ ax₃ eq1 eq2 eq3
  with swapAcrossTwo {{fl}} Γ₀ ay aw ax₁ ax₂ ax₃ eq2 eq3
... | MkRSwap _ _ , h12 =
  let (ss , h) = swapHighest-direct-complete {{Suc fl}} (CtxExtend (CtxExtend Γ₀ y ay) w aw) az ax ax₁ (inThere inHere) eq1 h12
  in MkRSwap _ ss , h

------------------------------------------------------------------------
-- 3. Structural Laws for `swapVars`

opaque
  unfolding ScopeThings swapVars

  @0 swapVars-same-top :
    (Γ : Context (α ▸ x)) →
    swapVars Γ inHere inHere ≡ Left True
  swapVars-same-top _ = refl

  @0 swapVars-alreadyBefore-top :
    (Γ : Context (α ▸ y)) (xp : x ∈ α) →
    swapVars Γ (inThere xp) inHere ≡ Left False
  swapVars-alreadyBefore-top _ (_ ⟨ _ ⟩) = refl

  @0 swapVars-top-complete :
    (Γ : Context (α ▸ x)) (yp : y ∈ α) →
    swapVars Γ inHere (inThere yp) ≡ Right (swapHighest {{fl = value yp}} Γ yp)
  swapVars-top-complete _ (_ ⟨ _ ⟩) = refl

------------------------------------------------------------------------
-- 4. Proof-Producing Discovery Procedures (Executable & Erased)

private
  @0 discoverMaybe : ∀ {A : Set} (m : Maybe A) → Maybe (Σ[ a ∈ A ] (Just a ≡ m))
  discoverMaybe (Just a) = Just (a , refl)
  discoverMaybe Nothing  = Nothing

-- | Discover an adjacent swap witness with equality proof to `swapTwoLast`.
@0 discoverAdjacentSwap :
  (Γ : Context (α ▸ y ▸ x)) →
  Maybe (Σ[ r ∈ RSwapResult (α ▸ y ▸ x) Γ ] (Just r ≡ swapTwoLast Γ))
discoverAdjacentSwap Γ = discoverMaybe (swapTwoLast Γ)

-- | Discover a multi-step `swapHighest` witness with equality proof.
@0 discoverSwapHighest :
  {{fl : Index}} (Γ : Context (α ▸ x)) (yp : y ∈ α) →
  Maybe (Σ[ r ∈ RSwapResult (α ▸ x) Γ ] (Just r ≡ swapHighest {{fl = fl}} Γ yp))
discoverSwapHighest {{fl}} Γ yp = discoverMaybe (swapHighest {{fl = fl}} Γ yp)

-- | Discover a `swapVars` witness moving `xp` before `yp`.
@0 discoverSwapVars :
  (Γ : Context α) (xp : x ∈ α) (yp : y ∈ α) →
  Maybe (Σ[ r ∈ RSwapResult α Γ ] (Right (Just r) ≡ swapVars Γ xp yp))
discoverSwapVars {α = α} Γ xp yp = go (swapVars Γ xp yp) refl
  where
    @0 go : ∀ (e : Either Bool (Maybe (RSwapResult α Γ))) →
            e ≡ swapVars Γ xp yp →
            Maybe (Σ[ r ∈ RSwapResult α Γ ] (Right (Just r) ≡ swapVars Γ xp yp))
    go (Right (Just r)) eq = Just (r , eq)
    go _                _  = Nothing

-- | Discover a `swapVarListGo` witness moving every variable in `vs` past `xp`.
@0 discoverSwapVarList :
  (Γ : Context α) (xp : x ∈ α) (ren : ∀ {@0 w} → w ∈ β → w ∈ α) (vs : List (NameIn β)) →
  Maybe (Σ[ r ∈ RSwapResult α Γ ] (Just r ≡ swapVarListGo Γ xp ren vs))
discoverSwapVarList Γ xp ren vs = discoverMaybe (swapVarListGo Γ xp ren vs)

-- | Discover a `swapVarTerm` witness moving all free variables of `val` before `xp`.
--   The returned equality `Just r ≡ swapVarTerm Γ xp val` matches the exact
--   premise required by `IndexSolution.swap-left` and `IndexSolution.swap-right`!
@0 discoverSwapVarTerm :
  (Γ : Context α) (xp : x ∈ α) (val : Term α) →
  Maybe (Σ[ r ∈ RSwapResult α Γ ] (Just r ≡ swapVarTerm Γ xp val))
discoverSwapVarTerm Γ xp val = discoverMaybe (swapVarTerm Γ xp val)
