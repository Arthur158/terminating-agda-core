{-# OPTIONS --erasure #-}

-- | Part I of C06: General Verified Context Reordering.
--
-- Develops a reusable structural account of dependency-preserving context
-- reordering for Agda Core's production unifier (`Checkers/Unifier.agda`
-- and `Rules/Unification.agda`):
--
--   1. Structural predicates: `AdmissibleAdjacentSwap`, `AdmissibleStep`,
--      `AdmissibleReordering`, and `AdmissibleMoveLeft` (covering both
--      direct movement and dependent-intermediary movement).
--   2. Exact structural equivalence with production `CtxSwap` / `RSwapSeq`.
--   3. Monoid laws for `rSwapSeqAppend` (`nilL`, `nilR`, `assoc`).
--   4. Variable renaming laws for `swapPosRen` and `rSwapSeqRen`:
--      composition (`rSwapSeqRen-append`), lifting under `CtxExtend` and
--      `CtxLet`, preservation of retained outer binders and deep unaffected
--      variables, and `SPTop` involution.
--   5. Fundamental bridge `swapPosSubst-ren-agree`: `swapPosSubst` acts on
--      every variable identically to `swapPosRen`.
--
-- Explicitly distinguishes:
--   - Syntactic scope positions (`SwapPos`),
--   - Dependency-preserving context reordering (`AdmissibleStep`, `AdmissibleReordering`),
--   - Production swap sequences (`RSwapSeq`),
--   - Successful execution of `swapVarTerm` (handled in `SwapSequenceDiscovery`).
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (lookupSubst-weaken-c; lookupSubst-cons-there-c; lookup-subToSubst)
open import Agda.Core.Metatheory.ErasedCorrectness using (coerce-subRefl)

module Agda.Core.Metatheory.ContextReorderingCompleteness
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private variable
  @0 x y z : Name
  @0 α α' α'' β γ : Scope Name

------------------------------------------------------------------------
-- 1. Structural Admissibility Predicates

-- | An adjacent swap of the top two context binders `(y : ay), (x : ax)`
--   is admissible iff `ax` strengthens past `y` (so `y` does not occur in `ax`).
data AdmissibleAdjacentSwap : {@0 α : Scope Name} {@0 y x : Name} →
                              @0 Context (α ▸ y ▸ x) → @0 Context (α ▸ x ▸ y) → Set where
  admissibleTop :
    {@0 Γ : Context α} {@0 ay : Type α} {@0 ax : Type (α ▸ y)} {@0 ax' : Type α} →
    @0 Just ax' ≡ strengthenType (subBindDrop subRefl) ax →
    AdmissibleAdjacentSwap
      (CtxExtend (CtxExtend Γ y ay) x ax)
      (CtxExtend (CtxExtend Γ x ax') y (weakenType (subBindDrop subRefl) ay))

-- | Single dependency-preserving swap step at position `pos : SwapPos α α'`,
--   possibly beneath retained `CtxExtend` or `CtxLet` binders.
data AdmissibleStep : {@0 α α' : Scope Name} → @0 SwapPos α α' →
                      @0 Context α → @0 Context α' → Set where
  stepTop :
    {@0 Γ : Context (α ▸ y ▸ x)} {@0 Γ' : Context (α ▸ x ▸ y)} →
    AdmissibleAdjacentSwap Γ Γ' →
    AdmissibleStep SPTop Γ Γ'
  stepExt :
    {@0 Γ : Context α} {@0 Γ' : Context α'} {@0 az : Type α} {@0 pos : SwapPos α α'} →
    AdmissibleStep pos Γ Γ' →
    AdmissibleStep (SPBind pos)
      (CtxExtend Γ z az)
      (CtxExtend Γ' z (subst (swapPosSubst (singScope Γ) pos) az))
  stepLet :
    {@0 Γ : Context α} {@0 Γ' : Context α'} {@0 uz : Term α} {@0 az : Type α}
    {@0 pos : SwapPos α α'} →
    AdmissibleStep pos Γ Γ' →
    AdmissibleStep (SPBind pos)
      (CtxLet Γ z uz az)
      (CtxLet Γ' z (subst (swapPosSubst (singScope Γ) pos) uz)
                   (subst (swapPosSubst (singScope Γ) pos) az))

-- | Multi-step dependency-preserving context reordering carrying concrete
--   intermediate contexts (mirroring `RSwapSeq`).
data AdmissibleReordering : {@0 α β : Scope Name} → @0 Context α → @0 Context β → Set where
  reordRefl : {@0 Γ : Context α} → AdmissibleReordering Γ Γ
  reordStep :
    {@0 Γ : Context α} {@0 Γ₂ : Context γ} →
    (pos : SwapPos α α') →
    (Γ₁ : Context α') →
    AdmissibleStep pos Γ Γ₁ →
    AdmissibleReordering Γ₁ Γ₂ →
    AdmissibleReordering Γ Γ₂

-- | Structural witness that the top binder `x` in `Γ : Context (α ▸ x)` can be
--   moved left past `yp : y ∈ α`, yielding `Δ : Context β`:
--   - `moveAdj`: `y` is immediately below `x` (`yp = inHere`).
--   - `moveDirect`: `x` is independent of the intervening binder `z`, swaps past `z`,
--     moves left past `y` in the smaller context, and lifts `z` back on top.
--   - `moveViaIntermediary`: the intervening binder `z` moves left past `y` first,
--     `x` is lifted across that reordering, and then `x` moves left past the
--     reindexed `y` (handling the case where `x` depends on `z`).
data AdmissibleMoveLeft : {@0 α β : Scope Name} {@0 x y : Name} →
                          @0 Context (α ▸ x) → @0 y ∈ α → @0 Context β → Set where
  moveAdj :
    {@0 Γ₀ : Context α} {@0 ay : Type α} {@0 ax : Type (α ▸ y)} {ax' : Type α} →
    @0 Just ax' ≡ strengthenType (subBindDrop subRefl) ax →
    AdmissibleMoveLeft
      (CtxExtend (CtxExtend Γ₀ y ay) x ax)
      inHere
      (CtxExtend (CtxExtend Γ₀ x ax') y (weakenType (subBindDrop subRefl) ay))
  moveDirect :
    {@0 Γ₀ : Context α} {@0 az : Type α} {@0 ax : Type (α ▸ z)} {ax' : Type α}
    {@0 yp : y ∈ α} {@0 Γ₂ : Context β} →
    @0 Just ax' ≡ strengthenType (subBindDrop subRefl) ax →
    (m : AdmissibleMoveLeft (CtxExtend Γ₀ x ax') yp Γ₂) →
    (ss₁ : RSwapSeq (CtxExtend Γ₀ x ax') Γ₂) →
    (let az' = weakenType (subBindDrop subRefl) az
         az₂ = fst (liftRSwapExt {z = z} (CtxExtend Γ₀ x ax') az' ss₁)) →
    AdmissibleMoveLeft
      (CtxExtend (CtxExtend Γ₀ z az) x ax)
      (inThere yp)
      (CtxExtend Γ₂ z az₂)
  moveViaIntermediary :
    {@0 Γ₀ : Context α} {@0 az : Type α} {@0 ax : Type (α ▸ z)}
    {@0 yp : y ∈ α} {Γ₁ : Context α'} {@0 Γ₂ : Context β} →
    (ss₁ : RSwapSeq (CtxExtend Γ₀ z az) Γ₁) →
    (let ax₁ = fst (liftRSwapExt {z = x} (CtxExtend Γ₀ z az) ax ss₁)
         yp₁ = rSwapSeqRen ss₁ (inThere yp)) →
    AdmissibleMoveLeft (CtxExtend Γ₁ x ax₁) yp₁ Γ₂ →
    AdmissibleMoveLeft
      (CtxExtend (CtxExtend Γ₀ z az) x ax)
      (inThere yp)
      Γ₂

------------------------------------------------------------------------
-- 2. Exact Equivalence with Production `CtxSwap` and `RSwapSeq`

admissibleAdjacentSwap-to-ctxSwap :
  {@0 Γ : Context (α ▸ y ▸ x)} {@0 Γ' : Context (α ▸ x ▸ y)} →
  AdmissibleAdjacentSwap Γ Γ' → CtxSwap SPTop Γ Γ'
admissibleAdjacentSwap-to-ctxSwap (admissibleTop eq) = SwapTop eq

admissibleStep-to-ctxSwap :
  {@0 pos : SwapPos α α'} {@0 Γ : Context α} {@0 Γ' : Context α'} →
  AdmissibleStep pos Γ Γ' → CtxSwap pos Γ Γ'
admissibleStep-to-ctxSwap (stepTop h) = admissibleAdjacentSwap-to-ctxSwap h
admissibleStep-to-ctxSwap (stepExt h) = SwapExt (admissibleStep-to-ctxSwap h)
admissibleStep-to-ctxSwap (stepLet h) = SwapLet (admissibleStep-to-ctxSwap h)

ctxSwap-to-admissibleStep :
  {@0 pos : SwapPos α α'} {@0 Γ : Context α} {@0 Γ' : Context α'} →
  CtxSwap pos Γ Γ' → AdmissibleStep pos Γ Γ'
ctxSwap-to-admissibleStep (SwapTop eq) = stepTop (admissibleTop eq)
ctxSwap-to-admissibleStep (SwapExt sw) = stepExt (ctxSwap-to-admissibleStep sw)
ctxSwap-to-admissibleStep (SwapLet sw) = stepLet (ctxSwap-to-admissibleStep sw)

admissibleAdjacentSwap-to-RSwapSeq :
  {@0 Γ : Context (α ▸ y ▸ x)} (Γ' : Context (α ▸ x ▸ y)) →
  AdmissibleAdjacentSwap Γ Γ' → RSwapSeq Γ Γ'
admissibleAdjacentSwap-to-RSwapSeq Γ' h =
  RSCons SPTop Γ' (admissibleAdjacentSwap-to-ctxSwap h) RSNil

admissibleReordering-to-RSwapSeq :
  {@0 Γ : Context α} {@0 Δ : Context β} →
  AdmissibleReordering Γ Δ → RSwapSeq Γ Δ
admissibleReordering-to-RSwapSeq reordRefl = RSNil
admissibleReordering-to-RSwapSeq (reordStep pos Γ₁ st rest) =
  RSCons pos Γ₁ (admissibleStep-to-ctxSwap st) (admissibleReordering-to-RSwapSeq rest)

rSwapSeq-to-admissibleReordering :
  {@0 Γ : Context α} {@0 Δ : Context β} →
  RSwapSeq Γ Δ → AdmissibleReordering Γ Δ
rSwapSeq-to-admissibleReordering RSNil = reordRefl
rSwapSeq-to-admissibleReordering (RSCons pos Γ₁ sw rest) =
  reordStep pos Γ₁ (ctxSwap-to-admissibleStep sw) (rSwapSeq-to-admissibleReordering rest)

composeReordering :
  {@0 Γ : Context α} {@0 Γ₁ : Context α'} {@0 Γ₂ : Context α''} →
  AdmissibleReordering Γ Γ₁ → AdmissibleReordering Γ₁ Γ₂ → AdmissibleReordering Γ Γ₂
composeReordering reordRefl r2 = r2
composeReordering (reordStep pos c1 st rest) r2 =
  reordStep pos c1 st (composeReordering rest r2)

-- | Bridge from `AdmissibleMoveLeft` to production `RSwapSeq` (requires concrete
--   source context so intermediate `Context` fields of `RSCons` are populated).
admissibleMoveLeft-to-RSwapSeq :
  {@0 α β : Scope Name} {@0 x y : Name}
  (Γ : Context (α ▸ x)) {@0 yp : y ∈ α} {@0 Δ : Context β} →
  AdmissibleMoveLeft Γ yp Δ → RSwapSeq Γ Δ
admissibleMoveLeft-to-RSwapSeq (CtxExtend (CtxExtend Γ₀ y ay) x ax) (moveAdj {ax' = ax'} eq) =
  let Γ' = CtxExtend (CtxExtend Γ₀ x ax') y (weakenType (subBindDrop subRefl) ay)
  in RSCons SPTop Γ' (SwapTop eq) RSNil
admissibleMoveLeft-to-RSwapSeq (CtxExtend (CtxExtend Γ₀ z az) x ax) (moveDirect {ax' = ax'} eq _ ss₁) =
  let Γ₁  = CtxExtend Γ₀ x ax'
      az' = weakenType (subBindDrop subRefl) az
      Γ₁z = CtxExtend Γ₁ z az'
      sw0 = RSCons SPTop Γ₁z (SwapTop eq) RSNil
      ss₁' = snd (liftRSwapExt {z = z} Γ₁ az' ss₁)
  in rSwapSeqAppend sw0 ss₁'
admissibleMoveLeft-to-RSwapSeq (CtxExtend (CtxExtend Γ₀ z az) x ax) (moveViaIntermediary {Γ₁ = Γ₁} ss₁ rest) =
  let lifted = liftRSwapExt {z = x} (CtxExtend Γ₀ z az) ax ss₁
      ax₁    = fst lifted
      ss₁'   = snd lifted
      ss₂    = admissibleMoveLeft-to-RSwapSeq (CtxExtend Γ₁ x ax₁) rest
  in rSwapSeqAppend ss₁' ss₂

------------------------------------------------------------------------
-- 3. Monoid Laws for `rSwapSeqAppend`

@0 rSwapSeqAppend-nilL :
  {@0 Γ : Context α} {@0 Δ : Context β} (ss : RSwapSeq Γ Δ) →
  rSwapSeqAppend RSNil ss ≡ ss
rSwapSeqAppend-nilL _ = refl

@0 rSwapSeqAppend-nilR :
  {@0 Γ : Context α} {@0 Δ : Context β} (ss : RSwapSeq Γ Δ) →
  rSwapSeqAppend ss RSNil ≡ ss
rSwapSeqAppend-nilR RSNil = refl
rSwapSeqAppend-nilR (RSCons pos c1 sw rest) =
  cong (RSCons pos c1 sw) (rSwapSeqAppend-nilR rest)

@0 rSwapSeqAppend-assoc :
  {@0 Γ : Context α} {@0 Γ₁ : Context α'} {@0 Γ₂ : Context α''} {@0 Γ₃ : Context β}
  (s1 : RSwapSeq Γ Γ₁) (s2 : RSwapSeq Γ₁ Γ₂) (s3 : RSwapSeq Γ₂ Γ₃) →
  rSwapSeqAppend (rSwapSeqAppend s1 s2) s3 ≡ rSwapSeqAppend s1 (rSwapSeqAppend s2 s3)
rSwapSeqAppend-assoc RSNil _ _ = refl
rSwapSeqAppend-assoc (RSCons pos c1 sw rest) s2 s3 =
  cong (RSCons pos c1 sw) (rSwapSeqAppend-assoc rest s2 s3)

------------------------------------------------------------------------
-- 4. Variable Renaming Laws (`swapPosRen` and `rSwapSeqRen`)

opaque
  unfolding ScopeThings swapPosRen

  @0 swapPosRen-top-0 :
    swapPosRen (SPTop {α = α} {y = y} {x = x}) inHere ≡ inThere inHere
  swapPosRen-top-0 = refl

  @0 swapPosRen-top-1 :
    swapPosRen (SPTop {α = α} {y = y} {x = x}) (inThere inHere) ≡ inHere
  swapPosRen-top-1 = refl

  @0 swapPosRen-unaffected-top :
    (zp : z ∈ α) →
    swapPosRen (SPTop {α = α} {y = y} {x = x}) (inThere (inThere zp)) ≡ inThere (inThere zp)
  swapPosRen-unaffected-top (_ ⟨ _ ⟩) = refl

  @0 swapPosRen-bind-here :
    (pos : SwapPos α α') →
    swapPosRen (SPBind {z = z} pos) inHere ≡ inHere
  swapPosRen-bind-here _ = refl

  @0 swapPosRen-bind-there :
    (pos : SwapPos α α') (zp : z ∈ α) →
    swapPosRen (SPBind {z = y} pos) (inThere zp) ≡ inThere (swapPosRen pos zp)
  swapPosRen-bind-there _ (_ ⟨ _ ⟩) = refl

  @0 swapPosRen-top-involution :
    (zp : z ∈ (α ▸ y ▸ x)) →
    swapPosRen SPTop (swapPosRen SPTop zp) ≡ zp
  swapPosRen-top-involution (Zero ⟨ IsZero refl ⟩) = refl
  swapPosRen-top-involution (Suc Zero ⟨ IsSuc (IsZero refl) ⟩) = refl
  swapPosRen-top-involution (Suc (Suc n) ⟨ IsSuc (IsSuc p) ⟩) = refl

@0 rSwapSeqRen-append :
  {@0 Γ : Context α} {@0 Γ₁ : Context α'} {@0 Γ₂ : Context α''}
  (s1 : RSwapSeq Γ Γ₁) (s2 : RSwapSeq Γ₁ Γ₂) (zp : z ∈ α) →
  rSwapSeqRen (rSwapSeqAppend s1 s2) zp ≡ rSwapSeqRen s2 (rSwapSeqRen s1 zp)
rSwapSeqRen-append RSNil _ _ = refl
rSwapSeqRen-append (RSCons pos _ _ rest) s2 zp =
  rSwapSeqRen-append rest s2 (swapPosRen pos zp)

@0 rSwapSeqRen-liftExt-here :
  (Γ : Context α) {@0 Γ' : Context α'} (az : Type α) (ss : RSwapSeq Γ Γ') →
  rSwapSeqRen (snd (liftRSwapExt {z = z} Γ az ss)) inHere ≡ inHere
rSwapSeqRen-liftExt-here _ _ RSNil = refl
rSwapSeqRen-liftExt-here Γ az (RSCons pos c1 _ rest) =
  trans (cong (rSwapSeqRen (snd (liftRSwapExt c1 _ rest))) (swapPosRen-bind-here pos))
        (rSwapSeqRen-liftExt-here c1 _ rest)

@0 rSwapSeqRen-liftExt-there :
  (Γ : Context α) {@0 Γ' : Context α'} (az : Type α) (ss : RSwapSeq Γ Γ') (zp : z ∈ α) →
  rSwapSeqRen (snd (liftRSwapExt {z = y} Γ az ss)) (inThere zp) ≡ inThere (rSwapSeqRen ss zp)
rSwapSeqRen-liftExt-there _ _ RSNil _ = refl
rSwapSeqRen-liftExt-there Γ az (RSCons pos c1 _ rest) zp =
  trans (cong (rSwapSeqRen (snd (liftRSwapExt c1 _ rest))) (swapPosRen-bind-there pos zp))
        (rSwapSeqRen-liftExt-there c1 _ rest (swapPosRen pos zp))

@0 rSwapSeqRen-liftLet-here :
  (Γ : Context α) {@0 Γ' : Context α'} (uz : Term α) (az : Type α) (ss : RSwapSeq Γ Γ') →
  rSwapSeqRen (snd (liftRSwapLet {z = z} Γ uz az ss)) inHere ≡ inHere
rSwapSeqRen-liftLet-here _ _ _ RSNil = refl
rSwapSeqRen-liftLet-here Γ uz az (RSCons pos c1 _ rest) =
  trans (cong (rSwapSeqRen (snd (liftRSwapLet c1 _ _ rest))) (swapPosRen-bind-here pos))
        (rSwapSeqRen-liftLet-here c1 _ _ rest)

@0 rSwapSeqRen-liftLet-there :
  (Γ : Context α) {@0 Γ' : Context α'} (uz : Term α) (az : Type α) (ss : RSwapSeq Γ Γ') (zp : z ∈ α) →
  rSwapSeqRen (snd (liftRSwapLet {z = y} Γ uz az ss)) (inThere zp) ≡ inThere (rSwapSeqRen ss zp)
rSwapSeqRen-liftLet-there _ _ _ RSNil _ = refl
rSwapSeqRen-liftLet-there Γ uz az (RSCons pos c1 _ rest) zp =
  trans (cong (rSwapSeqRen (snd (liftRSwapLet c1 _ _ rest))) (swapPosRen-bind-there pos zp))
        (rSwapSeqRen-liftLet-there c1 _ _ rest (swapPosRen pos zp))

------------------------------------------------------------------------
-- 5. Agreement Between `swapPosSubst` and `swapPosRen`

opaque
  unfolding ScopeThings swapTopSubst swapPosSubst swapPosSubst2 swapPosRen

  @0 lookupSubst-idSubst :
    (r : Singleton α) (@0 w : Name) (zp : w ∈ α) →
    lookupSubst (idSubst r) w zp ≡ TVar (⟨ w ⟩ zp)
  lookupSubst-idSubst r w zp =
    trans (lookup-subToSubst r subRefl w zp)
          (cong (λ j → TVar (⟨ w ⟩ j)) (coerce-subRefl zp))

  @0 swapTopSubst-lookup-0 :
    (r : Singleton α) →
    lookupSubst (swapTopSubst {y = y} {x = x} r) x inHere ≡ TVar (⟨ x ⟩ (inThere inHere))
  swapTopSubst-lookup-0 _ = refl

  @0 swapTopSubst-lookup-1 :
    (r : Singleton α) →
    lookupSubst (swapTopSubst {y = y} {x = x} r) y (inThere inHere) ≡ TVar (⟨ y ⟩ inHere)
  swapTopSubst-lookup-1 _ = refl

  @0 swapTopSubst-lookup-deep :
    ∀ {@0 y x z : Name} (r : Singleton α) (zp : z ∈ α) →
    lookupSubst (swapTopSubst {y = y} {x = x} r) z (inThere (inThere zp)) ≡ TVar (⟨ z ⟩ (inThere (inThere zp)))
  swapTopSubst-lookup-deep {y = y} {x = x} {z = z} r zp =
    let base = weakenSubst (subBindDrop (subBindDrop subRefl)) (idSubst r)
        mid  = base ▹ y ↦ TVar (⟨ y ⟩ inHere)
    in trans (lookupSubst-cons-there-c {y = x} mid (TVar (⟨ x ⟩ (inThere inHere))) z (inThere zp))
      (trans (lookupSubst-cons-there-c {y = y} base (TVar (⟨ y ⟩ inHere)) z zp)
        (trans (lookupSubst-weaken-c (subBindDrop (subBindDrop subRefl)) (idSubst r) z zp)
          (trans (cong (weakenTerm (subBindDrop (subBindDrop subRefl))) (lookupSubst-idSubst r z zp))
                 (cong (λ j → TVar (⟨ z ⟩ (inThere (inThere j)))) (coerce-subRefl zp)))))

  @0 swapPosSubst-ren-agree :
    ∀ {@0 z : Name} (r : Singleton α) (pos : SwapPos α α') (zp : z ∈ α) →
    lookupSubst (swapPosSubst r pos) z zp ≡ TVar (⟨ z ⟩ swapPosRen pos zp)
  swapPosSubst-ren-agree (sing []) () _
  swapPosSubst-ren-agree (sing (_ ∷ [])) (SPBind ()) _
  swapPosSubst-ren-agree (sing (Erased _ ∷ Erased _ ∷ α₀)) SPTop (Zero ⟨ IsZero refl ⟩) = refl
  swapPosSubst-ren-agree (sing (Erased _ ∷ Erased _ ∷ α₀)) SPTop (Suc Zero ⟨ IsSuc (IsZero refl) ⟩) = refl
  swapPosSubst-ren-agree (sing (Erased _ ∷ Erased _ ∷ α₀)) SPTop (Suc (Suc n) ⟨ IsSuc (IsSuc p) ⟩) =
    swapTopSubst-lookup-deep (sing α₀) (n ⟨ p ⟩)
  swapPosSubst-ren-agree (sing (Erased _ ∷ Erased _ ∷ α₀)) (SPBind pos) (Zero ⟨ IsZero refl ⟩) = refl
  swapPosSubst-ren-agree {z = z} (sing (Erased w ∷ Erased _ ∷ α₀)) (SPBind pos) (Suc n ⟨ IsSuc p ⟩) =
    trans (lookupSubst-cons-there-c (weakenSubst (subBindDrop subRefl) (swapPosSubst (singBind (sing α₀)) pos)) (TVar (⟨ w ⟩ inHere)) z (n ⟨ p ⟩))
      (trans (lookupSubst-weaken-c (subBindDrop subRefl) (swapPosSubst (singBind (sing α₀)) pos) z (n ⟨ p ⟩))
        (trans (cong (weakenTerm (subBindDrop subRefl)) (swapPosSubst-ren-agree (singBind (sing α₀)) pos (n ⟨ p ⟩)))
               (cong (λ j → TVar (⟨ z ⟩ inThere j)) (coerce-subRefl (swapPosRen pos (n ⟨ p ⟩))))))
