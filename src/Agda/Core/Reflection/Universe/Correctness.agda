{-# OPTIONS --erasure #-}

-- Mechanized correctness theorems for universe-polymorphic reflection:
--   1. Round-trip laws for level, sort (syntactic & normalized), and type
--      quotation and reconstruction.
--   2. Preservation of level variables, `lzero`, `lsuc`, `_⊔_`, `sucSort`,
--      `funSort`, `strengthenSort`, and `piSort`.
--   3. Core formation judgments (`Agda.Core.Rules.Typing.TyTerm`) for translated
--      levels, sorts, and dependent universe-polymorphic types under explicit
--      context alignment, plus a closed-type corollary from executable quotation.
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
import Agda.Builtin.Reflection as R
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Reflection.Universe.Syntax
open import Agda.Core.Reflection.Universe.Quotation
open import Agda.Core.Reflection.Universe.Reconstruction
open import Agda.Core.Reflection.Universe.Translation
open import Agda.Core.Reflection.Universe.Weakening

module Agda.Core.Reflection.Universe.Correctness where

------------------------------------------------------------------------
-- 1. Visibility, quantity, level, sort, and type round-trip laws

checkVis-toRVis : (v : Vis) → checkVis (toRVis v) ≡ Right v
checkVis-toRVis uVis = refl
checkVis-toRVis uHid = refl

quoteQty-toRQty : (q : Qty) → quoteQty (toRQty q) ≡ q
quoteQty-toRQty Q0     = refl
quoteQty-toRQty QOmega = refl

checkArgInfo-mkArgInfo : (v : Vis) (q : Qty) → checkArgInfo (mkArgInfo v q) ≡ Right (v , q)
checkArgInfo-mkArgInfo uVis Q0     = refl
checkArgInfo-mkArgInfo uVis QOmega = refl
checkArgInfo-mkArgInfo uHid Q0     = refl
checkArgInfo-mkArgInfo uHid QOmega = refl

-- Level quotation and reconstruction satisfy an exact round-trip law.
quoteLevel-reconstructLevel : ∀ {n} (l : ULevel n) → quoteLevel n (reconstructLevel l) ≡ Right l
quoteLevel-reconstructLevel (uVar i) rewrite natToIx-ixToNat i = refl
quoteLevel-reconstructLevel uZero = refl
quoteLevel-reconstructLevel (uSuc l) rewrite quoteLevel-reconstructLevel l = refl
quoteLevel-reconstructLevel (uMax a b)
  rewrite quoteLevel-reconstructLevel a | quoteLevel-reconstructLevel b = refl

-- Syntactic sort round-trip law.
quoteSort-reconstructSort : ∀ {n} (s : USort n) {rs : R.Sort}
                          → reconstructSort s ≡ Right rs
                          → quoteSort n rs ≡ Right s
quoteSort-reconstructSort (uSet l)  refl rewrite quoteLevel-reconstructLevel l = refl
quoteSort-reconstructSort (uProp l) refl rewrite quoteLevel-reconstructLevel l = refl
quoteSort-reconstructSort (uInf _)  refl = refl
quoteSort-reconstructSort (uPropInf _) ()

private
  closedLit-sound : ∀ {n} (l : ULevel n) {k : Nat} → closedLit l ≡ Just k → uLit k ≡ l
  closedLit-sound uZero refl = refl
  closedLit-sound (uSuc l) {k} eq with closedLit l in ceq
  ... | Just m with eq
  ...   | refl = cong uSuc (closedLit-sound l ceq)

-- Normalized sort round-trip law (handles `R.lit` / `R.propLit` collapsing).
quoteSort-reconstructSortNorm : ∀ {n} (s : USort n) {rs : R.Sort}
                              → reconstructSortNorm s ≡ Right rs
                              → quoteSort n rs ≡ Right s
quoteSort-reconstructSortNorm (uSet l) eq with closedLit l in ceq
... | Just k with eq
...   | refl = cong (λ x → Right (uSet x)) (closedLit-sound l ceq)
quoteSort-reconstructSortNorm (uSet l) refl | Nothing
  rewrite quoteLevel-reconstructLevel l = refl
quoteSort-reconstructSortNorm (uProp l) eq with closedLit l in ceq
... | Just k with eq
...   | refl = cong (λ x → Right (uProp x)) (closedLit-sound l ceq)
quoteSort-reconstructSortNorm (uProp l) refl | Nothing
  rewrite quoteLevel-reconstructLevel l = refl
quoteSort-reconstructSortNorm (uInf _) refl = refl
quoteSort-reconstructSortNorm (uPropInf _) ()

-- General type round-trip theorem on the signature-free fragment (`uLevelTy`,
-- `uSortTy`, `uTVar`, `uPi`, matching the `TypeOk` formation fragment).
data NoDataType : ∀ {n} → UType n → Set where
  ndLevel : ∀ {n} → NoDataType {n} uLevelTy
  ndSort  : ∀ {n s} → NoDataType {n} (uSortTy s)
  ndTVar  : ∀ {n i} → NoDataType {n} (uTVar i)
  ndPi    : ∀ {n v q A B} → NoDataType {n} A → NoDataType {suc n} B → NoDataType {n} (uPi v q A B)

quoteType-reconstructType : ∀ {n} (env : UQuoteEnv) (renv : UReconEnv)
                            (A : UType n) → NoDataType A
                          → ∀ {rt} → reconstructType renv A ≡ Right rt
                          → quoteType env n rt ≡ Right A
quoteType-reconstructType _ _ uLevelTy ndLevel refl = refl
quoteType-reconstructType _ _ (uSortTy s) ndSort eq with reconstructSort s in seq
... | Right rs with eq
...   | refl rewrite quoteSort-reconstructSort s seq = refl
quoteType-reconstructType _ _ (uTVar i) ndTVar refl rewrite natToIx-ixToNat i = refl
quoteType-reconstructType env renv (uPi v q A B) (ndPi ndA ndB) eq
  with reconstructType renv A in eqA
... | Right rA with reconstructType renv B in eqB
...   | Right rB with eq
...     | refl
        rewrite checkArgInfo-mkArgInfo v q
              | quoteType-reconstructType env renv A ndA eqA
              | quoteType-reconstructType env renv B ndB eqB
        = refl

------------------------------------------------------------------------
-- 2. Raw Core operation preservation

levelToRaw-uVar  : ∀ {n} (i : Ix n) → levelToRaw (uVar i) ≡ RVar (ixToNat i)
levelToRaw-uVar _ = refl

levelToRaw-uZero : ∀ {n} → levelToRaw {n} uZero ≡ RLZero
levelToRaw-uZero = refl

levelToRaw-uSuc  : ∀ {n} (l : ULevel n) → levelToRaw (uSuc l) ≡ RLSuc (levelToRaw l)
levelToRaw-uSuc _ = refl

levelToRaw-uMax  : ∀ {n} (a b : ULevel n) → levelToRaw (uMax a b) ≡ RLMax (levelToRaw a) (levelToRaw b)
levelToRaw-uMax _ _ = refl

------------------------------------------------------------------------
-- 3. Scoped Core operation preservation & formation judgments (`TyTerm`)

module ScopedCorrectness {{@0 globals : Globals}} where
  open import Agda.Core.Syntax.Term
  open import Agda.Core.Syntax.Context
  open import Agda.Core.Syntax.Weakening
  open import Agda.Core.Syntax.Strengthening
  open Scoped
  open ScopedWeakening

  private variable
    @0 α β : Scope Name
    @0 x   : Name

  levelToCore-uVar : ∀ {n} (ρ : ScopeEnv n α) (i : Ix n) → levelToCore ρ (uVar i) ≡ TVar (ρ i)
  levelToCore-uVar _ _ = refl

  levelToCore-uZero : ∀ {n} (ρ : ScopeEnv n α) → levelToCore ρ uZero ≡ TLZero
  levelToCore-uZero _ = refl

  levelToCore-uSuc : ∀ {n} (ρ : ScopeEnv n α) (l : ULevel n)
                   → levelToCore ρ (uSuc l) ≡ TLSuc (levelToCore ρ l)
  levelToCore-uSuc _ _ = refl

  levelToCore-uMax : ∀ {n} (ρ : ScopeEnv n α) (a b : ULevel n)
                   → levelToCore ρ (uMax a b) ≡ TLMax (levelToCore ρ a) (levelToCore ρ b)
  levelToCore-uMax _ _ _ = refl

  sortToCore-uSucSort : ∀ {n} (ρ : ScopeEnv n α) (s : USort n)
                      → sortToCore ρ (uSucSort s) ≡ sucSort (sortToCore ρ s)
  sortToCore-uSucSort _ (uSet _)     = refl
  sortToCore-uSucSort _ (uProp _)    = refl
  sortToCore-uSucSort _ (uInf _)     = refl
  sortToCore-uSucSort _ (uPropInf _) = refl

  sortToCore-uFunSort : ∀ {n} (ρ : ScopeEnv n α) (k l : USort n)
                      → sortToCore ρ (uFunSort k l) ≡ funSort (sortToCore ρ k) (sortToCore ρ l)
  sortToCore-uFunSort _ (uSet _)     (uSet _)     = refl
  sortToCore-uFunSort _ (uProp _)    (uSet _)     = refl
  sortToCore-uFunSort _ (uSet _)     (uProp _)    = refl
  sortToCore-uFunSort _ (uProp _)    (uProp _)    = refl
  sortToCore-uFunSort _ (uInf _)     (uInf _)     = refl
  sortToCore-uFunSort _ (uPropInf _) (uInf _)     = refl
  sortToCore-uFunSort _ (uInf _)     (uPropInf _) = refl
  sortToCore-uFunSort _ (uPropInf _) (uPropInf _) = refl
  sortToCore-uFunSort _ (uInf _)     (uSet _)     = refl
  sortToCore-uFunSort _ (uInf _)     (uProp _)    = refl
  sortToCore-uFunSort _ (uPropInf _) (uSet _)     = refl
  sortToCore-uFunSort _ (uPropInf _) (uProp _)    = refl
  sortToCore-uFunSort _ (uSet _)     (uInf _)     = refl
  sortToCore-uFunSort _ (uProp _)    (uInf _)     = refl
  sortToCore-uFunSort _ (uSet _)     (uPropInf _) = refl
  sortToCore-uFunSort _ (uProp _)    (uPropInf _) = refl

  -- Strengthening commutation: `uStrengthenLevel` / `uStrengthenSort` agree
  -- identically with Core's `strengthenTerm` / `strengthenSort` on `subBindDrop subRefl`.
  private
    opaque
      unfolding ScopeThings

      @0 strengthen-inHere : strengthenTerm (subBindDrop {α = α} {y = x} subRefl) (TVar (⟨ x ⟩ inHere)) ≡ Nothing
      strengthen-inHere = refl

      @0 strengthen-inThere : (v : NameIn α)
                            → strengthenTerm (subBindDrop {α = α} {y = x} subRefl) (TVar (weakenNameIn (subBindDrop subRefl) v))
                            ≡ Just (TVar v)
      strengthen-inThere {α = []} (⟨ _ ⟩ (_ ⟨ () ⟩))
      strengthen-inThere {α = Erased _ ∷ _} (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = refl
      strengthen-inThere {α = Erased _ ∷ _} (⟨ _ ⟩ (Suc _ ⟨ IsSuc _ ⟩)) = refl

  @0 strengthenLevel-comm : ∀ {n} (ρ : ScopeEnv n α) (l : ULevel (suc n))
                          → strengthenTerm (subBindDrop {y = x} subRefl) (levelToCore (extScopeEnv x ρ) l)
                          ≡ fmap {{iFunctorMaybe}} (levelToCore ρ) (uStrengthenLevel l)
  strengthenLevel-comm {x = x} _ (uVar iz) = strengthen-inHere {x = x}
  strengthenLevel-comm {x = x} ρ (uVar (is i)) = strengthen-inThere {x = x} (ρ i)
  strengthenLevel-comm _ uZero = refl
  strengthenLevel-comm {x = x} ρ (uSuc l)
    rewrite strengthenLevel-comm {x = x} ρ l with uStrengthenLevel l
  ... | Nothing = refl
  ... | Just _  = refl
  strengthenLevel-comm {x = x} ρ (uMax a b)
    rewrite strengthenLevel-comm {x = x} ρ a | strengthenLevel-comm {x = x} ρ b
    with uStrengthenLevel a | uStrengthenLevel b
  ... | Just _  | Just _  = refl
  ... | Just _  | Nothing = refl
  ... | Nothing | _       = refl

  @0 strengthenSort-comm : ∀ {n} (ρ : ScopeEnv n α) (s : USort (suc n))
                         → strengthenSort (subBindDrop {y = x} subRefl) (sortToCore (extScopeEnv x ρ) s)
                         ≡ fmap {{iFunctorMaybe}} (sortToCore ρ) (uStrengthenSort s)
  strengthenSort-comm {x = x} ρ (uSet l)
    rewrite strengthenLevel-comm {x = x} ρ l with uStrengthenLevel l
  ... | Nothing = refl
  ... | Just _  = refl
  strengthenSort-comm {x = x} ρ (uProp l)
    rewrite strengthenLevel-comm {x = x} ρ l with uStrengthenLevel l
  ... | Nothing = refl
  ... | Just _  = refl
  strengthenSort-comm _ (uInf _)     = refl
  strengthenSort-comm _ (uPropInf _) = refl

  @0 isStrictSort-sortToCore : ∀ {n} (ρ : ScopeEnv n α) (s : USort n)
                             → isStrictSort (sortToCore ρ s) ≡ False
  isStrictSort-sortToCore _ (uSet _)     = refl
  isStrictSort-sortToCore _ (uProp _)    = refl
  isStrictSort-sortToCore _ (uInf _)     = refl
  isStrictSort-sortToCore _ (uPropInf _) = refl

  @0 isPropSort-sortToCore : ∀ {n} (ρ : ScopeEnv n α) (s : USort n)
                           → isPropSort (sortToCore ρ s) ≡ uIsPropSort s
  isPropSort-sortToCore _ (uSet _)     = refl
  isPropSort-sortToCore _ (uProp _)    = refl
  isPropSort-sortToCore _ (uInf _)     = refl
  isPropSort-sortToCore _ (uPropInf _) = refl

  -- Exact agreement between `uPiSort` and Core's `piSort`.
  @0 sortToCore-uPiSort : ∀ {n} (ρ : ScopeEnv n α) (k : USort n) (l : USort (suc n))
                        → sortToCore ρ (uPiSort k l)
                        ≡ piSort (sortToCore ρ k) (sortToCore (extScopeEnv x ρ) l)
  sortToCore-uPiSort {x = x} ρ k l
    rewrite strengthenSort-comm {x = x} ρ l
    with uStrengthenSort l
  ... | Just l′ = sortToCore-uFunSort ρ k l′
  ... | Nothing rewrite isStrictSort-sortToCore (extScopeEnv x ρ) l
                      | isPropSort-sortToCore (extScopeEnv x ρ) l
    with uIsPropSort l
  ...   | True  = sortToCore-uFunSort ρ k (uPropInf 0)
  ...   | False = sortToCore-uFunSort ρ k (uInf 0)

  ------------------------------------------------------------------------
  -- 4. Core formation judgments (`Agda.Core.Rules.Typing.TyTerm`)

  open import Agda.Core.Syntax.Signature

  module Formation {{@0 sig : Signature}} where
    open import Agda.Core.Rules.Typing

    -- Explicit alignment between a Core typing context `Γ : Context α`
    -- and a universe-reflection context `uctx : UCtx n` via `ρ : ScopeEnv n α`.
    record CtxAligned {n : Nat} (@0 Γ : Context α) (uctx : UCtx n) (ρ : ScopeEnv n α) : Set where
      field
        caLevel : ∀ (i : Ix n) → lookupUCtx uctx i ≡ bLevel
                → lookupVar Γ (ρ i) ≡ levelType
        caType  : ∀ (i : Ix n) (s : USort n) → lookupUCtx uctx i ≡ bType s
                → lookupVar Γ (ρ i) ≡ sortType (sortToCore ρ s)
    open CtxAligned public

    ctxAligned-empty : CtxAligned CtxEmpty uEmpty emptyScopeEnv
    ctxAligned-empty = record
      { caLevel = λ ()
      ; caType  = λ ()
      }

    private
      opaque
        unfolding ScopeThings

        @0 lookupVar-here : (@0 Γ : Context α) (@0 a : Type α)
                          → lookupVar (Γ , x ∶ a) (⟨ x ⟩ inHere) ≡ weaken (subBindDrop subRefl) a
        lookupVar-here _ _ = refl

        @0 lookupVar-there : (@0 Γ : Context α) (@0 a : Type α) (v : NameIn α)
                           → lookupVar (Γ , x ∶ a) (weakenNameIn (subBindDrop subRefl) v)
                           ≡ weaken (subBindDrop subRefl) (lookupVar Γ v)
        lookupVar-there _ _ (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = refl
        lookupVar-there _ _ (⟨ _ ⟩ (Suc _ ⟨ IsSuc _ ⟩))    = refl

      bType-inj : ∀ {n} {s₁ s₂ : USort n} → bType s₁ ≡ bType s₂ → s₁ ≡ s₂
      bType-inj refl = refl

    -- Extending aligned contexts with any well-formed domain type preserves alignment.
    @0 ctxAligned-ext : ∀ {n} {@0 Γ : Context α} {uctx : UCtx n} {ρ : ScopeEnv n α}
                        {A : UType n} {k : USort n}
                      → CtxAligned Γ uctx ρ
                      → (d : TypeOk uctx A k)
                      → CtxAligned (Γ , x ∶ typeElToCore ρ d) (uExt uctx (binderFor A)) (extScopeEnv x ρ)
    ctxAligned-ext {x = x} {n = n} {Γ = Γ} {uctx = uctx} {ρ = ρ} {A = A} al d = record
      { caLevel = goLevel d
      ; caType  = goType d
      }
      where
        goLevel : ∀ {A′ k′} (d′ : TypeOk uctx A′ k′) (i : Ix (suc n))
                → lookupUCtx (uExt uctx (binderFor A′)) i ≡ bLevel
                → lookupVar (Γ , x ∶ typeElToCore ρ d′) (extScopeEnv x ρ i) ≡ levelType
        goLevel tokLevel iz _ = lookupVar-here {x = x} Γ (typeElToCore ρ (tokLevel {Γ = uctx}))
        goLevel d′ (is i) eq with lookupUCtx uctx i in leq
        ... | bLevel =
          trans (lookupVar-there {x = x} Γ (typeElToCore ρ d′) (ρ i))
                (cong (weaken (subBindDrop subRefl)) (caLevel al i leq))

        goType : ∀ {A′ k′} (d′ : TypeOk uctx A′ k′) (i : Ix (suc n)) (s : USort (suc n))
               → lookupUCtx (uExt uctx (binderFor A′)) i ≡ bType s
               → lookupVar (Γ , x ∶ typeElToCore ρ d′) (extScopeEnv x ρ i)
               ≡ sortType (sortToCore (extScopeEnv x ρ) s)
        goType (tokSort {s = s₀} ps) iz s eq with bType-inj eq
        ... | refl =
          trans (lookupVar-here {x = x} Γ (typeElToCore ρ (tokSort ps)))
                (cong₂ El
                  (sym (trans (sym (sortToCore-uSucSort (extScopeEnv x ρ) (wkSort s₀)))
                              (trans (cong (sortToCore (extScopeEnv x ρ)) (sym (uSucSort-ren wk1Ren s₀)))
                                     (sortToCore-wkSort {x = x} ρ (uSucSort s₀)))))
                  (cong TSort (sym (sortToCore-wkSort {x = x} ρ s₀))))
        goType d′ (is i) s eq with lookupUCtx uctx i in leq
        ... | bType s₀ with bType-inj eq
        ...   | refl =
          trans (lookupVar-there {x = x} Γ (typeElToCore ρ d′) (ρ i))
                (trans (cong (weaken (subBindDrop subRefl)) (caType al i s₀ leq))
                       (cong₂ El
                         (sym (trans (cong sucSort (sortToCore-wkSort {x = x} ρ s₀))
                                     (sym (weaken-sucSort (sortToCore ρ s₀)))))
                         (cong TSort (sym (sortToCore-wkSort {x = x} ρ s₀)))))
          where
            weaken-sucSort : (t : Sort α)
                           → weakenSort (subBindDrop {y = x} subRefl) (sucSort t)
                           ≡ sucSort (weakenSort (subBindDrop {y = x} subRefl) t)
            weaken-sucSort (STyp _)     = refl
            weaken-sucSort (SProp _)    = refl
            weaken-sucSort (SSSet _)    = refl
            weaken-sucSort (SInf _)     = refl
            weaken-sucSort (SPropInf _) = refl
            weaken-sucSort (SSSetInf _) = refl

    -- Level formation theorem: translated well-formed levels have type `levelType` in Core.
    @0 level-ty : ∀ {n} {@0 Γ : Context α} {uctx : UCtx n} {ρ : ScopeEnv n α} {l : ULevel n}
                → CtxAligned Γ uctx ρ
                → LevelOk uctx l
                → Γ ⊢ levelToCore ρ l ∶ levelType
    level-ty {Γ = Γ} {ρ = ρ} al (lokVar {i} eq) =
      subst0 (λ t → Γ ⊢ TVar (ρ i) ∶ t) (caLevel al i eq) TyTVar
    level-ty _ lokZero = TyLZero
    level-ty al (lokSuc p) = TyLSuc (level-ty al p)
    level-ty al (lokMax pa pb) = TyLMax (level-ty al pa) (level-ty al pb)

    -- Sort formation theorem: translated well-formed sorts satisfy `TyType`/`TyProp`/`TyInf`/`TyPropInf`.
    @0 sort-ty : ∀ {n} {@0 Γ : Context α} {uctx : UCtx n} {ρ : ScopeEnv n α} {s : USort n}
               → CtxAligned Γ uctx ρ
               → SortOk uctx s
               → Γ ⊢ TSort (sortToCore ρ s) ∶ sortType (sucSort (sortToCore ρ s))
    sort-ty al (sokSet p)  = TyType (level-ty al p)
    sort-ty al (sokProp p) = TyProp (level-ty al p)
    sort-ty _  sokInf      = TyInf
    sort-ty _  sokPropInf  = TyPropInf

    @0 sort-level : ∀ {n} {@0 Γ : Context α} {uctx : UCtx n} {ρ : ScopeEnv n α} {s : USort n}
                 → CtxAligned Γ uctx ρ → SortOk uctx s
                 → Γ ⊢ annotationLevel (sortToCore ρ s) ∶ levelType
    sort-level al (sokSet p) = level-ty al p
    sort-level al (sokProp p) = level-ty al p
    sort-level _ sokInf = TyLZero
    sort-level _ sokPropInf = TyLZero

    -- Type formation theorem: translated well-formed types satisfy Core's `TyTerm` formation judgment.
    @0 type-ty : ∀ {n} {@0 Γ : Context α} {uctx : UCtx n} {ρ : ScopeEnv n α}
                 {A : UType n} {s : USort n}
               → CtxAligned Γ uctx ρ
               → (d : TypeOk uctx A s)
               → Γ ⊢ typeToCore ρ d ∶ sortType (sortToCore ρ s)
    type-ty _ tokLevel = TyLevel
    type-ty {Γ = Γ} {ρ = ρ} al (tokSort {s} ps) =
      subst0 (λ t → Γ ⊢ TSort (sortToCore ρ s) ∶ sortType t)
             (sym (sortToCore-uSucSort ρ s))
             (sort-ty al ps)
    type-ty {Γ = Γ} {ρ = ρ} al (tokTVar {i} {s} eq) =
      subst0 (λ t → Γ ⊢ TVar (ρ i) ∶ t) (caType al i s eq) TyTVar
    type-ty {Γ = Γ} {ρ = ρ} al (tokPi {q = q} {k = k} {l = l} sk sl pA pB) =
      subst0 (λ t → Γ ⊢ TPi q defaultBinderName (typeElToCore ρ pA) (typeElToCore (extScopeEnv defaultBinderName ρ) pB) ∶ sortType t)
             (sym (sortToCore-uPiSort {x = defaultBinderName} ρ k l))
             (TyPi (sort-level al sk) (sort-level (ctxAligned-ext {x = defaultBinderName} al pA) sl)
                   (type-ty al pA) (type-ty (ctxAligned-ext {x = defaultBinderName} al pA) pB))

    -- End-to-end closed-type corollary from executable `quoteCheckedType`:
    -- any closed native `R.Term` accepted by `quoteCheckedType` translates to a
    -- well-formed Core type in `CtxEmpty` for every Core `Signature`.
    @0 quoted-closed-type-ty : ∀ {env t A s d}
                             → quoteCheckedType env uEmpty t ≡ Right (MkQuotedChecked A s d)
                             → CtxEmpty ⊢ typeToCore emptyScopeEnv d ∶ sortType (sortToCore emptyScopeEnv s)
    quoted-closed-type-ty {d = d} _ = type-ty ctxAligned-empty d
