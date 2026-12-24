{-# OPTIONS --erasure #-}

-- | Part V of C06: Proof-Producing Unification Plan Discovery.
--
-- Automates construction of `StructuralIndexPlan` (`IndexSolution.Plan`)
-- certificates from a concrete context `Γ` and telescopic equation `eqs`,
-- eliminating manually assembled `V.swap-right` / `V.cut-right` / `RSCons`
-- chains.
--
-- Handles automatically:
--   - Empty telescopes (`V.done`),
--   - Same-constructor decomposition (`V.cancel`),
--   - Distinct-constructor conflicts (`V.clash`),
--   - Reflexive variable deletion (`V.delete-var`),
--   - Occurs-check cycles (`V.cycle-left`, `V.cycle-right`),
--   - Direct variable cuts (`V.cut-left`, `V.cut-right`),
--   - Automatic context reordering via `swapVarTerm` followed by recursive
--     plan discovery on the reordered context and equations (`V.swap-left`,
--     `V.swap-right`).
--
-- Crucially, this does NOT run `unify` and recover success: it builds an
-- explicit structural `V.Plan` certificate explaining every step, which then
-- proves production `unify` completeness at ALL sufficiently large `(i, j)`
-- budgets via `structuralSolved-unify-complete` / `structuralConflict-unify-complete`.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Syntax.Strengthening using (strengthenTerm)
open import Agda.Core.Reduce
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data; ReducesTo-refl-DataCon)
open import Agda.Core.Metatheory.DependentCompleteness using (Above)
open import Agda.Core.Metatheory.IndexOutcome as I using (Conflict; different)
import Agda.Core.Metatheory.IndexSolution as V
open import Agda.Core.Metatheory.StructuralIndexUnification
open import Agda.Core.Metatheory.SwapSequenceAlgebra using (appliedEqs)

module Agda.Core.Metatheory.IndexPlanDiscovery
    {{@0 globals : Globals}}
    {{@0 sig     : Signature}}
  where

private open module @0 G = Globals globals

private variable
  @0 x y z : Name
  @0 α β : Scope Name
  @0 r : RScope Name

------------------------------------------------------------------------
-- 1. Self-Reduction Helper for Non-Let Context Variables & Data/Con Terms

-- | Any term that reduces to itself in 1 step (`reduce` returns `Just t`).
@0 checkSelfReduces : (Γ : Context α) (t : Term α) → Maybe (ReducesTo Γ t t)
checkSelfReduces Γ (TVar (⟨ w ⟩ xp)) = go (lookupLet Γ xp) refl
  where
    @0 go : (m : Maybe (Term _)) → lookupLet Γ xp ≡ m → Maybe (ReducesTo Γ (TVar (⟨ w ⟩ xp)) (TVar (⟨ w ⟩ xp)))
    go Nothing eq = Just (⟨ sing sig ⟩ (More {{None}} ⟨ goR ⟩))
      where
        @0 goR : reduce Γ (sing sig) (TVar (⟨ w ⟩ xp)) {{More {{None}}}} ≡ Just (TVar (⟨ w ⟩ xp))
        goR rewrite eq = cong Just (substTerm-id (singScope Γ) (TVar (⟨ w ⟩ xp)))
    go (Just _) _ = Nothing
checkSelfReduces _ (TData _ _ _)   = Just ReducesTo-refl-Data
checkSelfReduces _ (TDataCon _ _)  = Just ReducesTo-refl-DataCon
checkSelfReduces _ _               = Nothing

------------------------------------------------------------------------
-- 2. Discovered Plan Container

record DiscoveredPlan {@0 α : Scope Name} {@0 r : RScope Name}
                      (Γ : Context α) (e : TelescopicEq α r) : Set where
  constructor mkDiscoveredPlan
  field
    @0 {dpScope} : Scope Name
    dpCtx        : Context dpScope
    dpSubst      : α ⇒ dpScope
    dpOutcome    : StructuralOutcome
    @0 dpPlan    : StructuralIndexPlan Γ e dpCtx dpSubst dpOutcome
open DiscoveredPlan public

------------------------------------------------------------------------
-- 3. Proof-Producing Plan Discovery (`discoverIndexPlan`)

private
  @0 matchMaybe : ∀ {A B : Set} (m : Maybe A) →
                  ((a : A) → Just a ≡ m → Maybe B) →
                  (Nothing ≡ m → Maybe B) → Maybe B
  matchMaybe (Just a) f _ = f a refl
  matchMaybe Nothing  _ g = g refl

opaque
  unfolding RScope

  -- | Main proof-producing plan discovery procedure.
  --   Note: uses explicit `Nat` fuel solely for Agda structural termination
  --   (a single `swap` + `cut` uses 2 steps; `fuel = 8` handles deep multi-equation
  --   reordering + cancellation + elimination chains).
  @0 discoverIndexPlan :
    ∀ {@0 α : Scope Name} {@0 r : RScope Name} →
    Nat → (Γ : Context α) → (e : TelescopicEq α r) → Maybe (DiscoveredPlan Γ e)
  discoverIndexPlan zero _ _ = Nothing
  discoverIndexPlan (suc _) Γ (TelEq TSNil TSNil EmptyTel) =
    Just (mkDiscoveredPlan Γ (idSubst (singScope Γ)) SO_Solved V.done)
  -- 1. Constructor vs Constructor at Datatype (cancel or clash)
  discoverIndexPlan (suc k) Γ
    (TelEq (TSCons {x = x} (TDataCon {d = d₁} c₁ us) ls) (TSCons (TDataCon {d = d₂} c₂ vs) rs')
           (ExtendTel q _ (El (STyp l) (TData d ps ix)) tel))
    with decNamesIn d₁ d | decNamesIn d₂ d
  ... | True ⟨ refl ⟩ | True ⟨ refl ⟩ =
        case decNamesInR c₁ c₂ of λ where
          (False ⟨ neq ⟩) →
            Just (mkDiscoveredPlan Γ (idSubst (singScope Γ)) SO_Conflict
                   (V.clash (I.different ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data neq)))
          (True ⟨ refl ⟩) →
            let g      = singTermS us
                fields = instConIndTel (sigCons sig d c₁) ps
                arg    = x ↦ TDataCon c₁ (termSrepeat g) ◂ TSNil
                τ₀     = extSubst (substExtScope g (idSubst (singScope Γ))) arg
                τ      = subst0 (λ ψ → ψ ⇒ (_ ◂▸ dataFieldScope c₁)) (trans extScopeBind extScopeEmpty) τ₀
                nextEq = TelEq (concatTermS us ls) (concatTermS vs rs') (addTel fields (substTelescope τ tel))
            in case discoverIndexPlan k Γ nextEq of λ
                 { Nothing → Nothing
                 ; (Just (mkDiscoveredPlan Δ σ o p)) →
                     Just (mkDiscoveredPlan Δ σ o
                            (V.cancel ReducesTo-refl-DataCon ReducesTo-refl-DataCon ReducesTo-refl-Data p))
                 }
  ... | _ | _ = Nothing
  -- 2. Variable vs Variable (delete-var if equal; else eliminate later-bound var)
  discoverIndexPlan (suc k) Γ
    (TelEq (TSCons {x = x} (TVar (⟨ y ⟩ xp)) ls) (TSCons (TVar (⟨ z ⟩ yp)) rs')
           (ExtendTel q _ (El (STyp l) t) tel))
    with checkSelfReduces Γ (TVar (⟨ y ⟩ xp)) | checkSelfReduces Γ (TVar (⟨ z ⟩ yp)) | checkSelfReduces Γ t
  ... | Just rX | Just rY | Just rT =
        case decNamesIn (⟨ y ⟩ xp) (⟨ z ⟩ yp) of λ where
          (True ⟨ refl ⟩) →
            let nextEq = TelEq ls rs' (telescopeDrop (singScope Γ) (ExtendTel q x (El (STyp l) t) tel) (TVar (⟨ y ⟩ xp)))
            in case discoverIndexPlan k Γ nextEq of λ
                 { Nothing → Nothing
                 ; (Just (mkDiscoveredPlan Δ σ o p)) →
                     Just (mkDiscoveredPlan Δ σ o (V.delete-var rX rY rT p))
                 }
          (False ⟨ neq ⟩) →
            goVarVar neq (indexLt xp yp) refl
            where
              @0 goVarVar : (_≡_ {A = NameIn _} (⟨ y ⟩ xp) (⟨ z ⟩ yp) → ⊥) → (b : Bool) → indexLt xp yp ≡ b →
                            Maybe (DiscoveredPlan Γ (TelEq (TSCons {x = x} (TVar (⟨ y ⟩ xp)) ls) (TSCons (TVar (⟨ z ⟩ yp)) rs')
                                                           (ExtendTel q x (El (STyp l) t) tel)))
              goVarVar neq True eqLt =
                matchMaybe (checkIsCtxVar Γ xp)
                  (λ iv hVar →
                    matchMaybe (findCycle (⟨ y ⟩ xp) (TVar (⟨ z ⟩ yp)))
                      (λ cyc _ → Just (mkDiscoveredPlan Γ (idSubst (singScope Γ)) SO_Conflict (V.cycle-left rX rY rT hVar cyc)))
                      (λ hNoCyc →
                        matchMaybe (strengthenTerm (subCutDrop {xp = xp}) (TVar (⟨ z ⟩ yp)))
                          (λ v₀ hStr →
                            let shrink = shrinkFromCut (singScope Γ) xp v₀
                                θ      = shrinkSubstToSubst shrink
                                rest   = TelEq ls rs' (telescopeDrop (singScope Γ) (ExtendTel q x (El (STyp l) t) tel) (TVar (⟨ z ⟩ yp)))
                            in case discoverIndexPlan k (shrinkContext Γ shrink) (substTelescopicEq θ rest) of λ
                                 { Nothing → Nothing
                                 ; (Just (mkDiscoveredPlan Δ τ o p)) →
                                     Just (mkDiscoveredPlan Δ (composeSubst θ τ) o
                                            (V.cut-left (V.later-left neq eqLt) rX rY rT hVar hNoCyc hStr p))
                                 })
                          (λ _ → Nothing)))
                  (λ _ → Nothing)
              goVarVar neq False eqLt =
                matchMaybe (checkIsCtxVar Γ yp)
                  (λ iv hVar →
                    matchMaybe (findCycle (⟨ z ⟩ yp) (TVar (⟨ y ⟩ xp)))
                      (λ cyc _ → Just (mkDiscoveredPlan Γ (idSubst (singScope Γ)) SO_Conflict (V.cycle-right rX rY rT hVar cyc)))
                      (λ hNoCyc →
                        matchMaybe (strengthenTerm (subCutDrop {xp = yp}) (TVar (⟨ y ⟩ xp)))
                          (λ v₀ hStr →
                            let shrink = shrinkFromCut (singScope Γ) yp v₀
                                θ      = shrinkSubstToSubst shrink
                                rest   = TelEq ls rs' (telescopeDrop (singScope Γ) (ExtendTel q x (El (STyp l) t) tel) (TVar (⟨ y ⟩ xp)))
                            in case discoverIndexPlan k (shrinkContext Γ shrink) (substTelescopicEq θ rest) of λ
                                 { Nothing → Nothing
                                 ; (Just (mkDiscoveredPlan Δ τ o p)) →
                                     Just (mkDiscoveredPlan Δ (composeSubst θ τ) o
                                            (V.cut-right (V.later-right neq eqLt) rX rY rT hVar hNoCyc hStr p))
                                 })
                          (λ _ → Nothing)))
                  (λ _ → Nothing)
  ... | _ | _ | _ = Nothing
  -- 3. Variable on Left vs Constructor on Right (cut-left or automatic swap-left!)
  discoverIndexPlan (suc k) Γ
    (TelEq (TSCons {x = x} (TVar (⟨ y ⟩ xp)) ls) (TSCons (TDataCon {d = dc} c us) rs')
           (ExtendTel q _ (El (STyp l) t) tel))
    with checkSelfReduces Γ (TVar (⟨ y ⟩ xp)) | checkSelfReduces Γ t
  ... | Just rX | Just rT =
    matchMaybe (checkIsCtxVar Γ xp)
      (λ iv hVar →
        matchMaybe (findCycle (⟨ y ⟩ xp) (TDataCon {d = dc} c us))
          (λ cyc _ → Just (mkDiscoveredPlan Γ (idSubst (singScope Γ)) SO_Conflict
                            (V.cycle-left rX ReducesTo-refl-DataCon rT hVar cyc)))
          (λ hNoCyc →
            matchMaybe (strengthenTerm (subCutDrop {xp = xp}) (TDataCon {d = dc} c us))
              (λ v₀ hStr →
                let shrink = shrinkFromCut (singScope Γ) xp v₀
                    θ      = shrinkSubstToSubst shrink
                    rest   = TelEq ls rs' (telescopeDrop (singScope Γ) (ExtendTel q x (El (STyp l) t) tel) (TDataCon {d = dc} c us))
                in case discoverIndexPlan k (shrinkContext Γ shrink) (substTelescopicEq θ rest) of λ
                     { Nothing → Nothing
                     ; (Just (mkDiscoveredPlan Δ τ o p)) →
                         Just (mkDiscoveredPlan Δ (composeSubst θ τ) o
                                (V.cut-left V.con rX ReducesTo-refl-DataCon rT hVar hNoCyc hStr p))
                     })
              (λ hNoStr →
                matchMaybe (swapVarTerm Γ xp (TDataCon {d = dc} c us))
                  (λ { (MkRSwap Θ ss) hSwap → goSwapL hVar hNoCyc hNoStr ss hSwap })
                  (λ _ → Nothing))))
      (λ _ → Nothing)
    where
      @0 goSwapL : ∀ {iv γ} {Θ : Context γ} →
                   Just iv ≡ checkIsCtxVar Γ xp →
                   Nothing ≡ findCycle (⟨ y ⟩ xp) (TDataCon {d = dc} c us) →
                   Nothing ≡ strengthenTerm (subCutDrop {xp = xp}) (TDataCon {d = dc} c us) →
                   (ss : RSwapSeq Γ Θ) →
                   Just (MkRSwap Θ ss) ≡ swapVarTerm Γ xp (TDataCon {d = dc} c us) →
                   Maybe (DiscoveredPlan Γ (TelEq (x ↦ TVar (⟨ y ⟩ xp) ◂ ls) (x ↦ TDataCon {d = dc} c us ◂ rs')
                                                  (ExtendTel q x (El (STyp l) t) tel)))
      goSwapL hVar hNoCyc hNoStr RSNil hSwap =
        case discoverIndexPlan k Γ (TelEq (x ↦ TVar (⟨ y ⟩ xp) ◂ ls) (x ↦ TDataCon {d = dc} c us ◂ rs')
                                          (ExtendTel q x (El (STyp l) t) tel)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex {Γ = Γ} RSNil τ) o
                     (V.swap-left {Θ = Γ} {ss = RSNil} V.con rX ReducesTo-refl-DataCon rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapL {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ RSNil) hSwap =
        let eqsL = TelEq (x ↦ TVar (⟨ y ⟩ xp) ◂ ls) (x ↦ TDataCon {d = dc} c us ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsL ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-left {Θ = Θ} {ss = ss} V.con rX ReducesTo-refl-DataCon rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapL {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ (RSCons _ _ _ RSNil)) hSwap =
        let eqsL = TelEq (x ↦ TVar (⟨ y ⟩ xp) ◂ ls) (x ↦ TDataCon {d = dc} c us ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsL ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-left {Θ = Θ} {ss = ss} V.con rX ReducesTo-refl-DataCon rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapL {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ RSNil))) hSwap =
        let eqsL = TelEq (x ↦ TVar (⟨ y ⟩ xp) ◂ ls) (x ↦ TDataCon {d = dc} c us ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsL ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-left {Θ = Θ} {ss = ss} V.con rX ReducesTo-refl-DataCon rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapL {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ RSNil)))) hSwap =
        let eqsL = TelEq (x ↦ TVar (⟨ y ⟩ xp) ◂ ls) (x ↦ TDataCon {d = dc} c us ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsL ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-left {Θ = Θ} {ss = ss} V.con rX ReducesTo-refl-DataCon rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapL {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ RSNil))))) hSwap =
        let eqsL = TelEq (x ↦ TVar (⟨ y ⟩ xp) ◂ ls) (x ↦ TDataCon {d = dc} c us ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsL ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-left {Θ = Θ} {ss = ss} V.con rX ReducesTo-refl-DataCon rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapL {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ RSNil)))))) hSwap =
        let eqsL = TelEq (x ↦ TVar (⟨ y ⟩ xp) ◂ ls) (x ↦ TDataCon {d = dc} c us ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsL ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-left {Θ = Θ} {ss = ss} V.con rX ReducesTo-refl-DataCon rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapL _ _ _ _ _ = Nothing
  ... | _ | _ = Nothing
  -- 4. Constructor on Left vs Variable on Right (cut-right or automatic swap-right!)
  discoverIndexPlan (suc k) Γ
    (TelEq (TSCons {x = x} (TDataCon {d = dc} c us) ls) (TSCons (TVar (⟨ y ⟩ xp)) rs')
           (ExtendTel q _ (El (STyp l) t) tel))
    with checkSelfReduces Γ (TVar (⟨ y ⟩ xp)) | checkSelfReduces Γ t
  ... | Just rY | Just rT =
    matchMaybe (checkIsCtxVar Γ xp)
      (λ iv hVar →
        matchMaybe (findCycle (⟨ y ⟩ xp) (TDataCon {d = dc} c us))
          (λ cyc _ → Just (mkDiscoveredPlan Γ (idSubst (singScope Γ)) SO_Conflict
                            (V.cycle-right ReducesTo-refl-DataCon rY rT hVar cyc)))
          (λ hNoCyc →
            matchMaybe (strengthenTerm (subCutDrop {xp = xp}) (TDataCon {d = dc} c us))
              (λ v₀ hStr →
                let shrink = shrinkFromCut (singScope Γ) xp v₀
                    θ      = shrinkSubstToSubst shrink
                    rest   = TelEq ls rs' (telescopeDrop (singScope Γ) (ExtendTel q x (El (STyp l) t) tel) (TDataCon {d = dc} c us))
                in case discoverIndexPlan k (shrinkContext Γ shrink) (substTelescopicEq θ rest) of λ
                     { Nothing → Nothing
                     ; (Just (mkDiscoveredPlan Δ τ o p)) →
                         Just (mkDiscoveredPlan Δ (composeSubst θ τ) o
                                (V.cut-right V.con ReducesTo-refl-DataCon rY rT hVar hNoCyc hStr p))
                     })
              (λ hNoStr →
                matchMaybe (swapVarTerm Γ xp (TDataCon {d = dc} c us))
                  (λ { (MkRSwap Θ ss) hSwap → goSwapR hVar hNoCyc hNoStr ss hSwap })
                  (λ _ → Nothing))))
      (λ _ → Nothing)
    where
      @0 goSwapR : ∀ {iv γ} {Θ : Context γ} →
                   Just iv ≡ checkIsCtxVar Γ xp →
                   Nothing ≡ findCycle (⟨ y ⟩ xp) (TDataCon {d = dc} c us) →
                   Nothing ≡ strengthenTerm (subCutDrop {xp = xp}) (TDataCon {d = dc} c us) →
                   (ss : RSwapSeq Γ Θ) →
                   Just (MkRSwap Θ ss) ≡ swapVarTerm Γ xp (TDataCon {d = dc} c us) →
                   Maybe (DiscoveredPlan Γ (TelEq (x ↦ TDataCon {d = dc} c us ◂ ls) (x ↦ TVar (⟨ y ⟩ xp) ◂ rs')
                                                  (ExtendTel q x (El (STyp l) t) tel)))
      goSwapR hVar hNoCyc hNoStr RSNil hSwap =
        case discoverIndexPlan k Γ (TelEq (x ↦ TDataCon {d = dc} c us ◂ ls) (x ↦ TVar (⟨ y ⟩ xp) ◂ rs')
                                          (ExtendTel q x (El (STyp l) t) tel)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex {Γ = Γ} RSNil τ) o
                     (V.swap-right {Θ = Γ} {ss = RSNil} V.con ReducesTo-refl-DataCon rY rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapR {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ RSNil) hSwap =
        let eqsR = TelEq (x ↦ TDataCon {d = dc} c us ◂ ls) (x ↦ TVar (⟨ y ⟩ xp) ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsR ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-right {Θ = Θ} {ss = ss} V.con ReducesTo-refl-DataCon rY rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapR {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ (RSCons _ _ _ RSNil)) hSwap =
        let eqsR = TelEq (x ↦ TDataCon {d = dc} c us ◂ ls) (x ↦ TVar (⟨ y ⟩ xp) ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsR ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-right {Θ = Θ} {ss = ss} V.con ReducesTo-refl-DataCon rY rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapR {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ RSNil))) hSwap =
        let eqsR = TelEq (x ↦ TDataCon {d = dc} c us ◂ ls) (x ↦ TVar (⟨ y ⟩ xp) ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsR ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-right {Θ = Θ} {ss = ss} V.con ReducesTo-refl-DataCon rY rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapR {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ RSNil)))) hSwap =
        let eqsR = TelEq (x ↦ TDataCon {d = dc} c us ◂ ls) (x ↦ TVar (⟨ y ⟩ xp) ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsR ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-right {Θ = Θ} {ss = ss} V.con ReducesTo-refl-DataCon rY rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapR {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ RSNil))))) hSwap =
        let eqsR = TelEq (x ↦ TDataCon {d = dc} c us ◂ ls) (x ↦ TVar (⟨ y ⟩ xp) ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsR ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-right {Θ = Θ} {ss = ss} V.con ReducesTo-refl-DataCon rY rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapR {Θ = Θ} hVar hNoCyc hNoStr ss@(RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ (RSCons _ _ _ RSNil)))))) hSwap =
        let eqsR = TelEq (x ↦ TDataCon {d = dc} c us ◂ ls) (x ↦ TVar (⟨ y ⟩ xp) ◂ rs')
                         (ExtendTel q x (El (STyp l) t) tel)
        in case discoverIndexPlan k Θ (appliedEqs (applyRSwapSeq Γ eqsR ss)) of λ
          { Nothing → Nothing
          ; (Just (mkDiscoveredPlan Δ τ o p)) →
              Just (mkDiscoveredPlan Δ (V.reindex ss τ) o
                     (V.swap-right {Θ = Θ} {ss = ss} V.con ReducesTo-refl-DataCon rY rT hVar hNoCyc hNoStr hSwap p))
          }
      goSwapR _ _ _ _ _ = Nothing
  ... | _ | _ = Nothing
  -- 5. Fallback for unsupported/stuck equations
  discoverIndexPlan (suc _) _ _ = Nothing

------------------------------------------------------------------------
-- 4. Soundness Extraction from Discovered Plans

@0 discovered-solved-complete :
  ∀ {@0 α : Scope Name} {@0 r : RScope Name}
    {Γ : Context α} {e : TelescopicEq α r}
    (dp : DiscoveredPlan Γ e) →
  dpOutcome dp ≡ SO_Solved →
  Above (V.Result (sing sig) Γ e (dpCtx dp) (dpSubst dp))
discovered-solved-complete (mkDiscoveredPlan _ _ SO_Solved p) refl =
  structuralSolved-unify-complete p
discovered-solved-complete (mkDiscoveredPlan _ _ SO_Conflict _) ()
discovered-solved-complete (mkDiscoveredPlan _ _ SO_Stuck _) ()

@0 discovered-conflict-complete :
  ∀ {@0 α : Scope Name} {@0 r : RScope Name}
    {Γ : Context α} {e : TelescopicEq α r}
    (dp : DiscoveredPlan Γ e) →
  dpOutcome dp ≡ SO_Conflict →
  Conflict (sing sig) Γ e
discovered-conflict-complete (mkDiscoveredPlan _ _ SO_Conflict p) refl =
  structuralConflict-unify-complete (_ , _ , _ , p)
discovered-conflict-complete (mkDiscoveredPlan _ _ SO_Solved _) ()
discovered-conflict-complete (mkDiscoveredPlan _ _ SO_Stuck _) ()
