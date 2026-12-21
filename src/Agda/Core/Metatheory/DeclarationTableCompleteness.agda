{-# OPTIONS --erasure #-}

-- | Dependent declaration-table completeness for production `Checkers.ScopeCheck`.
--
-- Lifts individual declaration completeness (`ContextCompleteness`,
-- `DeclarationCompleteness`) across all six dependent scope-indexed
-- table traversals in `Checkers.ScopeCheck.Scoped`:
--   - `checkAllDatas`
--   - `checkAllDefRanks`
--   - `checkDataCons`
--   - `checkAllCons`
--   - `checkAllRecs`
--   - `checkAllDefs`
-- plus `checkAllDefCalls`, empty-scope positivity-rank constancy
-- (`computePosRanks`), and empty-scope termination checking
-- (`checkWfTermination`).
--
-- All inductions preserve exact `Singleton α` / `Singleton rα` scopes
-- and arbitrary name embeddings `f : NameIn α → ...` / `NameInR rα → ...`
-- without converting dependent tables to untyped lists.
module Agda.Core.Metatheory.DeclarationTableCompleteness where

open import Haskell.Prelude hiding (All; Any)

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Positivity
open import Agda.Core.Rules.Termination
open import Agda.Core.TCM.TCM
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Checkers.WellFormed
open import Agda.Core.Checkers.Positivity
open import Agda.Core.Checkers.Termination
import Agda.Core.Checkers.ScopeCheck as SC

open import Agda.Core.Metatheory.SignatureEventual
open InSig
open import Agda.Core.Metatheory.ContextCompleteness
open import Agda.Core.Metatheory.DeclarationCompleteness

module ForRaw (rs : RawSignature) where
  private
    instance
      ig : Globals
      ig = SC.buildGlobals rs

  open Globals ig
  open SC.Scoped rs public

  opaque
    unfolding ScopeThings RScope
              SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
              scopeZeros
              collectAllDefPosEdges collectDataSynPosEdges
              collectAllDataSynPosEdges collectAllRecSynPosEdges
              collectDataPosEdges collectAllDataPosEdges collectAllRecPosEdges
              checkAllDatas checkAllDefRanks checkDataCons checkAllCons
              checkAllRecs checkAllDefs
              collectAllDefCalls checkAllDefCalls

    ------------------------------------------------------------------------
    -- 1. Bridge from `EvTCM` (in `Signature`) to `EventuallyEither` (in `Fuel`)

    private
      @0 evTCM-to-either :
        ∀ {@0 sig : Signature} {A : Set} (m : TCM {{sig = sig}} A) →
        EvTCM {{sig = sig}} (sing sig) m →
        EventuallyEither (λ fl → runTCM {{sig = sig}} m (MkTCEnv {{sig = sig}} (sing sig) fl))
      evTCM-to-either {sig = sig} _ (fl₀ , ok) =
        fl₀ , λ fl le →
          let (v , eq) = ok fl (to≤F {{sig = sig}} le)
          in v , eq

    ------------------------------------------------------------------------
    -- 2. Datatype table completeness (`checkAllDatas`)

    @0 checkAllDatas-complete :
      ∀ (sig : Signature) {@0 α : Scope Name} (s : Singleton α)
      (f : NameIn α → NameData) →
      (∀ (y : NameIn α) → CoveredDatatype {{sig = sig}} (sing sig) (f y)) →
      EventuallyEither (λ fl → checkAllDatas sig fl s f)
    checkAllDatas-complete _ ([] ⟨ refl ⟩) _ _ =
      ev-const WDTNil
    checkAllDatas-complete sig ((Erased x ∷ s) ⟨ refl ⟩) f cov =
      ev-ap (ev-map WDTCons
        (evTCM-to-either {sig = sig} (checkWfDatatype {{sig = sig}} (f (⟨ x ⟩ inHere)))
          (checkWfDatatype-complete {{sig = sig}} (f (⟨ x ⟩ inHere)) (cov (⟨ x ⟩ inHere)))))
        (checkAllDatas-complete sig (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
          (λ y → cov (⟨ proj₁ y ⟩ inThere (proj₂ y))))

    ------------------------------------------------------------------------
    -- 3. Definition positivity-rank table completeness (`checkAllDefRanks`)

    @0 checkAllDefRanks-complete :
      ∀ (sig : Signature) (pr : PosRanks) {@0 α : Scope Name} (s : Singleton α)
      (f : NameIn α → NameIn defScope) →
      (∀ (y : NameIn α) → CoveredDefRank {{sig = sig}} (sing sig) pr (f y)) →
      EventuallyEither (λ fl → checkAllDefRanks sig fl pr s f)
    checkAllDefRanks-complete _ _ ([] ⟨ refl ⟩) _ _ =
      ev-const WDRTNil
    checkAllDefRanks-complete sig pr ((Erased x ∷ s) ⟨ refl ⟩) f cov =
      ev-ap (ev-map WDRTCons
        (evTCM-to-either {sig = sig} (checkWfDefRank {{sig = sig}} pr (f (⟨ x ⟩ inHere)))
          (checkWfDefRank-complete {{sig = sig}} {rs = sing sig} pr (f (⟨ x ⟩ inHere)) (cov (⟨ x ⟩ inHere)))))
        (checkAllDefRanks-complete sig pr (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
          (λ y → cov (⟨ proj₁ y ⟩ inThere (proj₂ y))))

    ------------------------------------------------------------------------
    -- 4. Per-datatype constructor table completeness (`checkDataCons`)

    @0 checkDataCons-complete :
      ∀ (sig : Signature) (pr : PosRanks) (d : NameData) {@0 rα : RScope Name} (s : Singleton rα)
      (f : NameInR rα → NameDataCon d) →
      (∀ (y : NameInR rα) → CoveredDataConstructor {{sig = sig}} (sing sig) pr d (f y)) →
      EventuallyEither (λ fl → checkDataCons sig fl pr d s f)
    checkDataCons-complete _ _ _ ([] ⟨ refl ⟩) _ _ =
      ev-const WCTNil
    checkDataCons-complete sig pr d ((Erased x ∷ s) ⟨ refl ⟩) f cov =
      ev-ap (ev-map WCTCons
        (evTCM-to-either {sig = sig} (checkWfDataConstructor {{sig = sig}} pr d (f (⟨ x ⟩ inRHere)))
          (checkWfDataConstructor-complete {{sig = sig}} pr d (f (⟨ x ⟩ inRHere)) (cov (⟨ x ⟩ inRHere)))))
        (checkDataCons-complete sig pr d (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inRThere (proj₂ y)))
          (λ y → cov (⟨ proj₁ y ⟩ inRThere (proj₂ y))))

    ------------------------------------------------------------------------
    -- 5. All-datatypes constructor table completeness (`checkAllCons`)

    @0 checkAllCons-complete :
      ∀ (sig : Signature) (pr : PosRanks) {@0 α : Scope Name} (s : Singleton α)
      (f : NameIn α → NameData) →
      (∀ (y : NameIn α) (c : NameDataCon (f y)) →
         CoveredDataConstructor {{sig = sig}} (sing sig) pr (f y) c) →
      EventuallyEither (λ fl → checkAllCons sig fl pr s f)
    checkAllCons-complete _ _ ([] ⟨ refl ⟩) _ _ =
      ev-const WACTNil
    checkAllCons-complete sig pr ((Erased x ∷ s) ⟨ refl ⟩) f cov =
      let d = f (⟨ x ⟩ inHere)
      in ev-ap (ev-map WACTCons
           (checkDataCons-complete sig pr d (singDataCons d) id (cov (⟨ x ⟩ inHere))))
           (checkAllCons-complete sig pr (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
             (λ y c → cov (⟨ proj₁ y ⟩ inThere (proj₂ y)) c))

    ------------------------------------------------------------------------
    -- 6. Record table completeness (`checkAllRecs`)

    @0 checkAllRecs-complete :
      ∀ (sig : Signature) (pr : PosRanks) {@0 α : Scope Name} (s : Singleton α)
      (f : NameIn α → NameRec) →
      (∀ (y : NameIn α) → CoveredRecord {{sig = sig}} (sing sig) pr (f y)) →
      EventuallyEither (λ fl → checkAllRecs sig fl pr s f)
    checkAllRecs-complete _ _ ([] ⟨ refl ⟩) _ _ =
      ev-const WRTNil
    checkAllRecs-complete sig pr ((Erased x ∷ s) ⟨ refl ⟩) f cov =
      ev-ap (ev-map WRTCons
        (evTCM-to-either {sig = sig} (checkWfRecord {{sig = sig}} pr (f (⟨ x ⟩ inHere)))
          (checkWfRecord-complete {{sig = sig}} pr (f (⟨ x ⟩ inHere)) (cov (⟨ x ⟩ inHere)))))
        (checkAllRecs-complete sig pr (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
          (λ y → cov (⟨ proj₁ y ⟩ inThere (proj₂ y))))

    ------------------------------------------------------------------------
    -- 7. Definition table completeness (`checkAllDefs`)

    @0 checkAllDefs-complete :
      ∀ (sig : Signature) {@0 α : Scope Name} (s : Singleton α)
      (f : NameIn α → NameIn defScope) →
      (∀ (y : NameIn α) → CoveredDef {{sig = sig}} (sing sig) (f y)) →
      EventuallyEither (λ fl → checkAllDefs sig fl s f)
    checkAllDefs-complete _ ([] ⟨ refl ⟩) _ _ =
      ev-const WDFTNil
    checkAllDefs-complete sig ((Erased x ∷ s) ⟨ refl ⟩) f cov =
      ev-ap (ev-map WDFTCons
        (evTCM-to-either {sig = sig} (checkWfDef {{sig = sig}} (f (⟨ x ⟩ inHere)))
          (checkWfDef-complete {{sig = sig}} (f (⟨ x ⟩ inHere)) (cov (⟨ x ⟩ inHere)))))
        (checkAllDefs-complete sig (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
          (λ y → cov (⟨ proj₁ y ⟩ inThere (proj₂ y))))

    ------------------------------------------------------------------------
    -- 8. Termination call-check table completeness (`checkAllDefCalls`)

    @0 checkAllDefCalls-complete :
      ∀ (sig : Signature) (g : List (CallEdge {{sig = sig}}))
      {@0 α : Scope Name} (s : Singleton α)
      (f : NameIn α → NameIn defScope) →
      (∀ (y : NameIn α) → EvTCM {{sig = sig}} (sing sig) (checkDefCalls {{sig = sig}} g (f y))) →
      EventuallyEither (λ fl → checkAllDefCalls sig fl g s f)
    checkAllDefCalls-complete _ _ ([] ⟨ refl ⟩) _ _ =
      ev-const WTTNil
    checkAllDefCalls-complete sig g ((Erased x ∷ s) ⟨ refl ⟩) f cov =
      ev-ap (ev-map WTTCons
        (evTCM-to-either {sig = sig} (checkDefCalls {{sig = sig}} g (f (⟨ x ⟩ inHere)))
          (cov (⟨ x ⟩ inHere))))
        (checkAllDefCalls-complete sig g (s ⟨ refl ⟩) (λ y → f (⟨ proj₁ y ⟩ inThere (proj₂ y)))
          (λ y → cov (⟨ proj₁ y ⟩ inThere (proj₂ y))))

------------------------------------------------------------------------
-- 9. Unconditional empty-signature positivity ranks & termination

module EmptyRaw where
  emptyRS : RawSignature
  emptyRS = MkRawSignature [] [] []

  open ForRaw emptyRS

  private
    instance
      igEmpty : Globals
      igEmpty = SC.buildGlobals emptyRS

  opaque
    unfolding ScopeThings RScope
              SC.listToScope SC.listToRScope SC.singListScope SC.singListRScope
              scopeZeros
              collectAllDefPosEdges collectDataSynPosEdges
              collectAllDataSynPosEdges collectAllRecSynPosEdges
              collectDataPosEdges collectAllDataPosEdges collectAllRecPosEdges
              collectAllDefCalls checkAllDefCalls

    -- For the empty signature, `computePosRanks` returns the exact constant
    -- `MkPosRanks [] [] []` at EVERY fuel budget (including `None`).
    @0 computePosRanks-empty-val :
      ∀ (sig : Signature) →
      EventuallyValue (computePosRanks sig) (MkPosRanks [] [] [])
    computePosRanks-empty-val _ = None , λ _ _ → refl

    -- For the empty signature, `checkWfTermination` succeeds at every fuel
    -- budget `fl ≥ More {{None}}` (1 step for `closeGraphF []`).
    @0 checkWfTermination-empty-complete :
      ∀ (sig : Signature) →
      EventuallyEither (checkWfTermination sig)
    checkWfTermination-empty-complete sig =
      More {{None}} , λ where
        (More {{fl}}) (flMore _) →
          MkWfTermination [] WTTNil refl refl , refl
