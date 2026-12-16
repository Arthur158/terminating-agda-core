{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj)
open import Agda.Core.Metatheory.CheckedReduction using (evaluate; lookup-result)
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)
open import Agda.Core.Metatheory.CheckerCompleteness using
  (_≤F_; FLeMore; maxFuel; fLe-maxL; fLe-maxR; fLe-trans)
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvalC; EvCLam; EvCDataCon; EvCRecCon; EvCLit; EvCData; EvCRec; EvCPi;
   EvCSort; EvCLevel; EvCLZero; EvCLSuc; EvCLMax; EvCPrimTy;
   EvCDefNone; EvCDefSome; EvCAppBeta; EvCProjRec; EvCCaseBranch; EvCAnn; EvCLet)

module Agda.Core.Metatheory.EvaluationFuel
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  open module @0 G = Globals globals
  variable
    t u : Term mempty

-- One layer of fuel is consumed per level of the derivation. Sibling
-- computations each receive the same remainder.
@0 cost : EvalC t u → Fuel
cost (EvCDefSome _ p) = More {{cost p}}
cost (EvCAnn p) = More {{cost p}}
cost (EvCLet p) = More {{cost p}}
cost (EvCAppBeta p q) = More {{maxFuel (cost p) (cost q)}}
cost (EvCProjRec p q) = More {{maxFuel (cost p) (cost q)}}
cost (EvCCaseBranch p _ q) = More {{maxFuel (cost p) (cost q)}}
cost _ = More {{None}}

private
  @0 lookup-at : ∀ {A : Set} {m n : Maybe A} (eq : m ≡ n) → lookup-result m ≡ (n , eq)
  lookup-at refl = refl

@0 complete : (p : EvalC t u) {fl : Fuel} → cost p ≤F fl →
  evaluate fl t ≡ Just (u , p)
complete EvCLam (FLeMore _) = refl
complete EvCDataCon (FLeMore _) = refl
complete EvCRecCon (FLeMore _) = refl
complete EvCLit (FLeMore _) = refl
complete EvCData (FLeMore _) = refl
complete EvCRec (FLeMore _) = refl
complete EvCPi (FLeMore _) = refl
complete EvCSort (FLeMore _) = refl
complete EvCLevel (FLeMore _) = refl
complete EvCLZero (FLeMore _) = refl
complete EvCLSuc (FLeMore _) = refl
complete EvCLMax (FLeMore _) = refl
complete EvCPrimTy (FLeMore _) = refl
complete (EvCDefNone eq) (FLeMore _) rewrite lookup-at eq = refl
complete (EvCDefSome eq p) (FLeMore le) rewrite lookup-at eq | complete p le = refl
complete (EvCAnn p) (FLeMore le) rewrite complete p le = refl
complete (EvCLet p) (FLeMore le) rewrite complete p le = refl
complete (EvCAppBeta p q) (FLeMore le)
  rewrite complete p (fLe-trans (fLe-maxL (cost p) (cost q)) le)
        | complete q (fLe-trans (fLe-maxR (cost p) (cost q)) le) = refl
complete (EvCProjRec {rn = rn} p q) (FLeMore le)
  rewrite complete p (fLe-trans (fLe-maxL (cost p) (cost q)) le)
  with decNamesIn rn rn
... | False ⟨ neq ⟩ = ⊥-elim (neq refl)
... | True ⟨ refl ⟩ rewrite complete q (fLe-trans (fLe-maxR (cost p) (cost q)) le) = refl
complete (EvCCaseBranch {d = d} p eq q) (FLeMore le)
  rewrite complete p (fLe-trans (fLe-maxL (cost p) (cost q)) le)
  with decNamesIn d d
... | False ⟨ neq ⟩ = ⊥-elim (neq refl)
... | True ⟨ refl ⟩ rewrite lookup-at eq
                         | complete q (fLe-trans (fLe-maxR (cost p) (cost q)) le) = refl

-- At a common budget both derivations are returned by the same function.
-- Keeping the dependent pair also identifies their evaluation witnesses.
@0 unique-result : ∀ {v} (p : EvalC t u) (q : EvalC t v) →
  _≡_ {A = Σ[ w ∈ Term mempty ] EvalC t w} (u , p) (v , q)
unique-result p q = just-inj
  (trans (sym (complete p (fLe-maxL (cost p) (cost q))))
              (complete q (fLe-maxR (cost p) (cost q))))
