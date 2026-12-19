{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Haskell.Prim.Maybe using (maybe)
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.AuditSupport using (fuel; extract)
open import Agda.Core.Metatheory.BranchingRankAudit using
  (audit-raw; audit-globals; sig; checked; N; z; s; numeral; grow; child; Tree; leafC; leaf-tree)
open import Agda.Core.Metatheory.SignatureTerminationAudit using (accepted)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCDataCon)
open import Agda.Core.Metatheory.CheckerCompleteness using (_≤F_)
import Agda.Core.Metatheory.FiniteCases as FC
import Agda.Core.Metatheory.ConstructorRanks as H
import Agda.Core.Metatheory.FiniteInputs as FI
import Agda.Core.Metatheory.UnaryTermination as U

module Agda.Core.Metatheory.UnaryTerminationAudit where

private
  instance
    @0 ig : Globals
    ig = audit-globals
  open module @0 G = Globals ig
  @0 ε : Scope Name
  ε = mempty

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings
  @0 name : NameIn defScope
  name = ⟨ "grow" ⟩ (Zero ⟨ IsZero refl ⟩)

module @0 Run = U.Run audit-raw {{sig}} N name
module @0 C = Run.Checked (fuel 32) checked accepted
module @0 D = Run.D

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings SC.listToRScope sig checked N z s name grow child
    D.enter D.extend FC.present D.skip Tree leafC leaf-tree numeral extScope extendSizeEnvR lookupSizeEnv rScopeVars

  -- Inspect the stored definition itself. The check receives no branch
  -- witnesses, no decreasing argument proof and no trace of grow.
  @0 automatic : C.Total
  automatic = extract (maybe (Left "not recognized") Right C.certify) tt

  @0 number : ∀ n → D.Tree (numeral n) n
  number zero = D.node EvCDataCon D.nil
  number (suc n) = D.node EvCDataCon (D.cons (number n) D.nil)

  @0 all-depths : ∀ n → FI.Data (child n)
  all-depths n = automatic (numeral n) (n , number n)

  -- The stored graph must not authorize an unchanged self-call.
  @0 unchanged : C.B.inspect (SEExtend {x = "x"} (unitRow Zero (Suc Zero)) SEEmpty) []
    (TApp (TDef name) (TVar (⟨ "x" ⟩ inHere))) ≡ Nothing
  unchanged = refl

  @0 other-family : D.inspect leaf-tree ≡ Nothing
  other-family = refl

  @0 pred′ : ∀ {α} → Term α → Term α
  pred′ e = TCase {x = "m"} N (sing []) e
    (BsCons (BBranch (sing z) (sing []) (TDataCon {d = N} z TSNil))
      (BsCons (BBranch (sing s) (sing (Erased "f" ∷ [])) (TVar (⟨ "f" ⟩ inHere))) BsNil))
    (El (STyp TLZero) (TData N TSNil TSNil))

  @0 twice : Term (ε ▸ "x")
  twice = pred′ (pred′ (TVar (⟨ "x" ⟩ inHere)))

  @0 recognized : D.Expr twice
  recognized = extract (maybe (Left "bad case") Right (D.inspect twice)) tt

  @0 nested : ∀ n → D.Value (substTerm (SNil ▹ "x" ↦ numeral n) twice)
  nested n = D.close (SNil ▹ "x" ↦ numeral n)
    (D.extend {θ = SNil} {x = "x"} D.empty (n , number n)) twice recognized

  @0 zero-result : fst (nested 0) ≡ 0
  zero-result = refl

  @0 one-result : fst (nested 1) ≡ 0
  one-result = refl

  @0 two-removed : ∀ n → fst (nested (suc (suc n))) ≡ n
  two-removed zero = refl
  two-removed (suc n) = refl

  @0 missing-arm : Term ε
  missing-arm = TCase {x = "m"} N (sing []) (numeral 0)
    (BsCons (BBranch (sing z) (sing []) (numeral 0))
      (BsCons (BAbsurd (sing s) (sing (Erased "f" ∷ []))) BsNil))
    (El (STyp TLZero) (TData N TSNil TSNil))

  @0 rejects-absurd : D.inspect missing-arm ≡ Nothing
  rejects-absurd = refl

-- A concrete bound for full traversal, including all recursive fields.
@0 eventual : ∀ n → Σ[ bound ∈ Fuel ] ∀ fl → bound ≤F fl →
  H.scan fl (child n) ≡ Just (all-depths n)
eventual n = H.cost (snd (all-depths n)) , λ fl le → H.complete (snd (all-depths n)) le
