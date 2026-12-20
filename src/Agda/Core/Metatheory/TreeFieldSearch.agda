{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Raw
open import Agda.Core.Rules.Typing
open import Agda.Core.Metatheory.CoreTypingMetatheory using (just-inj)
open import Agda.Core.Checkers.Converter using (synEqTerm)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.SpineReplay using (Same; both; forward; backward)
open import Agda.Core.Metatheory.ConsumerTrace using (Trace; observe; sound; path)
open import Agda.Core.Metatheory.FieldExecution using (module Model)
open import Agda.Core.Metatheory.FieldSearch using (module Search)
open import Agda.Core.Metatheory.TreeFieldAudit
import Agda.Core.Metatheory.BranchingRankAudit as T
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCAppBeta; EvCLam; EvCDataCon)
import Agda.Core.Checkers.ScopeCheck as SC

module Agda.Core.Metatheory.TreeFieldSearch where

private
  instance
    @0 ig : Globals
    ig = T.audit-globals
    @0 sig : Signature
    sig = T.sig

open T using (limit; run; Exact)

@0 Evidence : Term mempty → Set
Evidence f = Σ[ h ∈ (Nat → Nat) ] R.Field Nothing f (Input h)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings T.Tree T.leaf-tree T.leafC T.step-tree T.stepC T.grow T.child

  -- Shortness covers arbitrary arguments. The exact height and recursive
  -- rank witness are only required for the consumer’s numeral inputs.
  @0 Body : ∀ {@0 x} → Term (mempty ▸ x) → Set
  Body {x} b = Σ[ h ∈ (Nat → Nat) ]
    ((∀ u v → EvalC (substTerm (SNil ▹ x ↦ u) b) v → Short v) ×
     (∀ n → R.Rank (substTerm (SNil ▹ x ↦ T.numeral n) b) [] (Just (h n))))

  @0 node : ∀ {@0 x} → Term (mempty ▸ x) → Term (mempty ▸ x)
  node b = TDataCon {d = T.Tree} T.stepC (TSCons b TSNil)

  @0 wrap-step : ∀ {@0 x} {b : Term (mempty ▸ x)} → Body b →
    Body (node b)
  wrap-step (h , _ , rank) = (λ n → suc (h n)) ,
    (λ where _ _ EvCDataCon → successor _) ,
    λ n → let (_ , e , w) = rank n in _ , EvCDataCon , step e w

  @0 analyze : ∀ {@0 x} (b : Term (mempty ▸ x)) → Maybe (Body b)
  analyze {x} (TDataCon {d = d} c us) with decNamesIn d T.Tree
  ... | False ⟨ _ ⟩ = Nothing
  ... | True ⟨ refl ⟩ with decNamesInR c T.stepC
  ...   | True ⟨ refl ⟩ with us
  ...     | TSCons b TSNil = do
    p ← analyze b
    Just (wrap-step {x} {b} p)
  analyze {x} (TDataCon c us) | True ⟨ refl ⟩ | False ⟨ _ ⟩ with decNamesInR c T.leafC
  ... | False ⟨ _ ⟩ = Nothing
  ... | True ⟨ refl ⟩ with us
  ...   | TSNil = Just ((λ _ → zero) , (λ where _ _ EvCDataCon → zero-tree) ,
    λ _ → _ , EvCDataCon , leaf)
  analyze {x} b with synEqTerm b (TApp (weakenTerm (subBindDrop subRefl) T.grow)
    (TVar (⟨ x ⟩ inHere)))
  ... | Just (Erased refl) = Just (id , (λ _ _ → output) , finite)
  ... | Nothing = Nothing

  @0 abstract-field : ∀ {@0 x} {b : Term (mempty ▸ x)} → Body b → Evidence (TLam x b)
  abstract-field {x} {b} (h , short , rank) = h , R.field-ok dec (λ where
    (pick n) → let (_ , e , w) = rank n in _ , EvCAppBeta EvCLam e , w)
    where
    @0 dec : R.smaller Nothing (TLam x b)
    dec [] _ (_ , EvCLam , ())
    dec (u ∷ []) i (v , EvCAppBeta EvCLam e , w) = lower v i (short u v e) w
    dec (u ∷ v ∷ xs) _ (_ , e , _) with extra {TApp (TLam x b) u} {v}
      (λ where (EvCAppBeta EvCLam p) → not-lambda (short u _ p)) xs e
    ... | ()

@0 recognize : (f : Term mempty) → Maybe (Evidence f)
recognize (TLam x b) = do
  p ← analyze b
  Just (abstract-field {x} {b} p)
recognize f with synEqTerm f T.grow
... | Just (Erased refl) = Just (id , original)
... | Nothing = Nothing

@0 replay : ∀ {f g} → Same f g → Evidence g → Evidence f
replay e (h , p) = h , R.replace (both (backward e) (forward e)) p

module Find (@0 fl : Fuel) = Search Evidence recognize replay fl

-- Search can ignore dead code. Check the entire application separately.
@0 Accepted : Term mempty → Nat → Set
Accepted f n = (CtxEmpty ⊢ run (limit f) n ∶ levelType) × Evidence f

@0 certify : Fuel → Fuel → Nat → (f : Term mempty) → (n : Nat) → Maybe (Accepted f n)
certify tc fl depth f n with runTCM (checkType CtxEmpty (run (limit f) n) levelType)
  (MkTCEnv (sing sig) tc)
... | Left _ = Nothing
... | Right d = do
  p ← Find.infer fl depth f
  Just (d , p)

@0 result : ∀ {f n} (p : Accepted f n) → Exact (run (limit f) n) (fst (snd p) n)
result {n = n} (_ , h , cert) = sound (observe cert n)

@0 calls : ∀ {f n} (p : Accepted f n) →
  let h = fst (snd p) in Model.K.Steps h (suc (h n)) (Nothing , n) (Just zero , n)
calls {n = n} (_ , h , cert) = fst (path cert (observe cert n))

-- All successful searches for a term agree pointwise, even when the
-- evaluator budgets or the wrapper depths differ.
@0 agree : ∀ {f} (p q : Evidence f) n → fst p n ≡ fst q n
agree {f} (h , p) (j , q) n with R.unique {t = f} {xs = T.numeral n ∷ []}
  functional (R.Field.produces p (pick n)) (R.Field.produces q (pick n))
... | eq = just-inj eq
