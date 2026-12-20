{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Metatheory.SpineReplay using (Same; both; annotation; choose)
open import Agda.Core.Metatheory.CheckedReduction using (evaluate; lookup-result)
open import Agda.Core.Metatheory.ErasureCorrectness using
  (EvCLet; EvCAppBeta; EvalC-det)

-- Keep the budget for computing scrutinees and function heads separate
-- from the number of wrappers removed before recognizing a primitive.
module Agda.Core.Metatheory.FieldSearch
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

Closed = Term mempty
@0 Step : Closed → Set
Step t = Σ[ u ∈ Closed ] Same t u

@0 expose : Fuel → (t : Closed) → Maybe (Step t)
expose fl (TAnn t a) = Just (t , annotation)
expose fl (TLet x a b) = Just (substTerm (SNil ▹ x ↦ a) b ,
  both (λ where (EvCLet p) → p) EvCLet)
expose fl (TApp f a) with evaluate fl f
... | Just (TLam x b , e) = Just (substTerm (SNil ▹ x ↦ a) b ,
  both (λ where (EvCAppBeta q p) → cancel q p) (EvCAppBeta e))
  where
  open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC)
  @0 cancel : ∀ {y} {c : Term (mempty ▸ y)} {v} → EvalC f (TLam y c) →
    EvalC (substTerm (SNil ▹ y ↦ a) c) v → EvalC (substTerm (SNil ▹ x ↦ a) b) v
  cancel q p with EvalC-det e q
  ... | refl = p
... | _ = Nothing
expose fl (TCase {x = x} d r t bs m) with evaluate fl t
... | Just (TDataCon {d = e} c us , p) with decNamesIn d e
...   | False ⟨ _ ⟩ = Nothing
...   | True ⟨ refl ⟩ with lookup-result (lookupBranch bs c)
...     | Nothing , _ = Nothing
...     | Just (rf , b) , eq = Just (substTerm (extSubst SNil us) b ,
  choose {y = x} {d = d} {r = r} {m = m} {bs = bs} {c = c} {fields = us} {body = b} p eq)
expose fl (TCase _ _ _ _ _) | _ = Nothing
expose _ _ = Nothing

module Search (@0 P : Closed → Set) (@0 base : (t : Closed) → Maybe (P t))
  (@0 replay : ∀ {t u} → Same t u → P u → P t) (@0 fl : Fuel) where

  @0 infer : Nat → (t : Closed) → Maybe (P t)
  infer zero t = base t
  infer (suc n) t with base t
  ... | Just p = Just p
  ... | Nothing with expose fl t
  ...   | Nothing = Nothing
  ...   | Just (u , e) = do
    p ← infer n u
    Just (replay e p)

  -- Increasing wrapper depth at fixed evaluator fuel preserves the
  -- actual certificate, including the inferred height function.
  @0 stable : ∀ n t {p} → infer n t ≡ Just p → infer (suc n) t ≡ Just p
  stable zero t eq with base t
  ... | Just _ = eq
  ... | Nothing with eq
  ...   | ()
  stable (suc n) t eq with base t
  ... | Just _ = eq
  ... | Nothing with expose fl t
  ...   | Nothing with eq
  ...     | ()
  stable (suc n) t eq | Nothing | Just (u , e) with lookup-result (infer n u)
  ... | Nothing , miss rewrite miss with eq
  ...   | ()
  stable (suc n) t eq | Nothing | Just (u , e) | Just p , hit rewrite hit | stable n u hit = eq

  @0 Found : Nat → Closed → Set
  Found n t = Σ[ p ∈ P t ] infer n t ≡ Just p

  -- A route may pass a recognizable primitive before its endpoint.
  -- Early success is sufficient in that case.
  data Route : Nat → Closed → Set where
    here : ∀ {t p n} → base t ≡ Just p → Route n t
    next : ∀ {t u n e} → expose fl t ≡ Just (u , e) → Route n u → Route (suc n) t

  @0 complete : ∀ {n t} → Route n t → Found n t
  complete {zero} (here hit) = _ , hit
  complete {suc n} (here hit) rewrite hit = _ , refl
  complete {t = t} (next hit r) with base t
  ... | Just p = p , refl
  ... | Nothing with complete r
  ...   | p , eq rewrite hit | eq = _ , refl

  @0 route : ∀ n t → Found n t → Route n t
  route zero t (_ , hit) = here hit
  route (suc n) t (p , eq) with lookup-result (base t)
  ... | Just q , hit = here hit
  ... | Nothing , miss rewrite miss with lookup-result (expose fl t)
  ...   | Nothing , no rewrite no with eq
  ...     | ()
  route (suc n) t (p , eq) | Nothing , miss | Just (u , e) , hit
    rewrite hit with lookup-result (infer n u)
  ... | Just q , ok = next hit (route n u (q , ok))
  ... | Nothing , bad rewrite bad with eq
  ...   | ()
