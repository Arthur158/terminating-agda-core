{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Raw
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-cons-weaken)
open import Agda.Core.Metatheory.CoreSubjectReduction using (substTerm-SNil-id)
open import Agda.Core.Rules.Termination using (OLe)
import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.SpineReplay using (Same; apps; both; compose; equal; choose)
open import Agda.Core.Metatheory.ErasureCorrectness
  using (EvalC; EvCAppBeta; EvCLam; EvCDataCon; EvCAnn; EvCLet)
import Agda.Core.Metatheory.BranchingRankAudit as T
open import Agda.Core.Metatheory.TreeFieldAudit
open import Agda.Core.Metatheory.ConsumerTrace using (Trace; observe; sound; path)
open import Agda.Core.Metatheory.FieldExecution using (module Model)
open import Agda.Core.Checkers.TypeCheck using (checkType)
open import Agda.Core.TCM.TCM using (runTCM; MkTCEnv)
open import Agda.Core.Metatheory.AuditSupport using (ok; fuel)

module Agda.Core.Metatheory.ComputedFieldAudit where

private
  instance
    @0 ig : Globals
    ig = T.audit-globals
    @0 sig : Signature
    sig = T.sig

open T using (grow; numeral; leaf-tree; limit; run; Exact)

opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings T.sig T.grow
    T.run T.runTree T.limit T.lim T.N T.Tree T.z T.s T.numeral T.leaf-tree T.leafC

  @0 alias : Term mempty
  alias = TLet "g" grow (TVar (⟨ "g" ⟩ inHere))

  @0 let-same : Same grow alias
  let-same = both EvCLet (λ where (EvCLet e) → e)

  @0 via-let : R.Field Nothing alias (Input id)
  via-let = R.replace let-same original

  @0 motive : ∀ {@0 α} → Type α
  motive = El levelSort (TPi QOmega "x" (El levelSort (TData T.N TSNil TSNil))
    (El levelSort (TData T.Tree TSNil TSNil)))

  @0 constant : Term mempty
  constant = TLam "x" (weakenTerm (subBindDrop subRefl) leaf-tree)

  @0 strictly-smaller : R.smaller Nothing constant
  strictly-smaller [] _ (_ , EvCLam , ())
  strictly-smaller (u ∷ []) _ (_ , EvCAppBeta EvCLam EvCDataCon , leaf) = T.B.edge (T.choose _)
  strictly-smaller (u ∷ v ∷ xs) _ (_ , e , _) with extra {TApp constant u} {v}
    (λ where (EvCAppBeta EvCLam ())) xs e
  ... | ()

  @0 wrong-depth : R.Field Nothing constant (Input id) → ⊥
  wrong-depth h with R.Field.produces h (pick 1)
  ... | _ , EvCAppBeta EvCLam EvCDataCon , ()

  @0 at-zero : R.Field Nothing constant (Input (λ _ → zero))
  at-zero = R.field-ok strictly-smaller λ where
    (pick n) → _ , EvCAppBeta EvCLam EvCDataCon , leaf

  @0 options : Term mempty → Term mempty → Branches mempty T.N (Globals.AllNameCon ig T.N)
  options l r = BsCons (BBranch (sing T.z) (sing []) l)
    (BsCons (BBranch (sing T.s) (sing (Erased "f" ∷ [])) (weakenTerm (subBindDrop subRefl) r)) BsNil)

  @0 dispatch : Term mempty → Term mempty → Term mempty → Term mempty
  dispatch t l r = TCase {x = "i"} T.N (sing []) t (options l r) motive

  @0 pick-arm : ∀ {A : Set} → Nat → A → A → A
  pick-arm zero l _ = l
  pick-arm (suc _) _ r = r

  @0 selected : ∀ t l r k → EvalC t (numeral k) → Same (dispatch t l r) (pick-arm k l r)
  selected t l r zero e = compose
    (choose {y = "i"} {d = T.N} {r = sing []} {m = motive} {bs = options l r}
      {c = T.z} {fields = TSNil} {body = l} e refl)
    (equal (substTerm-SNil-id l))
  selected t l r (suc k) e = compose
    (choose {y = "i"} {d = T.N} {r = sing []} {m = motive} {bs = options l r}
      {c = T.s} {fields = TSCons (numeral k) TSNil}
      {body = weakenTerm (subBindDrop subRefl) r} e refl)
    (equal (trans (substTerm-cons-weaken {y = "f"} SNil (numeral k) r) (substTerm-SNil-id r)))

  -- Both branches may be computed functions with different result heights.
  @0 via-case : ∀ {t l r h j} k → EvalC t (numeral k) →
    R.Field Nothing l (Input h) → R.Field Nothing r (Input j) →
    R.Field Nothing (dispatch t l r) (Input (pick-arm k h j))
  via-case {t} {l} {r} zero e p q =
    let w = selected t l r zero e in R.replace (both (Same.backward w) (Same.forward w)) p
  via-case {t} {l} {r} (suc k) e p q =
    let w = selected t l r (suc k) e in R.replace (both (Same.backward w) (Same.forward w)) q

  @0 let-result : ∀ n → Exact (run (limit alias) n) n
  let-result n = sound (observe via-let n)

  @0 height : Nat → Nat → Nat
  height k = pick-arm k (λ _ → zero) id

  @0 case-trace : ∀ {t} k → EvalC t (numeral k) → ∀ n →
    Trace n (limit (dispatch t constant alias)) (suc (height k n)) (height k n)
  case-trace k e = observe (via-case k e at-zero via-let)

  @0 case-result : ∀ {t} k → EvalC t (numeral k) → ∀ n →
    Exact (run (limit (dispatch t constant alias)) n) (height k n)
  case-result k e n = sound (case-trace k e n)

  @0 measured-case : ∀ k n →
    T.M.SatMat (T.matrix OLe) (T.vector (Just (height k n))) (T.vector Nothing)
  measured-case zero = measured (via-case zero EvCDataCon at-zero via-let)
  measured-case (suc k) = measured (via-case (suc k) EvCDataCon at-zero via-let)

  @0 case-path : ∀ {t} k → EvalC t (numeral k) → ∀ n →
    Model.K.Steps (height k) (suc (height k n)) (Nothing , n) (Just zero , n)
  case-path k e n = fst (path (via-case k e at-zero via-let) (case-trace k e n))

  @0 tag : Nat → Term mempty
  tag k = TAnn (numeral k) (El levelSort (TData T.N TSNil TSNil))

  @0 short : Trace 2 (limit (dispatch (tag 0) constant alias)) 1 0
  short = case-trace 0 (EvCAnn EvCDataCon) 2

  @0 long : Trace 2 (limit (dispatch (tag 1) constant alias)) 3 2
  long = case-trace 1 (EvCAnn EvCDataCon) 2

  @0 checked : Nat → Set
  checked k = ok (runTCM (checkType CtxEmpty
    (run (limit (dispatch (tag k) constant alias)) 2) levelType) (MkTCEnv (sing sig) (fuel 48)))

  @0 zero-arm : checked 0
  zero-arm = tt

  @0 successor-arm : checked 1
  successor-arm = tt
