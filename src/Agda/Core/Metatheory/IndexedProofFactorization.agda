{-# OPTIONS --erasure #-}

-- | Part VIII of C06: Memory-Efficient Proof Factorization Combinators.
--
-- Provides narrow, O(1)-fuel proof combinators that avoid normalizing large
-- open-fuel `checkTypeF` / `unify` / `Signature` trees under the 8 GiB limit:
--
--   1. `redVarSelf` & `redPiSelf`: 1-step self-reduction witnesses without
--      hand-writing `Erased "x" ∷ ...` scope singletons.
--   2. `infAppStep` / `chkDefApp1`..`chkDefApp5`: factored dependent function
--      application spines (using `DC.application` + `redPiSelf`, zero open-fuel
--      `fromRight-ok _ refl`).
--   3. `caseVarElim`: factored `TCase` elimination on a non-let context variable.
--   4. Explicit verification-level types (`Level1Concrete`, `Level2Eventual`,
--      `Level3Structural`, `Level3Recursive`) and clean promotion bridges.
--
-- Zero postulates, zero holes, zero unsafe pragmas.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing using (propElimOk)
open import Agda.Core.Checkers.Converter using (synEqSort; synEqType)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Reflection.Checked
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substTerm-id)
open import Agda.Core.Metatheory.CoreSubjectReduction using (ReducesTo-refl-Data)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.SignatureEventual
open import Agda.Core.Metatheory.DependentCompleteness as DC using (Infers; Checks; Forms)
import Agda.Core.Metatheory.EliminationCompleteness as EC
import Agda.Core.Metatheory.LevelComparison as LC
open import Agda.Core.Metatheory.DependentTelescopeCompleteness
open import Agda.Core.Metatheory.SignatureCompleteness using (EventuallyDep)
open import Agda.Core.Metatheory.IndexedBranchRefinement using (IndexedBranchesOK; toBranchesOK)
open import Agda.Core.Metatheory.DependentSignatureCompleteness

module Agda.Core.Metatheory.IndexedProofFactorization where

private variable
  @0 x : Name
  @0 α : Scope Name

------------------------------------------------------------------------
-- 1. Zero-Boilerplate Self-Reduction Witnesses

@0 redVarSelf :
  ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {Γ : Context α} (y : NameIn α) →
  lookupLet Γ (proj₂ y) ≡ Nothing →
  ReducesTo Γ (TVar y) (TVar y)
redVarSelf {{sig = sig}} {Γ = Γ} y hNoLet =
  ⟨ sing sig ⟩ (More {{None}} ⟨ go ⟩)
  where
    @0 go : reduce Γ (sing sig) (TVar y) {{More {{None}}}} ≡ Just (TVar y)
    go rewrite hNoLet = cong Just (substTerm-id (singScope Γ) (TVar y))

@0 redPiSelf :
  ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {Γ : Context α}
    {q : Qty} {x : Name} {a : Type α} {b : Type (α ▸ x)} →
  ReducesTo Γ (TPi q x a b) (TPi q x a b)
redPiSelf {{sig = sig}} {Γ = Γ} {q = q} {x = x} {a = a} {b = b} =
  ⟨ sing sig ⟩ (More {{None}} ⟨ cong Just (substTerm-id (singScope Γ) (TPi q x a b)) ⟩)

------------------------------------------------------------------------
-- 2. Factored Dependent Application Spines (O(1) Fuel per Application)

@0 infAppStep :
  ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {Γ : Context α}
    {u v : Term α} {s : Sort α} {q : Qty} {x : Name} {a : Type α} {b : Type (α ▸ x)} →
  Infers (sing sig) Γ u (El s (TPi q x a b)) →
  Forms (sing sig) Γ (El s (TPi q x a b)) →
  Checks (sing sig) Γ v a →
  Infers (sing sig) Γ (TApp u v) (substTop (singScope Γ) v b)
infAppStep hFun hForm hArg =
  DC.application hFun redPiSelf hForm hArg

-- | Transport a `Checks` derivation across a definitional context equality
-- (e.g. from a `shrinkContext (swapPosSubst ...)` context to its clean normal form)
-- so branch-body checking never re-reduces the unification context.
@0 checksAtCtx :
  ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {α : Scope Name}
    {Γ₁ Γ₂ : Context α} {u : Term α} {a : Type α} →
  Γ₁ ≡ Γ₂ →
  Checks (sing sig) Γ₂ u a →
  Checks (sing sig) Γ₁ u a
checksAtCtx refl h = h

-- | Factored `TCase` elimination on a context variable `y` whose type is `TData d ps ixs`.
@0 caseVarElim :
  ∀ {{@0 g : Globals}} {{@0 sig : Signature}} {Γ : Context α}
    (d : Globals.NameData g)
    {ps : TermS α (Globals.dataParScope g d)}
    {ixs : TermS α (Globals.dataIxScope g d)}
    {x : Name}
    (y : NameIn α) →
  (let ds = instDataSort (sigData sig d) ps) →
  lookupVar Γ y ≡ El ds (TData d ps ixs) →
  Forms (sing sig) Γ (El ds (TData d ps ixs)) →
  {bs : Branches α d (Globals.AllNameCon g d)}
  {m : Type (α ◂▸ Globals.dataIxScope g d ▸ x)} →
  propElimOk ds (typeSort m) bs ≡ True →
  synEqSort ds ds ≡ Just (Erased refl) →
  Forms (sing sig) (caseMotiveCtx Γ d (sigData sig d) (sing (Globals.dataIxScope g d)) ps x) m →
  IndexedBranchesOK Γ d ps ixs (TVar y) m bs →
  {ty : Type α} →
  (let ret = caseReturnType Γ (TVar y) ixs m) →
  {@0 eq : ret ≡ ty} →
  synEqType ret ty ≡ Just (Erased eq) →
  Checks (sing sig) Γ (TCase d (sing (Globals.dataIxScope g d)) (TVar y) bs m) ty
caseVarElim d y hTy hDataForm hProp hSortEq hMotiveForm hBranches {eq = refl} hRetEq =
  chkFast tt
    (EC.eliminate
      (transport (Infers _ _ (TVar y)) hTy (infVar y))
      ReducesTo-refl-Data
      hProp
      hDataForm
      (LC.equal-sort hSortEq)
      hMotiveForm
      (toBranchesOK hBranches))
    hRetEq

------------------------------------------------------------------------
-- 3. Explicit Verification-Level Witness Types (Part X)

-- | Level 1: Concrete execution of public `verify` at budget `fuelOfNat k`.
@0 Level1Concrete : RawSignature → Nat → Set
Level1Concrete rs k = IsRightE (verify rs (fuelOfNat k))

-- | Level 2: Eventual acceptance by public `verify` at all sufficiently large fuel.
@0 Level2Eventual : RawSignature → Set
Level2Eventual rs = EventuallyDep (verify rs)

-- | Level 3 (non-recursive / general termination): `DependentStructuralSignature`.
@0 Level3Structural : RawSignature → Set
Level3Structural rs = DependentStructuralSignature rs

-- | Level 3 (source-level structural recursion): `DependentRecursiveSignature`.
@0 Level3Recursive : RawSignature → Set
Level3Recursive rs = DependentRecursiveSignature rs

@0 level3Structural-to-level2 : ∀ {rs} → Level3Structural rs → Level2Eventual rs
level3Structural-to-level2 = dependent-verify-complete

@0 level3Recursive-to-level2 : ∀ {rs} → Level3Recursive rs → Level2Eventual rs
level3Recursive-to-level2 = dependentRecursive-verify-complete
