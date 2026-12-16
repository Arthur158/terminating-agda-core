{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Termination
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.BranchingRankAudit
open import Agda.Core.Metatheory.SizeDomain using (natural; Access)
open import Agda.Core.Metatheory.AuditSupport using (fuel)
open import Agda.Core.Metatheory.CoreMetatheory using (VecVal)
open import Agda.Core.Metatheory.SignatureTerminationAudit using
  (module Trace; stored; accepted; step-result; step-entry; run-case; node; path; run-entry; run-name)
import Agda.Core.Metatheory.GlobalLevels as GL
import Agda.Core.Metatheory.ConstructorRanks as H
import Agda.Core.Metatheory.FiniteCalls as FC

module Agda.Core.Metatheory.FiniteCallAudit where

private
  instance
    @0 ig : Globals
    ig = audit-globals

  State = Nat × Nat

  @0 size : State → VecVal
  size (n , m) Zero = zero
  size (n , m) (Suc _) = n

  @0 invoke : State → Term mempty
  invoke (n , m) = term (Just n , m)

module @0 C = FC.Run audit-raw {{sig}} (λ _ → 1) size invoke

-- Restrict the checked branching example to the finite arm. The tree
-- is a computation (grow n), not syntactically a chain of constructors.
opaque
  unfolding ScopeThings RScope SC.Scoped.ScopeCheckThings sig checked
    SC.listToScope extScope extendSizeEnvR GL.lookup-calls one
    Tree stepC lookupSizeEnv child grow numeral run runTree step-tree leafC leaf-tree
    step-result step-entry run-case node path run-entry run-name

  @0 finite-child : ∀ n → H.Finite (child n) n
  finite-child zero = H.node grow-zero H.nil
  finite-child (suc n) = H.node (grow-next n) (H.cons (finite-child n) H.nil)

  @0 ready : ∀ x → C.I.Ready x
  ready (n , m) = refl , finite-child n , tt

  @0 simulate : ∀ n m → C.I.R.G.Related stored (suc n , m) (n , m)
  simulate n m =
    let v = size (suc n , m)
        start = H.At.parameter one SEEmpty [] SNil v (H.empty v)
          {x = "x"} Zero (child (suc n)) (finite-child (suc n))
        arm-frame = H.At.split one _ _ _ v start Tree stepC (sing (Erased "f" ∷ []))
          (TSCons (child n) TSNil) (⟨ "x" ⟩ inHere) (grow-next n) (H.cons (finite-child n) H.nil)
        body = H.At.untracked one _ _ _ v arm-frame {x = "x"} (numeral m)
    in E.connect (snd (step-result n m)) refl (ready (n , m)) (E.direct body tt)
    where
      module @0 E = C.At stored (suc n , m) (n , m) one

-- Use the target returned by the certificate traversal, requiring
-- equality of both the tree argument and the trailing selector.
@0 embed : State → Invocation
embed (n , m) = Just n , m

@0 Follows : State → State → Set
Follows x y = Trace.Follows (embed x) (embed y)

@0 related : ∀ x y → Follows x y → C.I.R.G.Related stored x y
related (n , m) (k , j) eq with Trace.sound (Just n , m) (Just k , j) eq
... | peel a b = simulate a b

@0 accessible : ∀ x → Access Follows x
accessible = C.I.R.from-raw (fuel 32) checked accepted Follows related
