{-# OPTIONS --erasure #-}

-- Aggregate audit module importing every `Agda.Core.Reflection.Universe.*`
-- module and verifying that the mechanized theorems instantiate cleanly on
-- actual reflected universe-polymorphic declarations.
open import Agda.Core.Prelude hiding (const)
open import Agda.Core.Name
open import Agda.Core.GlobalScope using (Globals)
open import Agda.Core.Reflection.Checked using (Accepted)
open import Agda.Core.Reflection.Universe.Syntax
open import Agda.Core.Reflection.Universe.Quotation
open import Agda.Core.Reflection.Universe.Reconstruction
open import Agda.Core.Reflection.Universe.Translation
open import Agda.Core.Reflection.Universe.Weakening
open import Agda.Core.Reflection.Universe.Substitution
open import Agda.Core.Reflection.Universe.Correctness
open import Agda.Core.Reflection.Universe.Examples

module Agda.Core.Reflection.Universe.Audit where

------------------------------------------------------------------------
-- 1. General theorem checks (re-exported / type-checked at the aggregate boundary)

audit-level-roundtrip : ∀ {n} (l : ULevel n) → quoteLevel n (reconstructLevel l) ≡ Right l
audit-level-roundtrip = quoteLevel-reconstructLevel

audit-sort-roundtrip : ∀ {n} (s : USort n) {rs} → reconstructSort s ≡ Right rs → quoteSort n rs ≡ Right s
audit-sort-roundtrip = quoteSort-reconstructSort

audit-sort-norm-roundtrip : ∀ {n} (s : USort n) {rs} → reconstructSortNorm s ≡ Right rs → quoteSort n rs ≡ Right s
audit-sort-norm-roundtrip = quoteSort-reconstructSortNorm

audit-type-roundtrip : ∀ {n} env renv (A : UType n) → NoDataType A
                     → ∀ {rt} → reconstructType renv A ≡ Right rt → quoteType env n rt ≡ Right A
audit-type-roundtrip = quoteType-reconstructType

audit-eval-subst : ∀ {m n} (ρ : Ix n → Nat) (σ : ULSub m n) (l : ULevel m)
                 → evalULevel ρ (substLevel σ l) ≡ evalULevel (λ i → evalULevel ρ (σ i)) l
audit-eval-subst = evalULevel-subst

audit-piSort-wk : ∀ {n} (k l : USort n) → uPiSort k (wkSort l) ≡ uFunSort k l
audit-piSort-wk = uPiSort-wk-cod

------------------------------------------------------------------------
-- 2. Instantiating Core `TyTerm` formation on actual reflected native types
--    (valid in EVERY Core `Globals` and `Signature`).

module CoreFormationAudit {{@0 globals : Globals}} where
  open import Agda.Core.Syntax.Term
  open import Agda.Core.Syntax.Context
  open import Agda.Core.Syntax.Signature
  open import Agda.Core.Rules.Typing
  open Scoped
  open ScopedWeakening
  open ScopedSubstitution
  open ScopedCorrectness

  module InAnySig {{@0 sig : Signature}} where
    open Formation

    -- Actual reflected `identity : ∀ {ℓ} {A : Set ℓ} → A → A` yields a Core `TyTerm`
    -- derivation in `CtxEmpty` for ANY Core signature.
    @0 identity-core-ty : ∀ {A s d}
                        → q-identity ≡ Right (MkQuotedChecked A s d)
                        → CtxEmpty ⊢ typeToCore emptyScopeEnv d ∶ sortType (sortToCore emptyScopeEnv s)
    identity-core-ty = quoted-closed-type-ty {env = []} {t = rawRefl-identity}

    @0 const-core-ty : ∀ {A s d}
                     → q-const ≡ Right (MkQuotedChecked A s d)
                     → CtxEmpty ⊢ typeToCore emptyScopeEnv d ∶ sortType (sortToCore emptyScopeEnv s)
    const-core-ty = quoted-closed-type-ty {env = []} {t = rawRefl-const}

    @0 compose-core-ty : ∀ {A s d}
                       → q-compose ≡ Right (MkQuotedChecked A s d)
                       → CtxEmpty ⊢ typeToCore emptyScopeEnv d ∶ sortType (sortToCore emptyScopeEnv s)
    compose-core-ty = quoted-closed-type-ty {env = []} {t = rawRefl-compose}

    @0 nestedSucMax-core-ty : ∀ {A s d}
                            → q-nestedSucMax ≡ Right (MkQuotedChecked A s d)
                            → CtxEmpty ⊢ typeToCore emptyScopeEnv d ∶ sortType (sortToCore emptyScopeEnv s)
    nestedSucMax-core-ty = quoted-closed-type-ty {env = []} {t = rawRefl-nestedSucMax}

------------------------------------------------------------------------
-- 3. Summary witnesses from `Examples`

audit-core-polyFuns : Accepted polyFunsSig budget
audit-core-polyFuns = core-accepts-polyFuns

audit-core-polyData : Accepted polyDataSig budget
audit-core-polyData = core-accepts-polyData
