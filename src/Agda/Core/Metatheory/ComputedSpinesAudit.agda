{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.AuditSupport
open import Agda.Core.Metatheory.DependentApplication
open import Agda.Core.Metatheory.LevelFamilies
open import Agda.Core.Metatheory.ComputedSpines
import Agda.Core.Metatheory.LevelSpinesAudit as A
import Agda.Core.Metatheory.SimpleFormation as S
import Agda.Core.Metatheory.CheckerCoverage as C
import Agda.Core.Metatheory.RecursiveValidity as R

module Agda.Core.Metatheory.ComputedSpinesAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private
  @0 ρ : TCEnv
  ρ = MkTCEnv (sing sig) (fuel 48)

  @0 witness : ∀ {A B : Set} (e : Either A B) → ok e → Σ[ b ∈ B ] e ≡ Right b
  witness (Right b) _ = b , refl

  @0 accepted : ∀ {@0 α} {Γ : Context α} {u a} → Exact Γ u a →
    ok (runTCM (inferType Γ u) ρ) →
    Σ[ d ∈ Γ ⊢ u ∶ a ] (runTCM (inferType Γ u) ρ ≡ Right (a , d) × R.Every R.Local d)
  accepted {Γ = Γ} {u} h pass with witness (runTCM (inferType Γ u) ρ) pass
  ... | (b , d) , eq with public-result h ρ eq
  ...   | refl , c = d , eq , R.necessary d c

opaque
  unfolding ScopeThings RScope extScope subExtScope subToSubst A.Γ A.fn A.ty A.poly A.arg A.ambient

  -- A beta redex containing a let. The free level crosses another
  -- same-named binder before the second application removes it.
  @0 endo : ∀ {@0 α} → Type α
  endo = arrow {x = "i"} QOmega levelType

  @0 first : Term (mempty ▸ "i")
  first = TApp (TAnn (TLam "i" (TLSuc (TVar (⟨ "i" ⟩ inHere)))) endo)
    (TLet "i" A.ambient (TVar (⟨ "i" ⟩ inHere)))

  @0 syntax-first : S.Fragment first
  syntax-first = S.app (S.ann (S.lam (S.rise S.var)) (S.arr S.lev S.lev)) (S.let-in S.var S.var)

  @0 middle : Type (mempty ▸ "i")
  middle = arrow {x = "i"} QOmega (sortType (STyp (TLSuc (TLMax
    (TVar (⟨ "i" ⟩ inThere inHere))
    (TLMax (TLSuc (weakenTerm (subBindDrop subRefl) first)) (TVar (⟨ "i" ⟩ inHere)))))))

  @0 partial-chain : Chain A.Γ (TApp A.fn first) middle
  partial-chain = next (start A.head-proof) (S.extend S.empty S.lev) syntax-first

  @0 partial-ok : ok (runTCM (inferType A.Γ (TApp A.fn first)) ρ)
  partial-ok = tt

  @0 program : Term (mempty ▸ "i")
  program = TApp (TApp A.fn first) A.arg

  @0 expected : Type (mempty ▸ "i")
  expected = sortType (STyp (TLSuc (TLMax A.ambient (TLMax (TLSuc first) A.arg))))

  @0 chain : Chain A.Γ program expected
  chain = next partial-chain (S.extend S.empty S.lev) (S.let-in S.base (S.rise S.var))

  @0 inferred : Σ[ d ∈ A.Γ ⊢ program ∶ expected ]
    (runTCM (inferType A.Γ program) ρ ≡ Right (expected , d) × R.Every R.Local d)
  inferred = accepted (exact chain) tt

  @0 checked : Σ[ d ∈ A.Γ ⊢ program ∶ expected ] Certified d
  checked with witness (runTCM (checkType A.Γ program expected) ρ) tt
  ... | d , e = d , C.public-check (check chain) ρ e

  @0 rejected : ok (runTCM (inferType A.Γ (TApp A.fn TLevel)) ρ) → ⊥
  rejected ()
