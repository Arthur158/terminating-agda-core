{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.ReductionSubst using (Equations)
open import Agda.Core.Metatheory.ConversionSubst using (subst-branchReturnType)
open import Agda.Core.Metatheory.DeclarativeConversionMetatheory using (renameTop-substitution)
import Agda.Core.Metatheory.ReverseDomain as D
import Agda.Core.Metatheory.EquationConversion as C
import Agda.Core.Metatheory.EquationInspection as I

module Agda.Core.Metatheory.CaseTransport
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private module Under = D.Under D.arbitrary
private variable
  @0 α β : Scope Name
  @0 d : NameData
  @0 x y : Name
  @0 Γ : Context α
  @0 ps : TermS α (dataParScope d)
  @0 m : Type (α ◂▸ dataIxScope d ▸ x)
  @0 cs : RScope (NameDataCon d)
  @0 bs bp : Branches α d cs

-- A certificate is independent of the destination substitution.
@0 Supported : ConvBranches Γ (sigData sig d) ps m bs bp → Set
Supported CBranchesNil = ⊤
Supported (CBranchesCons (CBAbsurd _ _ _ _) rest) = Supported rest
Supported (CBranchesCons (CBBranch _ _ _ _ _ _ p) rest) = C.TermsOK p × Supported rest

@0 inspect : (p : ConvBranches Γ (sigData sig d) ps m bs bp) → Maybe (Supported p)
inspect CBranchesNil = Just tt
inspect (CBranchesCons (CBAbsurd _ _ _ _) rest) = inspect rest
inspect (CBranchesCons (CBBranch _ _ _ _ _ _ p) rest) = do
  h ← I.inspect-terms p
  t ← inspect rest
  Just (h , t)

@0 branches : ∀ {σ : α ⇒ β} {Γ Δ} {d : NameData} {@0 x cs}
  {ps} {m : Type (α ◂▸ dataIxScope d ▸ x)} {bs bp : Branches α d cs} →
  Equations σ Γ Δ → (ri : Singleton (dataIxScope d)) →
  (p : ConvBranches Γ (sigData sig d) ps m bs bp) → Supported p →
  ConvBranches Δ (sigData sig d) (substTermS σ ps)
    (substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep ri σ)) m)
    (substBranches σ bs) (substBranches σ bp)
branches e ri CBranchesNil _ = CBranchesNil
branches e ri (CBranchesCons (CBAbsurd c s r t) rest) h =
  CBranchesCons (CBAbsurd c s r t) (branches e ri rest h)
branches {σ = σ} {Γ} {Δ} {d} {x} {ps = ps} {m} e ri
  (CBranchesCons (CBBranch c s r@(sing _) t@(sing _) u v p) rest) (h , k) =
  let con = sigCons sig d c
      qs = substTermS σ ps
      env = Under.telescope r (instConIndTel con ps) (instConIndTel con qs) e
      arg = transport (λ a → branchCtx Δ con qs ⊢ substTerm (substExtScopeKeep r σ) u ≅
        substTerm (substExtScopeKeep t σ) v ∶ a)
        (subst-branchReturnType {x = x} σ Γ Δ c con r ri ps m) (C.terms env p h)
  in CBranchesCons (CBBranch c s r t _ _ arg) (branches e ri rest k)

-- The right motive is renamed under the left binder. Move that renaming
-- across the lifted substitution only after transporting the comparison.
@0 motive : ∀ {σ : α ⇒ β} {Γ Δ} (d : NameData) {@0 x y}
  (r s : Singleton (dataIxScope d)) (ps : TermS α (dataParScope d))
  (m : Type (α ◂▸ dataIxScope d ▸ x)) (n : Type (α ◂▸ dataIxScope d ▸ y)) →
  Equations σ Γ Δ →
  (p : caseMotiveCtx Γ d (sigData sig d) r ps x ⊢ m ≅ᵀ renameTopType (singExtScope (singScope Γ) s) n) →
  C.TypesOK p →
  caseMotiveCtx Δ d (sigData sig d) r (substTermS σ ps) x ⊢
    substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep r σ)) m ≅ᵀ
    renameTopType (singExtScope (singScope Δ) s)
      (substType (liftBindSubst {x = y} {y = y} (substExtScopeKeep s σ)) n)
motive {σ = σ} {Γ} {Δ} d {x} {y} r@(sing _) s@(sing _) ps m n e p h =
  let dt = sigData sig d
      qs = substTermS σ ps
      env = Under.telescope r (instDataIxTel dt ps) (instDataIxTel dt qs) e
      τ = substExtScopeKeep r σ
  in transport (λ t → caseMotiveCtx Δ d dt r qs x ⊢
        substType (liftBindSubst {x = x} {y = x} τ) m ≅ᵀ t)
      (renameTop-substitution {x = x} τ (singExtScope (singScope Γ) s)
        (singExtScope (singScope Δ) s) n)
      (C.types (C.rebind _ _ env) p h)
