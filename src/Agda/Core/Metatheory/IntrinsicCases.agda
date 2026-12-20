{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Regular using (_⊢ʳ_∶_)
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicLets using (Env; Stable)
open import Agda.Core.Metatheory.IntrinsicSpines using (instantiate; specialize-body; Ready; transport-spine)
open import Agda.Core.Metatheory.IntrinsicInversion using (Spine)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra
open import Agda.Core.Metatheory.ParallelReduction using (composeSubst-extKeep-extSubst; extSubst-ext; lookupBranch-subst)
open import Agda.Core.Metatheory.CoreSubjectReduction using (subst-instConIx; substTerm-SNil-id; subst-caseReturnType)
open import Agda.Core.Metatheory.ConversionSubst using (subst-branchReturnType; substType-branchReturnType-closed)
open import Agda.Core.Metatheory.TypedSubstitution using (branch-image)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCCaseBranch; EvCDataCon)
import Agda.Core.Metatheory.CheckedReduction as SR

module Agda.Core.Metatheory.IntrinsicCases
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals

opaque
  unfolding ScopeThings RScope _≈S_
  @0 branch-type : ∀ {@0 α r} (rf : Singleton r) (θ : Subst α mempty)
    (us : TermS mempty r) (a : Type (α ◂▸ r)) →
    substType (extSubst SNil us) (substType (substExtScopeKeep rf θ) a)
      ≡ substType (extSubst θ us) a
  branch-type rf θ us a =
    trans (substType-comp (substExtScopeKeep rf θ) (extSubst SNil us) a)
      (substType-ext (λ w k →
        trans (composeSubst-extKeep-extSubst rf θ SNil us w k)
          (extSubst-ext (composeSubst θ SNil) θ
            (λ x i → trans (lookup-composeSubst θ SNil x i)
                           (substTerm-SNil-id (lookupSubst θ x i))) us w k)) a)

module Selected {@0 α} (Γ : Context α) {d : NameData} (c : NameDataCon d)
    (ps : TermS α (dataParScope d)) (u : Term α) (ix : TermS α (dataIxScope d))
    (@0 x : Name) (m : Type (α ◂▸ dataIxScope d ▸ x))
    (bs : Branches α d (AllNameCon d)) (b : Term (α ◂▸ dataFieldScope c))
    (θ : Subst α mempty) (us : TermS mempty (dataFieldScope c)) where

  private
    @0 con : DataConstructor c
    con = sigCons sig d c
    @0 rf : Singleton (dataFieldScope c)
    rf = sing (dataFieldScope c)
    @0 ri : Singleton (dataIxScope d)
    ri = sing (dataIxScope d)
    @0 motive : Type (mempty ◂▸ dataIxScope d ▸ x)
    motive = substType (liftBindSubst {x = x} {y = x} (substExtScopeKeep ri θ)) m

  @0 expected : Type mempty
  expected = substType θ (caseReturnType Γ u ix m)
  @0 actual : Type mempty
  actual = substType (extSubst θ us) (branchReturnType Γ c con rf ps m)
  @0 source : Term mempty
  source = substTerm θ (TCase {x = x} d ri u bs m)
  @0 contractum : Term mempty
  contractum = substTerm (extSubst θ us) b

  -- Both the scrutinee and its indices can occur in the motive.
  @0 at-constructor : Type mempty
  at-constructor = caseReturnType CtxEmpty (TDataCon c us) (instConIx con (substTermS θ ps) us) motive

  @0 result-type : actual ≡ at-constructor
  result-type = trans (sym (branch-type rf θ us (branchReturnType Γ c con rf ps m)))
          (trans (cong (substType (extSubst SNil us)) (subst-branchReturnType θ Γ CtxEmpty c con rf ri ps m))
            (substType-branchReturnType-closed c rf (substTermS θ ps) us motive))

  -- A proof about the open branch can be supplied before either the
  -- outer environment or the constructor fields are known.
  @0 execute : Env θ Γ CtxEmpty →
    Spine CtxEmpty us (substTelescope θ (instConIndTel con ps)) →
    ((σ : Subst (α ◂▸ dataFieldScope c) mempty) → Env σ (branchCtx Γ con ps) CtxEmpty →
      SR.Preserved (substTerm σ b) (substType σ (branchReturnType Γ c con rf ps m))) →
    SR.Preserved contractum at-constructor
  execute env fields branch = transport (SR.Preserved contractum) result-type
    (branch (extSubst θ us)
      (instantiate {Γ = Γ} {σ = θ} {us = us} {tel = instConIndTel con ps} env fields))

  @0 specialize : Env θ Γ CtxEmpty →
    Spine CtxEmpty us (substTelescope θ (instConIndTel con ps)) →
    Stable (branchCtx Γ con ps) b (branchReturnType Γ c con rf ps m) →
    CtxEmpty ⊢ⁱ contractum ∶ at-constructor
  specialize env fields stable =
    let typed = specialize-body {Γ = Γ} {σ = θ} {us = us} {tel = instConIndTel con ps}
          {u = b} {a = branchReturnType Γ c con rf ps m} env fields stable
    in transport (λ a → CtxEmpty ⊢ⁱ contractum ∶ a) result-type typed

  @0 run : ∀ {v} → lookupBranch bs c ≡ Just (rf , b) →
    EvalC (substTerm θ u) (TDataCon c us) → EvalC contractum v → EvalC source v
  run {v} hit ev next = EvCCaseBranch ev (lookupBranch-subst θ bs c hit)
    (transport (λ t → EvalC t v) (sym (branch-image rf θ us b)) next)

  -- The branch may take arbitrarily many evaluation steps. Its own
  -- preservation proof supplies the value and the typing at the motive.
  @0 resume : lookupBranch bs c ≡ Just (rf , b) →
    EvalC (substTerm θ u) (TDataCon c us) →
    CtxEmpty ⊢ at-constructor ≅ᵀ expected → CtxEmpty ⊢ʳ source ∶ expected →
    SR.Preserved contractum at-constructor → SR.Preserved source expected
  resume hit ev cv (src , wf) (SR.certified _ _ v next typed) =
    SR.certified wf src v (run hit ev next) (TyConv typed cv)

  -- Evaluation alone does not identify the two motive instances.
  -- Require formation of the target independently of raw conversion.
  @0 computed : lookupBranch bs c ≡ Just (rf , b) →
    Env θ Γ CtxEmpty → Spine CtxEmpty us (substTelescope θ (instConIndTel con ps)) →
    Stable (branchCtx Γ con ps) b (branchReturnType Γ c con rf ps m) →
    EvalC (substTerm θ u) (TDataCon c us) →
    CtxEmpty ⊢ at-constructor ≅ᵀ expected →
    CtxEmpty ⊢ʳ source ∶ expected → EvalC contractum contractum → SR.Preserved source expected
  computed hit env fields stable ev cv src whnf =
    let typed = specialize env fields stable
    in resume hit ev cv src (SR.certified (validity typed) (fst typed) contractum whnf (fst typed))

  @0 align : substTerm θ u ≡ TDataCon c us →
    substTermS θ ix ≡ instConIx con (substTermS θ ps) us → at-constructor ≡ expected
  align scr indices = sym (trans (subst-caseReturnType θ Γ CtxEmpty ri u ix m)
    (cong₂ (λ t js → caseReturnType CtxEmpty t js motive) scr indices))

  @0 exact : lookupBranch bs c ≡ Just (rf , b) →
    substTerm θ u ≡ TDataCon c us →
    substTermS θ ix ≡ instConIx con (substTermS θ ps) us →
    CtxEmpty ⊢ source ∶ expected →
    SR.Preserved contractum at-constructor → SR.Preserved source expected
  exact hit scr indices src branch =
    let ev = transport (λ t → EvalC t (TDataCon c us)) (sym scr) EvCDataCon
        SR.certified wf _ v next typed =
          transport (SR.Preserved contractum) (align scr indices) branch
    in SR.certified wf src v (run hit ev next) typed

  @0 preserve : lookupBranch bs c ≡ Just (rf , b) →
    Env θ Γ CtxEmpty → Spine CtxEmpty us (substTelescope θ (instConIndTel con ps)) →
    Stable (branchCtx Γ con ps) b (branchReturnType Γ c con rf ps m) →
    substTerm θ u ≡ TDataCon c us →
    substTermS θ ix ≡ instConIx con (substTermS θ ps) us →
    CtxEmpty ⊢ source ∶ expected → EvalC contractum contractum → SR.Preserved source expected
  preserve hit env fields stable scr indices src whnf =
    let typed = specialize env fields stable
    in exact hit scr indices src (SR.certified (validity typed) (fst typed) contractum whnf (fst typed))

-- For a visible constructor the caller proves field stability once.
-- The telescope and the index equation then follow for every closing θ.
module Direct {@0 α} (Γ : Context α) {d : NameData} (c : NameDataCon d)
    (ps : TermS α (dataParScope d)) (args : TermS α (dataFieldScope c))
    (@0 x : Name) (m : Type (α ◂▸ dataIxScope d ▸ x))
    (bs : Branches α d (AllNameCon d)) (b : Term (α ◂▸ dataFieldScope c)) where

  private
    @0 con : DataConstructor c
    con = sigCons sig d c
    @0 rf : Singleton (dataFieldScope c)
    rf = sing (dataFieldScope c)

  module @0 At (θ : Subst α mempty) =
    Selected Γ c ps (TDataCon c args) (instConIx con ps args) x m bs b θ (substTermS θ args)

  @0 close : lookupBranch bs c ≡ Just (rf , b) →
    Ready Γ args (instConIndTel con ps) →
    Stable (branchCtx Γ con ps) b (branchReturnType Γ c con rf ps m) →
    (θ : Subst α mempty) → Env θ Γ CtxEmpty →
    CtxEmpty ⊢ At.source θ ∶ At.expected θ →
    EvalC (At.contractum θ) (At.contractum θ) →
    SR.Preserved (At.source θ) (At.expected θ)
  close hit fields stable θ env = At.preserve θ hit env
    (transport-spine {Γ = Γ} {σ = θ} {us = args} {tel = instConIndTel con ps} env fields)
    stable refl (subst-instConIx θ con ps args)

  @0 continue-with : lookupBranch bs c ≡ Just (rf , b) →
    Ready Γ args (instConIndTel con ps) →
    ((σ : Subst (α ◂▸ dataFieldScope c) mempty) → Env σ (branchCtx Γ con ps) CtxEmpty →
      SR.Preserved (substTerm σ b) (substType σ (branchReturnType Γ c con rf ps m))) →
    (θ : Subst α mempty) → Env θ Γ CtxEmpty →
    CtxEmpty ⊢ At.source θ ∶ At.expected θ →
    SR.Preserved (At.source θ) (At.expected θ)
  continue-with hit fields branch θ env src =
    At.exact θ hit refl (subst-instConIx θ con ps args) src
      (At.execute θ env
        (transport-spine {Γ = Γ} {σ = θ} {us = args} {tel = instConIndTel con ps} env fields)
        branch)
