{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; ContextOK)
open import Agda.Core.Metatheory.IntrinsicApplication using (Site; Family; at-identity)
open import Agda.Core.Metatheory.CheckerCoverage
open import Agda.Core.Metatheory.IntroductionCoverage using (Checkable)
open import Agda.Core.Metatheory.ProductRunValidity using (abstraction)
open import Agda.Core.Metatheory.ApplicationRunValidity using (application; fixed-ann; fixed-let)
open import Agda.Core.Metatheory.LetCoverage using (let-checkable)
open import Agda.Core.Metatheory.PublicRunValidity using (module Runs)
import Agda.Core.Metatheory.LevelFamilies as L

module Agda.Core.Metatheory.RecursiveRunValidity
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 a : Type α

-- Source membership mentions no derivations or checker executions.
mutual
  data Infer : ∀ {@0 α} → Context α → Term α → Set where
    levels : L.Expr Γ u → Infer Γ u
    set-at : L.Expr Γ u → Infer Γ (TSort (STyp u))
    ann : L.Family Γ a → Check Γ u a → Infer Γ (TAnn u a)
    apply : ∀ {Γ : Context α} {x q u v} {b : Type (α ▸ x)} →
      L.Family (Γ , x ∶ levelType) b → Check Γ u (L.arrow q b) → L.Expr Γ v →
      Infer Γ (TApp (TAnn u (L.arrow q b)) v)

  data Check : ∀ {@0 α} → Context α → Term α → Type α → Set where
    convert : Infer Γ u → Check Γ u a
    lam : ∀ {Γ : Context α} {x q} {u : Term (α ▸ x)} {b} →
      L.Family (Γ , x ∶ levelType) b → Check (Γ , x ∶ levelType) u b →
      Check Γ (TLam x u) (L.arrow q b)
    let-level : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} →
      L.Expr Γ u →
      L.Family (CtxLet Γ x (TAnn u levelType) levelType) (weakenType (subBindDrop subRefl) a) →
      Check (CtxLet Γ x (TAnn u levelType) levelType) v (weakenType (subBindDrop subRefl) a) →
      Check Γ (TLet x (TAnn u levelType) v) a
    let-in : ∀ {Γ : Context α} {x u a} {v : Term (α ▸ x)} →
      Infer Γ u →
      (∀ b → L.Family (CtxLet Γ x u b) (weakenType (subBindDrop subRefl) a)) →
      (∀ b → Check (CtxLet Γ x u b) v (weakenType (subBindDrop subRefl) a)) →
      Check Γ (TLet x u v) a

@0 code : L.Family Γ a → Covered Γ (unType a)
@0 domain : L.Family Γ a → TypeCovered Γ a
code (L.end p) = set-term (L.covered p)
code (L.forall-level {q = q} {b} p) =
  pi-term q {a = levelType} {b} (check-at lzero level-type)
    (check-at (L.covered (L.index (L.sort-of p))) level-type)
    level-domain (domain p) (L.kind (L.pi-sort-of (L.sort-of p)))
domain (L.end {l = l} p) = universe-domain {s = STyp l} (L.kind (L.small p)) (set-term (L.covered p))
domain p@(L.forall-level _) = ordinary refl (L.kind (L.sort-of p)) (code p)

@0 infer : Infer Γ u → Covered Γ u
@0 check : Check Γ u a → Checkable Γ u a
infer (levels p) = L.covered p
infer (set-at p) = set-term (L.covered p)
infer (ann p h) = annotated (L.covered (L.index (L.sort-of p))) (domain p) (check h)
infer (apply {Γ = Γ} {x} {q} {v = v} p h l) =
  let f = L.forall-level {q = q} p
      head-proof = annotated (L.covered (L.index (L.sort-of f))) (domain f) (check h)
  in application (fst head-proof) fixed-ann (check-at (L.covered l) level-type)
    (λ _ → L.formed (L.substitute {σ = idSubst (singScope Γ) ▹ x ↦ v} (L.single l) p))
check (convert p) = check-at (infer p)
check (lam p h) = abstraction (check-at level) (check-at (code p)) (check h)
check (let-level l f h) = fixed-let (fst (annotation lzero level-domain (L.covered l)))
  fixed-ann (check h (L.formed f))
check (let-in p f h) = let-checkable (fst (infer p)) (λ {b} _ → check (h b) (L.formed (f b)))

@0 certify : L.Family Γ a → Check Γ u a → (ρ : TCEnv) (d : Γ ⊢ u ∶ a) →
  Runs.Check ρ d → Certified d
certify p h ρ d = public-check (check h (L.formed p)) ρ {d = d}

@0 substitute-run : ∀ {Γ : Context α} {x u a Ξ} {c : Type (α ▸ x)} →
  Site Γ x a u Ξ → ContextOK Γ → Family Ξ c →
  L.Family Γ a → Check Γ u a → (ρ : TCEnv) (d : Γ ⊢ u ∶ a) → Runs.Check ρ d →
  Formed Γ (substTop {t = Type} {x = x} (singScope Γ) u c)
substitute-run {c = c} site ok fam p h ρ d run =
  at-identity {c = c} site ok fam (d , certify p h ρ d run)
