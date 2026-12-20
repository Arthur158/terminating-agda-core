{-# OPTIONS --erasure #-}

-- Certified public inference and checking for levels with free variables.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.TypeCheck
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.TypedCheckerCompleteness using (Valid; Chain; LevelReady)
open import Agda.Core.Metatheory.ConversionFragment
open import Agda.Core.Metatheory.CheckerCoverage using (attach; join)
open import Agda.Core.Metatheory.IntrinsicUniverses
open import Agda.Core.Metatheory.LevelComparison using (types)
open import Agda.Core.Metatheory.OpenUniverses using (paired)
open import Agda.Core.Metatheory.OpenIndexLevels using (Same; Apart; decide-equality)
import Agda.Core.Metatheory.SymbolicLevels as S
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-LZero; ReducesTo-refl-LMax; ReducesTo-refl-LSuc; ReducesTo-refl-Sort)
import Agda.Core.Metatheory.OpenLevels as O

module Agda.Core.Metatheory.OpenLevelChecker
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α

-- A syntactic level variable needs its actual type at the public boundary.
data Typed (Γ : Context α) : Term α → Set where
  free : ∀ {x} → lookupLet Γ (proj₂ x) ≡ Nothing → lookupVar Γ x ≡ levelType → Typed Γ (TVar x)
  z : Typed Γ TLZero
  s : ∀ {u} → Typed Γ u → Typed Γ (TLSuc u)
  mx : ∀ {u v} → Typed Γ u → Typed Γ v → Typed Γ (TLMax u v)

@0 expr : Typed Γ u → O.Expr Γ u
expr (free no _) = O.var no
expr z = O.base
expr (s a) = O.rise (expr a)
expr (mx a b) = O.join (expr a) (expr b)

@0 Evidence : Context α → Term α → Set
Evidence Γ u = Σ[ d ∈ (Γ ⊢ u ∶ levelType) ]
  (Certified d × (BidirComplete d × (Sites Fragment d × (synthesis d ≡ levelType))))

private
  @0 level-leaf : ∀ {a} (d : Γ ⊢ u ∶ a) → a ≡ levelType → synthesis d ≡ a →
    Children 0 d → BidirComplete d → Subsites Fragment d → Evidence Γ u
  level-leaf {Γ = Γ} d refl eq p b h =
    d , (1 , (TyLevel , tt) , p) , b , (transport (λ a → Fragment Γ a levelType) (sym eq) (same refl) , h) , eq

@0 reference : Typed Γ u → Evidence Γ u
reference (free no eq) = level-leaf TyTVar eq refl tt tt tt
reference z = level-leaf TyLZero refl refl tt tt tt
reference (s a) =
  let d , (n , p) , b , h , _ = reference a
  in TyLSuc d , (suc n , (TyLevel , tt) , p) , b , (same refl , h) , refl
reference (mx a b) =
  let d , cd , bd , hd , _ = reference a
      e , ce , be , he , _ = reference b
      n , p = join d e cd ce
  in TyLMax d e , (suc n , (TyLevel , tt) , p) , (bd , be) , (same refl , hd , he) , refl

@0 check-level : (rs : Singleton sig) → Valid Γ → Typed Γ u →
  Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl → Σ[ d ∈ (Γ ⊢ u ∶ levelType) ]
    (runTCM (checkType Γ u levelType) (MkTCEnv rs fl) ≡ Right d) × Certified d)
check-level {Γ = Γ} rs g x =
  let d , c , b , h , syn = reference x
      w = attach {Γ = Γ} TyLevel (sort-formed {s = levelSort} level-kind) 0 tt
  in Complete.check rs g d b c h TyLevel tt w (same refl , tt) (TyLZero , (1 , (TyLevel , tt) , tt) , tt , same refl , tt)

@0 set-site : Typed Γ u → Typed Γ v → Same u v → Fragment Γ (sortType (STyp u)) (sortType (STyp v))
set-site {u = u} {v} x y eq =
  let (a , b) , c , d = paired (expr x) (expr y) eq
  in universe {k = STyp u} {l = STyp v} (types c d) (types a b) ReducesTo-refl-Sort ReducesTo-refl-Sort

@0 check-set : (rs : Singleton sig) → Valid Γ → (x : Typed Γ u) (y : Typed Γ v) → Same u v →
  Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl →
    Σ[ d ∈ (Γ ⊢ TSort (STyp u) ∶ sortType (STyp (TLSuc v))) ]
      (runTCM (checkType Γ (TSort (STyp u)) (sortType (STyp (TLSuc v)))) (MkTCEnv rs fl) ≡ Right d) × Certified d)
check-set {Γ = Γ} {u} {v} rs g x y eq =
  let d , (n , p) , b , h , syn = reference x
      e , (m , q) , f , j , _ = reference (s y)
      dl , cl , bl , hl , _ = reference (s (s y))
      site = set-site (s x) (s y) (λ ρ → cong suc (eq ρ))
      k , ok = complete rs site
      cv , _ = ok k k (fLe-refl k) (fLe-refl k)
      i , t = attach (TyType d)
        (sort-formed {s = STyp (TLSuc u)} (next-kind {s = STyp u} (n , d , p))) n p
      tree = attach (TyConv (TyType d) cv) (sort-formed {s = STyp (TLSuc v)} (m , e , q)) i t
      w = attach (TyType e) (sort-formed {s = STyp (TLSuc (TLSuc v))}
        (next-kind {s = STyp (TLSuc v)} (m , e , q))) m q
  in Complete.check rs g (TyConv (TyType d) cv) b tree (site , h)
    (TyType e) f w (set-site (s (s y)) (s (s y)) (λ _ → refl) , j)
    (dl , cl , bl , hl)

open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.Rules.Conversion
@0 infer-level : (rs : Singleton sig) → Valid Γ → Typed Γ u →
  Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl → Σ[ d ∈ (Γ ⊢ u ∶ levelType) ]
    (runTCM (inferType Γ u) (MkTCEnv rs fl) ≡ Right (levelType , d)) × Certified d)
infer-level {Γ = Γ} {u} rs g x =
  let d , c , b , h , syn = reference x
      w = attach {Γ = Γ} TyLevel (sort-formed {s = levelSort} level-kind) 0 tt
      infer = transport Finish syn (Complete.infer rs g d b c (snd h))
      n , ok = infer TyLevel tt w (same refl , tt) (TyLZero , (1 , (TyLevel , tt) , tt) , tt , same refl , tt)
  in n , λ fl le → let e , p , t , _ = ok fl le in e , p , t
  where
    @0 Finish : Type _ → Set
    Finish a = (w : WfType Γ a) → BidirComplete w → Certified w → Sites Fragment w
      → LevelReady Fragment Γ (typeSort a)
      → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl → Σ[ e ∈ (Γ ⊢ u ∶ a) ]
        (runTCM (inferType Γ u) (MkTCEnv rs fl) ≡ Right (a , e)) ×
        (Certified e × Chain Γ a levelType))


-- The negative branch rules out success at every budget, including
-- smaller ones. Only the positive branch needs a sufficient threshold.
@0 decide-set : (rs : Singleton sig) → Valid Γ → Typed Γ u → Typed Γ v →
  Either (Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl →
    Σ[ d ∈ (Γ ⊢ TSort (STyp u) ∶ sortType (STyp (TLSuc v))) ]
      (runTCM (checkType Γ (TSort (STyp u)) (sortType (STyp (TLSuc v)))) (MkTCEnv rs fl) ≡ Right d) × Certified d))
    (Apart u v × (∀ env → TCMOk env (checkType Γ (TSort (STyp u)) (sortType (STyp (TLSuc v)))) → ⊥))
decide-set rs g x y with decide-equality (expr x) (expr y)
... | Left eq = Left (check-set rs g x y eq)
... | Right (ρ , neq) = Right ((ρ , neq) , λ env ok →
  neq (S.set-sound (O.symbolic (expr x)) (O.symbolic (expr y)) env ok ρ))
