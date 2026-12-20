{-# OPTIONS --erasure #-}

-- Public success from arithmetic syntax alone. The comparison proof
-- builds all typing, formation and conversion coverage internally.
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
open import Agda.Core.Metatheory.NumericUniverses using (directions)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-LZero; ReducesTo-refl-LMax; ReducesTo-refl-LSuc; ReducesTo-refl-Sort)
import Agda.Core.Metatheory.NumericLevels as N

module Agda.Core.Metatheory.ArithmeticChecker
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α

data Expr {@0 α : Scope Name} : Term α → Set where
  z : Expr TLZero
  s : ∀ {u} → Expr u → Expr (TLSuc u)
  mx : ∀ {u v} → Expr u → Expr v → Expr (TLMax u v)

@0 evaluate : Expr u → Index
evaluate z = Zero
evaluate (s a) = Suc (evaluate a)
evaluate (mx a b) = N.larger (evaluate a) (evaluate b)

@0 numeric : (Γ : Context α) {u : Term α} → Expr u → N.Numeric Γ u
numeric Γ z = N.base ReducesTo-refl-LZero
numeric Γ (s a) = N.rise ReducesTo-refl-LSuc (numeric Γ a)
numeric Γ (mx a b) = N.join ReducesTo-refl-LMax (numeric Γ a) (numeric Γ b)

@0 agrees : (Γ : Context α) {u : Term α} (e : Expr u) → N.height (numeric Γ e) ≡ evaluate e
agrees Γ z = refl
agrees Γ (s a) = cong Suc (agrees Γ a)
agrees Γ (mx a b) rewrite agrees Γ a | agrees Γ b = refl

@0 reference : (Γ : Context α) {u : Term α} → Expr u →
  Σ[ d ∈ (Γ ⊢ u ∶ levelType) ] (Certified d × (BidirComplete d × Sites Fragment d))
reference Γ z = TyLZero , (1 , (TyLevel , tt) , tt) , tt , same refl , tt
reference Γ (s a) =
  let d , (n , p) , b , h = reference Γ a
  in TyLSuc d , (suc n , (TyLevel , tt) , p) , b , same refl , h
reference Γ (mx a b) =
  let d , cd , bd , hd = reference Γ a
      e , ce , be , he = reference Γ b
      n , p = join d e cd ce
  in TyLMax d e , (suc n , (TyLevel , tt) , p) , (bd , be) , same refl , hd , he

@0 check-level : (rs : Singleton sig) → Valid Γ → Expr u →
  Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl → Σ[ d ∈ (Γ ⊢ u ∶ levelType) ]
    (runTCM (checkType Γ u levelType) (MkTCEnv rs fl) ≡ Right d) × Certified d)
check-level {Γ = Γ} rs g x =
  let d , c , b , h = reference Γ x
      w = attach {Γ = Γ} TyLevel (sort-formed {s = levelSort} level-kind) 0 tt
  in Complete.check rs g d b c h TyLevel tt w (same refl , tt) (TyLZero , (1 , (TyLevel , tt) , tt) , tt , same refl , tt)

@0 set-site : (Γ : Context α) {u v : Term α} (x : Expr u) (y : Expr v)
  → evaluate x ≡ evaluate y → Fragment Γ (sortType (STyp u)) (sortType (STyp v))
set-site Γ {u} {v} x y e =
  let l = numeric Γ x
      r = numeric Γ y
      eq = trans (agrees Γ x) (trans e (sym (agrees Γ y)))
      a , b = directions l r eq
      c , d = directions (N.rise ReducesTo-refl-LSuc l) (N.rise ReducesTo-refl-LSuc r) (cong Suc eq)
  in universe {k = STyp u} {l = STyp v} (types c d) (types a b) ReducesTo-refl-Sort ReducesTo-refl-Sort

@0 check-set : (rs : Singleton sig) → Valid Γ → (x : Expr u) (y : Expr v) → evaluate x ≡ evaluate y →
  Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl →
    Σ[ d ∈ (Γ ⊢ TSort (STyp u) ∶ sortType (STyp (TLSuc v))) ]
      (runTCM (checkType Γ (TSort (STyp u)) (sortType (STyp (TLSuc v)))) (MkTCEnv rs fl) ≡ Right d) × Certified d)
check-set {Γ = Γ} {u} {v} rs g x y eq =
  let d , (n , p) , b , h = reference Γ x
      e , (m , q) , f , j = reference Γ (s y)
      site = set-site Γ (s x) (s y) (cong Suc eq)
      k , ok = complete rs site
      cv , _ = ok k k (fLe-refl k) (fLe-refl k)
      i , t = attach (TyType d)
        (sort-formed {s = STyp (TLSuc u)} (next-kind {s = STyp u} (n , d , p))) n p
      tree = attach (TyConv (TyType d) cv) (sort-formed {s = STyp (TLSuc v)} (m , e , q)) i t
      w = attach (TyType e) (sort-formed {s = STyp (TLSuc (TLSuc v))}
        (next-kind {s = STyp (TLSuc v)} (m , e , q))) m q
  in Complete.check rs g (TyConv (TyType d) cv) b tree (site , h)
    (TyType e) f w (set-site Γ (s (s y)) (s (s y)) refl , j)
    (reference Γ (s (s y)))

open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CheckerTransfer using (check-worker)
open import Agda.Core.Metatheory.SymbolicLevels using (checked-sort)

@0 synth-level : (Γ : Context α) {u : Term α} (x : Expr u) → synthesis (fst (reference Γ x)) ≡ levelType
synth-level Γ z = refl
synth-level Γ (s a) = refl
synth-level Γ (mx a b) = refl

@0 infer-level : (rs : Singleton sig) → Valid Γ → Expr u →
  Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl → Σ[ d ∈ (Γ ⊢ u ∶ levelType) ]
    (runTCM (inferType Γ u) (MkTCEnv rs fl) ≡ Right (levelType , d)) × Certified d)
infer-level {Γ = Γ} {u} rs g x =
  let d , c , b , h = reference Γ x
      w = attach {Γ = Γ} TyLevel (sort-formed {s = levelSort} level-kind) 0 tt
      infer = transport Finish (synth-level Γ x) (Complete.infer rs g d b c (snd h))
      n , ok = infer TyLevel tt w (same refl , tt) (TyLZero , (1 , (TyLevel , tt) , tt) , tt , same refl , tt)
  in n , λ fl le → let e , p , t , _ = ok fl le in e , p , t
  where
    @0 Finish : Type _ → Set
    Finish a = (w : WfType Γ a) → BidirComplete w → Certified w → Sites Fragment w
      → LevelReady Fragment Γ (typeSort a)
      → Σ[ n ∈ Fuel ] (∀ fl → n ≤F fl → Σ[ e ∈ (Γ ⊢ u ∶ a) ]
        (runTCM (inferType Γ u) (MkTCEnv rs fl) ≡ Right (a , e)) ×
        (Certified e × Chain Γ a levelType))

@0 set-conversion : (Γ : Context α) (u v : Term α) (fl : Fuel) (env : TCEnv) → ∀ {d}
  → runTCM (checkTypeF {{fl = fl}} Γ (TSort (STyp u)) (sortType (STyp (TLSuc v)))) env ≡ Right d
  → Γ ⊢ STyp (TLSuc u) ≅ˢ STyp (TLSuc v)
set-conversion Γ u v None env ()
set-conversion Γ u v = checked-sort Γ u (STyp (TLSuc v))
@0 set-sound : (Γ : Context α) (x : Expr u) (y : Expr v) (env : TCEnv) → ∀ {d}
  → runTCM (checkType Γ (TSort (STyp u)) (sortType (STyp (TLSuc v)))) env ≡ Right d
  → evaluate x ≡ evaluate y
set-sound {u = u} {v} Γ x y env h with set-conversion Γ u v (tcFuel env) env (check-worker env h)
... | CSortRefl = trans (sym (agrees Γ x)) (trans (N.unique (numeric Γ x) (numeric Γ y)) (agrees Γ y))
... | CSortTyp p q =
  let e = N.equal-height (numeric Γ (s x)) (numeric Γ (s y)) p q
  in inj (trans (sym (agrees Γ (s x))) (trans e (agrees Γ (s y))))
  where
    inj : ∀ {i j} → Suc i ≡ Suc j → i ≡ j
    inj refl = refl
