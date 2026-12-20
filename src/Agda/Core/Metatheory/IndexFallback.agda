{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Unification
open import Agda.Core.Checkers.Unifier
open import Agda.Core.Checkers.Converter using (convertTermCheck; reduceTo)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.DependentCompleteness using (Above)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-Level; ReducesTo-refl-LZero; ReducesTo-refl-LMax; ReducesTo-refl-LSuc)
import Agda.Core.Metatheory.NumericLevels as N
import Agda.Core.Metatheory.EliminationCompleteness as E

module Agda.Core.Metatheory.IndexFallback
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open E.Helpers
open N using (Numeric; height; base; rise; join)
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α

-- These reduced heads reach the converter without a variable or
-- constructor decision. Argument supplies the actual conversion evidence.
data Fallback {α : Scope Name} : Term α → Term α → Set where
  zero-zero : Fallback TLZero TLZero
  zero-suc : ∀ {v} → Fallback TLZero (TLSuc v)
  zero-max : ∀ {v w} → Fallback TLZero (TLMax v w)
  suc-zero : ∀ {u} → Fallback (TLSuc u) TLZero
  suc-suc : ∀ {u v} → Fallback (TLSuc u) (TLSuc v)
  suc-max : ∀ {u v w} → Fallback (TLSuc u) (TLMax v w)
  max-zero : ∀ {u v} → Fallback (TLMax u v) TLZero
  max-suc : ∀ {u v w} → Fallback (TLMax u v) (TLSuc w)
  max-max : ∀ {u v w t} → Fallback (TLMax u v) (TLMax w t)
  defs : ∀ {d} → Fallback (TDef d) (TDef d)
  apps : ∀ {f u} → Fallback (TApp f u) (TApp f u)
  projs : ∀ {rn u x} → Fallback (TProj {rn = rn} u x) (TProj {rn = rn} u x)
  sorts : ∀ {s} → Fallback (TSort s) (TSort s)
  types : ∀ {d ps ix} → Fallback (TData d ps ix) (TData d ps ix)
  level : Fallback TLevel TLevel

@0 fallback-route : ∀ {α r x l u v} (Γ : Context α) q (w : Term α) (ls rs′ : TermS α r)
    (tel : Telescope (α ▸ x) r) j → Fallback u v →
    unifyHead {{fl = j}} {e₀ = x} Γ q u v (STyp l) w ls rs′ tel refl ≡
    unifyFallback {{fl = j}} {e₀ = x} Γ q u v (STyp l) w ls rs′ tel
fallback-route _ _ _ _ _ _ _ zero-zero = refl
fallback-route _ _ _ _ _ _ _ zero-suc = refl
fallback-route _ _ _ _ _ _ _ zero-max = refl
fallback-route _ _ _ _ _ _ _ suc-zero = refl
fallback-route _ _ _ _ _ _ _ suc-suc = refl
fallback-route _ _ _ _ _ _ _ suc-max = refl
fallback-route _ _ _ _ _ _ _ max-zero = refl
fallback-route _ _ _ _ _ _ _ max-suc = refl
fallback-route _ _ _ _ _ _ _ max-max = refl
fallback-route _ _ _ _ _ _ _ defs = refl
fallback-route _ _ _ _ _ _ _ apps = refl
fallback-route _ _ _ _ _ _ _ projs = refl
fallback-route _ _ _ _ _ _ _ sorts = refl
fallback-route _ _ _ _ _ _ _ types = refl
fallback-route _ _ _ _ _ _ _ level = refl

@0 level-head : ∀ {α} {Γ : Context α} {u} → Numeric Γ u → Term α
level-head (base _) = TLZero
level-head (rise {t = t} _ _) = TLSuc t
level-head (join {l = l} {r} _ _ _) = TLMax l r

@0 reduces : (a : Numeric Γ u) → ReducesTo Γ u (level-head a)
reduces (base p) = p
reduces (rise p _) = p
reduces (join p _ _) = p

@0 route : (a : Numeric Γ u) (b : Numeric Γ v) → Fallback (level-head a) (level-head b)
route (base _) (base _) = zero-zero
route (base _) (rise _ _) = zero-suc
route (base _) (join _ _ _) = zero-max
route (rise _ _) (base _) = suc-zero
route (rise _ _) (rise _ _) = suc-suc
route (rise _ _) (join _ _ _) = suc-max
route (join _ _ _) (base _) = max-zero
route (join _ _ _) (rise _ _) = max-suc
route (join _ _ _) (join _ _ _) = max-max

-- A failed numeric comparison sends the fallback to UnifyStuck at
-- every sufficient budget, regardless of the remaining equations.
@0 Stuck : ∀ {r} → Singleton sig → (Γ : Context α) → TelescopicEq α r → Set
Stuck rs Γ e = Above λ i j → Σ[ err ∈ String ]
  runTCM (unify {{fl = j}} Γ e) (MkTCEnv rs i) ≡ Right (UnifyStuck err)

private
  @0 rejected : (Γ ⊢ u ≅ v ∶ levelType → ⊥) →
    ∀ ρ j → Σ[ err ∈ String ] runTCM (convertTermCheck {{fl = j}} Γ u v levelType) ρ ≡ Left err
  rejected {Γ = Γ} {u} {v} no ρ j
    with runTCM (convertTermCheck {{fl = j}} Γ u v levelType) ρ in eq
  ... | Left err = err , refl
  ... | Right cv = case no cv of λ ()

opaque
  unfolding RScope ScopeThings caseTermSCons
  @0 incompatible : ∀ {α r x q} {Γ : Context α} {u v t a b} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
    (rs : Singleton sig) → ReducesTo Γ u a → ReducesTo Γ v b → Fallback a b →
    (Γ ⊢ a ≅ b ∶ levelType → ⊥) →
    ReducesTo Γ t TLevel →
    Stuck rs Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El levelSort t) tel))
  incompatible {x = x} {q} {Γ} {u} {v} {t} {a} {b} {ls} {rs′} {tel} rs ra rb path no rt =
    let n , h = pair (pair (reduce-ok {rs = rs} ra) (reduce-ok {rs = rs} rb))
                     (reduce-ok {rs = rs} rt)
    in More {{n}} , λ where
      i (More {{j}}) m (FLeMore k) →
        let ((p , eu) , (s , ev)) , w , ew = h i j (fLe-trans (fLe-step n) m) k
            err , ec = rejected no (MkTCEnv rs i) j
        in go i j p s w err eu ev ew ec
    where
    @0 go : ∀ i j (p : ReducesTo Γ u a) (s : ReducesTo Γ v b)
      (w : ReducesTo Γ t TLevel) err →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (a ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (b ⟨ s ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (TLevel ⟨ w ⟩) →
      runTCM (convertTermCheck {{fl = j}} Γ a b levelType) ρ ≡ Left err →
      Σ[ msg ∈ String ] runTCM (unify {{fl = More {{j}}}} Γ
        (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El levelSort t) tel))) ρ ≡ Right (UnifyStuck msg)
    go i j p s w err eu ev ew ec rewrite eu | ev | ew
      | fallback-route {x = x} {l = TLZero} Γ q TLevel ls rs′ tel j path | ec = _ , refl

  @0 different : ∀ {α r x q} {Γ : Context α} {u v t} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
    (rs : Singleton sig) (a : Numeric Γ u) (b : Numeric Γ v) → (height a ≡ height b → ⊥) →
    ReducesTo Γ t TLevel →
    Stuck rs Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El levelSort t) tel))
  different rs a b neq rt =
    let l , el = N.reduce-height a (reduces a)
        r , er = N.reduce-height b (reduces b)
    in incompatible rs (reduces a) (reduces b) (route a b)
         (λ d → neq (trans el (trans (N.conversion-sound d l r) (sym er)))) rt

-- A structural witness for the stable fallback in an indexed branch.
data Mismatch (Γ : Context α) : ∀ {r} → TelescopicEq α r → Set where
  apart : ∀ {r x q u v t a b} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r} →
    ReducesTo Γ u a → ReducesTo Γ v b → Fallback a b →
    (Γ ⊢ a ≅ b ∶ levelType → ⊥) → ReducesTo Γ t TLevel →
    Mismatch Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El levelSort t) tel))
  unequal : ∀ {r x q u v t} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
    (a : Numeric Γ u) (b : Numeric Γ v) → (height a ≡ height b → ⊥) →
    ReducesTo Γ t TLevel →
    Mismatch Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El levelSort t) tel))

@0 stuck : ∀ {r} {e : TelescopicEq α r} {Γ : Context α} (rs : Singleton sig) →
  Mismatch Γ e → Stuck rs Γ e
stuck rs (unequal a b neq rt) = different rs a b neq rt
stuck rs (apart ra rb path no rt) = incompatible rs ra rb path no rt
