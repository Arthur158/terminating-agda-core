{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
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
import Agda.Core.Metatheory.IndexSolution as V
import Agda.Core.Metatheory.EliminationCompleteness as E

module Agda.Core.Metatheory.IndexLevels
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

open E.Helpers
open N using (Numeric; height; base; rise; join)
private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α

private
  @0 level-head : ∀ {α} {Γ : Context α} {u} → Numeric Γ u → Term α
  level-head (base _) = TLZero
  level-head (rise {t = t} _ _) = TLSuc t
  level-head (join {l = l} {r} _ _ _) = TLMax l r

  @0 reduces : (a : Numeric Γ u) → ReducesTo Γ u (level-head a)
  reduces (base p) = p
  reduces (rise p _) = p
  reduces (join p _ _) = p

  @0 route : (a : Numeric Γ u) (b : Numeric Γ v) → V.Fallback (level-head a) (level-head b)
  route (base _) (base _) = V.zero-zero
  route (base _) (rise _ _) = V.zero-suc
  route (base _) (join _ _ _) = V.zero-max
  route (rise _ _) (base _) = V.suc-zero
  route (rise _ _) (rise _ _) = V.suc-suc
  route (rise _ _) (join _ _ _) = V.suc-max
  route (join _ _ _) (base _) = V.max-zero
  route (join _ _ _) (rise _ _) = V.max-suc
  route (join _ _ _) (join _ _ _) = V.max-max

-- Delete the level comparison, instantiating the remaining telescope
-- with the reduced left side exactly as in unifyFallback.
@0 delete-level : ∀ {α β r x q o} {Γ : Context α} {Δ : Context β} {σ : α ⇒ β}
  {u v t} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
  (a : Numeric Γ u) (b : Numeric Γ v) → height a ≡ height b → ReducesTo Γ t TLevel →
  V.Plan Γ (TelEq ls rs′ (telescopeDrop (singScope Γ) (ExtendTel q x levelType tel) (level-head a))) Δ σ o →
  V.Plan Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El levelSort t) tel)) Δ σ o
delete-level a b eq rt rest =
  let l , el = N.reduce-height a (reduces a)
      r , er = N.reduce-height b (reduces b)
  in V.delete-conv (reduces a) (reduces b) rt (route a b)
       (N.compare-levels l r (trans (sym el) (trans eq er))) rest

@0 equation : Term α → Term α → TelescopicEq α ("i" ◂ mempty)
equation u v = TelEq ("i" ↦ u ◂ TSNil) ("i" ↦ v ◂ TSNil) (ExtendTel QOmega "i" levelType EmptyTel)

opaque
  unfolding RScope ScopeThings telescopeDrop
  @0 equal : (rs : Singleton sig) (a : Numeric Γ u) (b : Numeric Γ v) → height a ≡ height b →
    Above (V.Result rs Γ (equation u v) Γ (idSubst (singScope Γ)))
  equal rs a b eq = V.solve {rs = rs} (delete-level a b eq ReducesTo-refl-Level V.done)

-- A failed numeric comparison sends the fallback to UnifyStuck at
-- every sufficient budget, regardless of the remaining equations.
@0 Stuck : ∀ {r} → Singleton sig → (Γ : Context α) → TelescopicEq α r → Set
Stuck rs Γ e = Above λ i j → Σ[ err ∈ String ]
  runTCM (unify {{fl = j}} Γ e) (MkTCEnv rs i) ≡ Right (UnifyStuck err)

private
  @0 rejected : (l : Numeric Γ u) (r : Numeric Γ v) → (height l ≡ height r → ⊥) →
    ∀ ρ j → Σ[ err ∈ String ] runTCM (convertTermCheck {{fl = j}} Γ u v levelType) ρ ≡ Left err
  rejected {Γ = Γ} {u} {v} l r neq ρ j
    with runTCM (convertTermCheck {{fl = j}} Γ u v levelType) ρ in eq
  ... | Left err = err , refl
  ... | Right cv = case N.different l r neq ρ j (cv , eq) of λ ()

opaque
  unfolding RScope ScopeThings caseTermSCons
  @0 different : ∀ {α r x q} {Γ : Context α} {u v t} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
    (rs : Singleton sig) (a : Numeric Γ u) (b : Numeric Γ v) → (height a ≡ height b → ⊥) →
    ReducesTo Γ t TLevel →
    Stuck rs Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El levelSort t) tel))
  different {x = x} {q} {Γ} {u} {v} {t} {ls} {rs′} {tel} rs a b neq rt =
    let n , h = pair (pair (reduce-ok {rs = rs} (reduces a)) (reduce-ok {rs = rs} (reduces b)))
                     (reduce-ok {rs = rs} rt)
        l , el = N.reduce-height a (reduces a)
        r , er = N.reduce-height b (reduces b)
    in More {{n}} , λ where
      i (More {{j}}) m (FLeMore k) →
        let ((p , eu) , (s , ev)) , w , ew = h i j (fLe-trans (fLe-step n) m) k
            err , ec = rejected l r (λ eq → neq (trans el (trans eq (sym er)))) (MkTCEnv rs i) j
        in go i j p s w err eu ev ew ec
    where
    @0 go : ∀ i j (p : ReducesTo Γ u (level-head a)) (s : ReducesTo Γ v (level-head b))
      (w : ReducesTo Γ t TLevel) err →
      (let ρ = MkTCEnv rs i) →
      runTCM (reduceTo Γ u) ρ ≡ Right (level-head a ⟨ p ⟩) →
      runTCM (reduceTo Γ v) ρ ≡ Right (level-head b ⟨ s ⟩) →
      runTCM (reduceTo Γ t) ρ ≡ Right (TLevel ⟨ w ⟩) →
      runTCM (convertTermCheck {{fl = j}} Γ (level-head a) (level-head b) levelType) ρ ≡ Left err →
      Σ[ msg ∈ String ] runTCM (unify {{fl = More {{j}}}} Γ
        (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El levelSort t) tel))) ρ ≡ Right (UnifyStuck msg)
    go i j p s w err eu ev ew ec rewrite eu | ev | ew
      | V.fallback-route {x = x} {l = TLZero} Γ q TLevel ls rs′ tel j (route a b) | ec = _ , refl

-- A structural witness for the stable fallback in an indexed branch.
data Mismatch (Γ : Context α) : ∀ {r} → TelescopicEq α r → Set where
  unequal : ∀ {r x q u v t} {ls rs′ : TermS α r} {tel : Telescope (α ▸ x) r}
    (a : Numeric Γ u) (b : Numeric Γ v) → (height a ≡ height b → ⊥) →
    ReducesTo Γ t TLevel →
    Mismatch Γ (TelEq (x ↦ u ◂ ls) (x ↦ v ◂ rs′) (ExtendTel q x (El levelSort t) tel))

@0 stuck : ∀ {r} {e : TelescopicEq α r} {Γ : Context α} (rs : Singleton sig) →
  Mismatch Γ e → Stuck rs Γ e
stuck rs (unequal a b neq rt) = different rs a b neq rt
