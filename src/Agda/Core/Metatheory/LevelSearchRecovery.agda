{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Checkers.Converter using (convertTermCheck)
open import Agda.Core.Metatheory.ReductionSubst using (Equations)
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.TypedOpenLevels using (Application; module In)
import Agda.Core.Metatheory.ComputedLevelType as C
import Agda.Core.Metatheory.LevelTree as T
import Agda.Core.Metatheory.LevelTreeSearch as S
import Agda.Core.Metatheory.OpenLevelRecovery as R

module Agda.Core.Metatheory.LevelSearchRecovery
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v m n f g : Term α
  @0 a : Type α

-- A bounded search for evidence is separate from the production checker.
-- A successful search returns either a sufficient checker bound or a
-- refutation. Only the former needs a bound on the checker itself.
@0 Found : ∀ {X : Set} → (Fuel → Maybe X) → Set
Found {X} p = S.Above (λ i → Σ[ x ∈ X ] p i ≡ Just x)

@0 find-tree : T.Tree Γ u n → S.Declared Γ n → Found (λ i → S.search Γ i i u)
find-tree t h with S.complete t h
... | d , k , run = maxFuel d k , λ i e →
  let p , eq = run i (fLe-trans (fLe-maxR d k) e) i (fLe-trans (fLe-maxL d k) e)
  in (_ , p) , eq

@0 classify : (rs : Singleton sig) (Γ : Context α) (u v : Term α) (a : Type α) → Fuel →
  Maybe (Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v a))
    (Γ ⊢ u ≅ v ∶ a → ⊥))
classify rs Γ u v a i = do
  h ← C.inspect rs i Γ a
  _ , l ← S.search Γ i i u
  _ , r ← S.search Γ i i v
  Just (C.compare-at rs h l r)

@0 classify-ok : (rs : Singleton sig) → C.LevelAt Γ a →
  T.Tree Γ u m → S.Declared Γ m → T.Tree Γ v n → S.Declared Γ n →
  Found (classify rs Γ u v a)
classify-ok {Γ = Γ} {a} {u} {v = v} rs h l p r q
  with S.both (C.inspect-ok {Γ = Γ} {a = a} rs h) (S.both (find-tree l p) (find-tree r q))
... | k , run = k , done
  where
  @0 done : ∀ i → k ≤F i → Σ[ x ∈ _ ] classify rs Γ u v a i ≡ Just x
  done i e with run i e
  ... | (_ , h₁) , ((_ , _) , h₂) , ((_ , _) , h₃) rewrite h₁ | h₂ | h₃ = _ , refl

@0 call : (Γ : Context α) (f u : Term α) → Fuel → Maybe (Application Γ f u)
call Γ f u i with S.expose Γ f i
... | Just (TLam x b , h) = do
  t ← S.search Γ i i (TApp f u)
  Just ((⟨ x ⟩ (b , h)) , t)
... | _ = Nothing

@0 call-ok : In.Lambda Γ f → T.Tree Γ (TApp f u) n → S.Declared Γ n →
  Found (call Γ f u)
call-ok {Γ = Γ} {f} {u} (⟨ x ⟩ (b , p)) t h
  with S.both (S.exposes (sing sig) p) (find-tree t h)
... | k , run = k , done
  where
  @0 done : ∀ i → k ≤F i → Σ[ a ∈ _ ] call Γ f u i ≡ Just a
  done i e with run i e
  ... | (_ , h₁) , (_ , h₂) rewrite h₁ | h₂ = _ , refl

module At {@0 σ : α ⇒ β} {@0 Γ Δ} (@0 eq : Equations σ Γ Δ) where
  @0 recover : ∀ {f g x y a} (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
    Fuel → Maybe (R.At.Outcome eq rs n)
  recover {f} {g} {x} {y} {a} rs n i = do
    h ← C.inspect rs i Δ (substType σ a)
    l ← call Δ (substTerm σ f) (substTerm σ x) i
    r ← call Δ (substTerm σ g) (substTerm σ y) i
    Just (R.At.computed eq rs n h l r)

  @0 recover-ok : ∀ {f g x y a m k} (rs : Singleton sig) (n : Γ ⊢ TApp f x ~ TApp g y ∶ a) →
    C.LevelAt Δ (substType σ a) →
    In.Lambda Δ (substTerm σ f) → T.Tree Δ (substTerm σ (TApp f x)) m → S.Declared Δ m →
    In.Lambda Δ (substTerm σ g) → T.Tree Δ (substTerm σ (TApp g y)) k → S.Declared Δ k →
    Found (recover rs n)
  recover-ok {a = a} rs n h f l p g r q
    with S.both (C.inspect-ok {Γ = Δ} {a = substType σ a} rs h)
      (S.both (call-ok f l p) (call-ok g r q))
  ... | k , run = k , done
    where
    @0 done : ∀ i → k ≤F i → Σ[ a ∈ _ ] recover rs n i ≡ Just a
    done i e with run i e
    ... | (_ , h₁) , (_ , h₂) , (_ , h₃) rewrite h₁ | h₂ | h₃ = _ , refl
