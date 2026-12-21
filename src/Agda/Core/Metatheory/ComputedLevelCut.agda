{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.LevelCut
open import Agda.Core.Metatheory.OpenLevels as O using (symbolic)
open import Agda.Core.Metatheory.SymbolicLevels using (fixed)
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.NeutralReduction using (neutral)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-LZero; ReducesTo-refl-LSuc; ReducesTo-refl-LMax)
open import Agda.Core.Metatheory.ReductionSubst using (Law; IsStableWHNF)

open import Agda.Core.Metatheory.LevelComparison using (same-name)
open import Agda.Core.Metatheory.StableConversion using (canonical)
open import Agda.Core.Checkers.Converter using (synEqTerm)

module Agda.Core.Metatheory.ComputedLevelCut
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α β : Scope Name
  @0 Γ : Context α
  @0 u v w : Term α
  @0 i j : Index
  @0 s t r : Sort α

-- Any number of computations can occur between level constructors.
data Expr (Γ : Context α) : Term α → Set where
  var : ∀ {x} → lookupLet Γ (proj₂ x) ≡ Nothing → Expr Γ (TVar x)
  base : Expr Γ TLZero
  rise : Expr Γ u → Expr Γ (TLSuc u)
  join : Expr Γ u → Expr Γ v → Expr Γ (TLMax u v)
  via : ReducesTo Γ u v → IsStableWHNF v → Expr Γ v → Expr Γ u

@0 embed : O.Expr Γ u → Expr Γ u
embed (O.var h) = var h
embed O.base = base
embed (O.rise p) = rise (embed p)
embed (O.join p q) = join (embed p) (embed q)

@0 pred-expr : Expr Γ (TLSuc u) → Expr Γ u
pred-expr (rise a) = a
pred-expr (via h _ a) with ReducesTo-det h ReducesTo-refl-LSuc
... | refl = pred-expr a

@0 parts : Expr Γ (TLMax u v) → Expr Γ u × Expr Γ v
parts (join a b) = a , b
parts (via h _ a) with ReducesTo-det h ReducesTo-refl-LMax
... | refl = parts a

@0 known : Expr Γ v → (h : IsStableWHNF v) → canonical v ≡ Just h
known base tt = refl
known (rise _) tt = refl
known (join _ _) tt = refl
known (via h k a) s with ReducesTo-det h (Agda.Core.Metatheory.CoreTypingMetatheory.ReducesTo-stuck-refl
  (λ rs → Agda.Core.Metatheory.ReductionSubst.isStableWHNF-stuck _ rs {EnvNil} {_} s))
... | refl = known a s

data Exposure (Γ : Context α) : Term α → Term α → Set where
  unchanged : ∀ {x} → Exposure Γ (TVar x) (TVar x)
  stable : IsStableWHNF v → Exposure Γ u v

@0 advance : Expr Γ u → ReducesTo Γ u v →
  Expr Γ v × Exposure Γ u v
advance (via h k a) r with ReducesTo-det h r
... | refl = a , stable k
advance (var e) r with ReducesTo-det r (fixed (symbolic (O.var e)))
... | refl = var e , unchanged
advance base r with ReducesTo-det r ReducesTo-refl-LZero
... | refl = base , stable tt
advance (rise a) r with ReducesTo-det r ReducesTo-refl-LSuc
... | refl = rise a , stable tt
advance (join a b) r with ReducesTo-det r ReducesTo-refl-LMax
... | refl = join a b , stable tt

@0 Hit : ∀ {A : Set} → Maybe A → Set
Hit {A} m = Σ[ a ∈ A ] (m ≡ Just a)

@0 atom : ∀ {a} → Expr Γ v → (n : Γ ⊢ u ~ v ∶ a) →
  Hit (inspect-computed (LLNeu n))
atom (var _) (CNVar {x = x} _) rewrite same-name x = ident , refl
atom (via h k b) n with ReducesTo-det h (neutral n)
... | refl = atom b n

@0 complete : Expr Γ u → Expr Γ v → (p : Γ ⊢ u +[ i ]≤ˡ v) → Hit (inspect-computed p)
complete a b LLRefl = ident , refl
complete a b LLZero = bottom , refl
complete a b (LLSucL p) with complete (pred-expr a) b p
... | k , e rewrite e = riseL k , refl
complete a b (LLSucR p) with complete a (pred-expr b) p
... | k , e rewrite e = riseR k , refl
complete a b (LLSucBoth p) with complete a (pred-expr b) p
... | k , e rewrite e = both k , refl
complete a c (LLMaxL p q) with complete (fst (parts a)) c p | complete (snd (parts a)) c q
... | k , e | l , f rewrite e | f = split k l , refl
complete a b (LLMaxR1 p) with complete a (fst (parts b)) p
... | k , e rewrite e = max₁ k , refl
complete a b (LLMaxR2 p) with complete a (snd (parts b)) p
... | k , e rewrite e = max₂ k , refl
complete a b (LLRedL h p) with advance a h
... | c , unchanged {x} rewrite same-name x = complete c b p
... | c , stable t with complete c b p
...   | k , e rewrite known c t | e = redL (reduce-step h t) k , refl
complete a b (LLRedR h p) with advance b h
... | c , unchanged {x} rewrite same-name x = complete a c p
... | c , stable t with complete a c p
...   | k , e rewrite known c t | e = redR (reduce-step h t) k , refl
complete a b (LLNeu n) = atom b n

@0 recover : Expr Γ u → Expr Γ v → Γ ⊢ u +[ i ]≤ˡ v → By (computed Γ) u i v
recover a b p = fst (complete a b p)

@0 trans-level : Expr Γ u → Expr Γ v → Expr Γ w →
  Γ ⊢ u +[ i ]≤ˡ v → Γ ⊢ v +[ j ]≤ˡ w → Γ ⊢ u +[ plus i j ]≤ˡ w
trans-level a b c p q = emit-computed (compose-bound (recover a b p) (recover b c q))

data OpenSort (Γ : Context α) : Sort α → Set where
  set-level : Expr Γ u → OpenSort Γ (STyp u)
  prop-level : Expr Γ u → OpenSort Γ (SProp u)
  strict-level : Expr Γ u → OpenSort Γ (SSSet u)
  inf : ∀ n → OpenSort Γ (SInf n)
  prop-inf : ∀ n → OpenSort Γ (SPropInf n)
  strict-inf : ∀ n → OpenSort Γ (SSSetInf n)

@0 complete-sort : OpenSort Γ s → OpenSort Γ t → (p : Γ ⊢ s ≅ˢ t) → Hit (read-computed-sort p)
complete-sort a b CSortRefl = exact , refl
complete-sort (set-level a) (set-level b) (CSortTyp p q) with complete a b p | complete b a q
... | h , e | k , f rewrite e | f = typ h k , refl
complete-sort (prop-level a) (prop-level b) (CSortProp p q) with complete a b p | complete b a q
... | h , e | k , f rewrite e | f = prop h k , refl
complete-sort (strict-level a) (strict-level b) (CSortSSet p q) with complete a b p | complete b a q
... | h , e | k , f rewrite e | f = sset h k , refl
complete-sort a b (CSortInf _ _ refl) = exact , refl
complete-sort a b (CSortPropInf _ _ refl) = exact , refl
complete-sort a b (CSortSSetInf _ _ refl) = exact , refl

@0 recover-sort : OpenSort Γ s → OpenSort Γ t → Γ ⊢ s ≅ˢ t → SortBy (computed Γ) s t
recover-sort a b p = fst (complete-sort a b p)

@0 trans-sort : OpenSort Γ s → OpenSort Γ t → OpenSort Γ r →
  Γ ⊢ s ≅ˢ t → Γ ⊢ t ≅ˢ r → Γ ⊢ s ≅ˢ r
trans-sort a b c p q = emit-computed-sort (compose-sort (recover-sort a b p) (recover-sort b c q))

@0 substitute : ∀ (σ : α ⇒ β) {Γ Δ s t} → Law σ Γ Δ → OpenSort Γ s → OpenSort Γ t →
  Γ ⊢ s ≅ˢ t → Δ ⊢ substSort σ s ≅ˢ substSort σ t
substitute σ h a b p = emit-computed-sort (move-sort h (recover-sort a b p))
