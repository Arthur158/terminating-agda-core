{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-refl-LZero; ReducesTo-refl-LSuc; ReducesTo-refl-LMax; ReducesTo-refl-Level)
open import Agda.Core.Metatheory.LevelComparison
open import Agda.Core.Metatheory.NeutralReduction using (neutral)
open import Agda.Core.Metatheory.ConversionArguments using (Argument; levels; arg-ok; identical; irrelevant)
open import Agda.Core.Metatheory.CheckerCompleteness using (EventuallyOkGen)
open import Agda.Core.Checkers.Converter using (convertTermCheck)
import Agda.Core.Metatheory.OpenLevels as O
import Agda.Core.Metatheory.SymbolicLevels as S

module Agda.Core.Metatheory.LevelTree
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v w l r m n : Term α
  @0 k : Index

-- Both indices matter. Each edge stores an actual weak-head run of
-- the source, while the result index contains only symbolic syntax.
data Tree (Γ : Context α) : Term α → Term α → Set where
  atom : ∀ {x} → ReducesTo Γ u (TVar x) → lookupLet Γ (proj₂ x) ≡ Nothing → Tree Γ u (TVar x)
  base : ReducesTo Γ u TLZero → Tree Γ u TLZero
  rise : ReducesTo Γ u (TLSuc v) → Tree Γ v n → Tree Γ u (TLSuc n)
  join : ReducesTo Γ u (TLMax v w) → Tree Γ v m → Tree Γ w n → Tree Γ u (TLMax m n)

@0 expr : Tree Γ u n → O.Expr Γ n
expr (atom _ h) = O.var h
expr (base _) = O.base
expr (rise _ a) = O.rise (expr a)
expr (join _ a b) = O.join (expr a) (expr b)

@0 map-run : (∀ {w} → ReducesTo Γ u w → ReducesTo Γ v w) → Tree Γ u n → Tree Γ v n
map-run f (atom p h) = atom (f p) h
map-run f (base p) = base (f p)
map-run f (rise p a) = rise (f p) a
map-run f (join p a b) = join (f p) a b

private
  data Head (Γ : Context α) : Term α → Term α → Set where
    x : ∀ {i} → Head Γ (TVar i) (TVar i)
    z : Head Γ TLZero TLZero
    s : Tree Γ u m → Head Γ (TLSuc u) (TLSuc m)
    mx : Tree Γ u m → Tree Γ v n → Head Γ (TLMax u v) (TLMax m n)

  @0 expose : Tree Γ u n → ReducesTo Γ u v → Head Γ v n
  expose (atom p h) q with ReducesTo-det p q
  ... | refl = x
  expose (base p) q with ReducesTo-det p q
  ... | refl = z
  expose (rise p a) q with ReducesTo-det p q
  ... | refl = s a
  expose (join p a b) q with ReducesTo-det p q
  ... | refl = mx a b

  @0 det : Tree Γ u m → Tree Γ u n → m ≡ n
  det (atom p h) b with expose b p
  ... | x = refl
  det (base p) b with expose b p
  ... | z = refl
  det (rise p a) b with expose b p
  ... | s c = cong TLSuc (det a c)
  det (join p a b) c with expose c p
  ... | mx d e = cong₂ TLMax (det a d) (det b e)

  @0 advance-tree : Tree Γ u n → ReducesTo Γ u v → Tree Γ v n
  advance-tree (atom p h) q with ReducesTo-det p q
  ... | refl = atom (neutral (CNVar h)) h
  advance-tree (base p) q with ReducesTo-det p q
  ... | refl = base ReducesTo-refl-LZero
  advance-tree (rise p a) q with ReducesTo-det p q
  ... | refl = rise ReducesTo-refl-LSuc a
  advance-tree (join p a b) q with ReducesTo-det p q
  ... | refl = join ReducesTo-refl-LMax a b

  @0 neu : ∀ {a} → Γ ⊢ u ~ v ∶ a → Tree Γ u m → Tree Γ v n → m ≡ n
  neu d a b with expose b (neutral d) | d
  ... | x | CNVar _ = det a b

@0 reflect : Tree Γ u m → Tree Γ v n → Γ ⊢ u +[ k ]≤ˡ v → Γ ⊢ m +[ k ]≤ˡ n
reflect a b LLRefl rewrite det a b = LLRefl
reflect a b LLZero with expose a ReducesTo-refl-LZero
... | z = LLZero
reflect a b (LLSucL p) with expose a ReducesTo-refl-LSuc
... | s c = LLSucL (reflect c b p)
reflect a b (LLSucR p) with expose b ReducesTo-refl-LSuc
... | s c = LLSucR (reflect a c p)
reflect a b (LLSucBoth p) with expose b ReducesTo-refl-LSuc
... | s c = LLSucBoth (reflect a c p)
reflect a b (LLMaxL p q) with expose a ReducesTo-refl-LMax
... | mx c d = LLMaxL (reflect c b p) (reflect d b q)
reflect a b (LLMaxR1 p) with expose b ReducesTo-refl-LMax
... | mx c d = LLMaxR1 (reflect a c p)
reflect a b (LLMaxR2 p) with expose b ReducesTo-refl-LMax
... | mx c d = LLMaxR2 (reflect a d p)
reflect a b (LLRedL h p) = reflect (advance-tree a h) b p
reflect a b (LLRedR h p) = reflect a (advance-tree b h) p
reflect a b (LLNeu d) rewrite neu d a b = LLRefl

@0 reflect-term : Tree Γ u m → Tree Γ v n → Γ ⊢ u ≅ v ∶ levelType → Γ ⊢ m ≅ n ∶ levelType
reflect-term a b CRefl rewrite det a b = CRefl
reflect-term a b (CPropIrrel ())
reflect-term a b (CTyRed p d) with ReducesTo-det ReducesTo-refl-Level p
... | refl = reflect-term a b d
reflect-term a b (CRedL p d) = reflect-term (advance-tree a p) b d
reflect-term a b (CRedR p d) = reflect-term a (advance-tree b p) d
reflect-term a b (CLevel p q) = CLevel (reflect a b p) (reflect b a q)
reflect-term a b (CNeu d) rewrite neu d a b = CRefl

private
  @0 fixed : Tree Γ u n → ReducesTo Γ n n
  fixed a = S.fixed (O.symbolic (expr a))

  @0 restore : Tree Γ v n → Path Γ u k n → Path Γ u k v
  restore a (at-zero p) with ReducesTo-det (fixed a) p
  ... | refl with a
  ...   | base h = at-zero h
  restore a (at-suc p) with ReducesTo-det (fixed a) p
  ... | refl with a
  ...   | rise h b = at-suc h
  restore a (at-var p) with ReducesTo-det (fixed a) p
  ... | refl with a
  ...   | atom h e = at-var h
  restore a (at-self p q) with ReducesTo-det (fixed a) p
  ... | refl with a
  ...   | atom h e = at-self h q
  restore a (under-suc p q) with ReducesTo-det (fixed a) p
  ... | refl with a
  ...   | rise h b = under-suc h (restore b q)
  restore a (consume p q) with ReducesTo-det (fixed a) p
  ... | refl with a
  ...   | rise h b = consume h (restore b q)
  restore a (consume-var p q) with ReducesTo-det (fixed a) p
  ... | refl with a
  ...   | rise h b = consume-var h (restore b q)
  restore a (left-max p q) with ReducesTo-det (fixed a) p
  ... | refl with a
  ...   | join h b c = left-max h (restore b q)
  restore a (right-max p q) with ReducesTo-det (fixed a) p
  ... | refl with a
  ...   | join h b c = right-max h (restore c q)

@0 rebuild : Tree Γ u m → Tree Γ v n → Below Γ m k n → Below Γ u k v
rebuild a b (free p q) with ReducesTo-det (fixed a) p
... | refl with a
...   | atom h e = free h (restore b q)
rebuild a b (bottom p q) with ReducesTo-det (fixed a) p
... | refl with a
...   | base h = bottom h (restore b q)
rebuild a b (successor p q) with ReducesTo-det (fixed a) p
... | refl with a
...   | rise h c = successor h (rebuild c b q)
rebuild a b (maximum-of p q r) with ReducesTo-det (fixed a) p
... | refl with a
...   | join h c d = maximum-of h (rebuild c b q) (rebuild d b r)

-- Keep the refutation at the symbolic indices. Callers may compare
-- residual heads but need to refute conversion of the original terms.
@0 compare-trees : Tree Γ u m → Tree Γ v n →
  Either (Argument Γ u v levelType) (Γ ⊢ m ≅ n ∶ levelType → ⊥)
compare-trees a b with O.compare-levels (expr a) (expr b)
... | Right bad = Right bad
... | Left (levels p q) = Left (levels (rebuild a b p) (rebuild b a q))
... | Left (irrelevant ())
... | Left (identical _) =
  let e = expr a
      p = O.complete {k = Zero} e e (S.sound (O.symbolic e) (O.symbolic e) LLRefl)
  in Left (levels (rebuild a b p) (rebuild b a p))

@0 residual : Tree Γ u n → Σ[ w ∈ Term _ ] ReducesTo Γ u w × Tree Γ w n
residual (atom p h) = _ , p , atom (neutral (CNVar h)) h
residual (base p) = _ , p , base ReducesTo-refl-LZero
residual (rise p a) = _ , p , rise ReducesTo-refl-LSuc a
residual (join p a b) = _ , p , join ReducesTo-refl-LMax a b

@0 decide : (rs : Singleton sig) → Tree Γ u m → Tree Γ v n →
  Either (EventuallyOkGen rs (λ i → convertTermCheck {{fl = i}} Γ u v levelType))
    (Γ ⊢ u ≅ v ∶ levelType → ⊥)
decide {Γ = Γ} rs a b with compare-trees a b
... | Right bad = Right λ cv → bad (reflect-term a b cv)
... | Left p = Left (arg-ok rs Γ p)
