{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Metatheory.SizeDomain using (Access; enter)

-- Constructive disjunctive termination via H-closure. A candidate for the
-- next point must be related to *every* point already chosen.
module Agda.Core.Metatheory.Disjunctive {A : Set} where

Rel = A → A → Set
Pred = A → Set

private variable
  P Q : Pred
  R S : Rel

data Bar (R : Rel) (P : Pred) : Set where
  node : (∀ x → P x → Bar R (λ y → P y × R x y)) → Bar R P

@0 restrict : (∀ x → P x → Q x) → Bar R Q → Bar R P
restrict f (node rec) = node λ x p →
  restrict (λ y h → f y (fst h) , snd h) (rec x (f x p))

-- With the relation fixed, partition the remaining candidates into
-- two classes. Choosing a point consumes a subtree on its own side.
@0 merge : Bar R P → Bar R Q → Bar R (λ x → Either (P x) (Q x))
merge (node l) (node r) = node λ where
  x (Left p) → restrict (λ where
    y (Left u , e) → Left (u , e)
    y (Right v , _) → Right v)
    (merge (l x p) (node r))
  x (Right q) → restrict (λ where
    y (Left u , _) → Left u
    y (Right v , e) → Right (v , e))
    (merge (node l) (r x q))

-- After choosing x, every later point must bear one of the two
-- relations to x. Split on that evidence, then merge the two bars.
@0 combine : Bar R P → Bar S Q →
  Bar (λ x y → Either (R x y) (S x y)) (λ x → P x × Q x)
combine (node l) (node r) = node λ where
  x (p , q) → restrict (λ where
    y ((u , v) , Left a) → Left ((u , a) , v)
    y ((u , v) , Right b) → Right (u , (v , b)))
    (merge (combine (l x p) (node r)) (combine (node l) (r x q)))

@0 from-access : ∀ x → Access R x → Bar R (R x)
from-access x (enter rec) = node λ y e →
  restrict (λ _ h → snd h) (from-access y (rec y e))

@0 total : (∀ x → Access R x) → Bar R (λ _ → ⊤)
total wf = node λ x _ → restrict (λ _ h → snd h) (from-access x (wf x))

-- Transitivity of the relation being covered ensures a whole path
-- satisfies the pairwise condition of the bar.
@0 covered : (∀ x y z → S x y → S y z → S x z) →
  (∀ x y → S x y → R x y) → Bar R P →
  ∀ x → P x → (∀ y → S x y → P y) → Access S x
covered transitive f (node rec) x p next = enter λ y e →
  covered transitive f (rec x p) y (next y e , f x y e) λ z d →
    let h = transitive x y z e d in next z h , f x z h

@0 transfer : (∀ x y → S x y → R x y) → Bar R P → Bar S P
transfer f (node rec) = node λ x p →
  restrict (λ y h → fst h , f x y (snd h)) (transfer f (rec x p))

@0 well-founded : (∀ x y z → R x y → R y z → R x z) →
  Bar R (λ _ → ⊤) → ∀ x → Access R x
well-founded tr tree x = covered tr (λ _ _ h → h) tree x tt (λ _ _ → tt)
