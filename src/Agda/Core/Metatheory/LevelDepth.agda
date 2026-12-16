{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Metatheory.CoreTypingMetatheory using (ReducesTo-det)
open import Agda.Core.Metatheory.CoreSubjectReduction using
  (ReducesTo-idem; ReducesTo-refl-LZero; ReducesTo-refl-LMax; ReducesTo-refl-LSuc)
open import Agda.Core.Metatheory.NumericLevels using
  (Fits; least; more; larger; left-bound; right-bound; through; self; offset; offset-suc;
   offset-zero; bound-max; lift-right; impossible)

module Agda.Core.Metatheory.LevelDepth
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 i j k : Index

-- Count successors along the deepest branch. An atom has depth zero.
-- No termination assumption is needed for a leaf, only that no successful
-- weak-head reduction can expose another successor or maximum there.
@0 atomic : Term α → Bool
atomic (TLSuc _) = False
atomic (TLMax _ _) = False
atomic _ = True

data Depth (Γ : Context α) : Term α → Index → Set where
  stop : ∀ {u} → (∀ {w} → ReducesTo Γ u w → atomic w ≡ True) → Depth Γ u Zero
  rise : ∀ {u a i} → ReducesTo Γ u (TLSuc a) → Depth Γ a i → Depth Γ u (Suc i)
  join : ∀ {u a b i j} → ReducesTo Γ u (TLMax a b)
    → Depth Γ a i → Depth Γ b j → Depth Γ u (larger i j)

@0 leaf : ReducesTo Γ u v → atomic v ≡ True → Depth Γ u Zero
leaf p h = stop λ q → transport (λ w → atomic w ≡ True) (ReducesTo-det p q) h

@0 unique : Depth Γ u i → Depth Γ u j → i ≡ j
unique (stop _) (stop _) = refl
unique (stop h) (rise p _) with h p
... | ()
unique (stop h) (join p _ _) with h p
... | ()
unique (rise p _) (stop h) with h p
... | ()
unique (rise p a) (rise q b) with ReducesTo-det p q
... | refl = cong Suc (unique a b)
unique (rise p _) (join q _ _) with ReducesTo-det p q
... | ()
unique (join p _ _) (stop h) with h p
... | ()
unique (join p _ _) (rise q _) with ReducesTo-det p q
... | ()
unique (join p a b) (join q c d) with ReducesTo-det p q
... | refl rewrite unique a c | unique b d = refl

@0 reduced : Depth Γ u i → ReducesTo Γ u v → Depth Γ v i
reduced (stop h) p = stop λ q → transport (λ w → atomic w ≡ True) (ReducesTo-idem p q) (h p)
reduced (rise p a) q with ReducesTo-det p q
... | refl = rise ReducesTo-refl-LSuc a
reduced (join p a b) q with ReducesTo-det p q
... | refl = join ReducesTo-refl-LMax a b

@0 unrise : Depth Γ (TLSuc u) i → Σ[ j ∈ Index ] Depth Γ u j × (i ≡ Suc j)
unrise (stop h) with h ReducesTo-refl-LSuc
... | ()
unrise (rise p a) with ReducesTo-det p ReducesTo-refl-LSuc
... | refl = _ , a , refl
unrise (join p _ _) with ReducesTo-det p ReducesTo-refl-LSuc
... | ()

@0 split : Depth Γ (TLMax u v) k → Σ[ i ∈ Index ] Σ[ j ∈ Index ]
  Depth Γ u i × (Depth Γ v j × (k ≡ larger i j))
split (stop h) with h ReducesTo-refl-LMax
... | ()
split (rise p _) with ReducesTo-det p ReducesTo-refl-LMax
... | ()
split (join p a b) with ReducesTo-det p ReducesTo-refl-LMax
... | refl = _ , _ , a , b , refl

open import Agda.Core.Metatheory.NeutralReduction using (neutral-left)

@0 neutral-atom : ∀ {a} → Γ ⊢ u ~ v ∶ a → atomic u ≡ True
neutral-atom (CNVar _) = refl
neutral-atom (CNDef _) = refl
neutral-atom (CNApp _ _ _) = refl
neutral-atom (CNProj _ _ _) = refl
neutral-atom (CNCase _ _ _ _ _ _ _ _ _ _ _) = refl

@0 sound : Γ ⊢ u +[ k ]≤ˡ v → Depth Γ u i → Depth Γ v j → Fits (offset i k) j
sound {i = i} LLRefl l r rewrite offset-zero i | unique l r = self _
sound LLZero l r rewrite unique l (leaf ReducesTo-refl-LZero refl) = least
sound (LLSucL d) l r with unrise l
... | _ , a , refl = sound d a r
sound (LLSucR d) l r with unrise r
... | _ , b , refl = lift-right (sound d l b)
sound {i = i} (LLSucBoth {ik = k} d) l r with unrise r
... | _ , b , refl rewrite offset-suc i k = more (sound d l b)
sound (LLMaxL {ik = k} d e) l r with split l
... | i , j , a , b , refl = bound-max i j k _ (sound d a r) (sound e b r)
sound (LLMaxR1 d) l r with split r
... | i , j , a , b , refl = through (sound d l a) (left-bound i j)
sound (LLMaxR2 d) l r with split r
... | i , j , a , b , refl = through (sound d l b) (right-bound i j)
sound (LLRedL p d) l r = sound d (reduced l p) r
sound (LLRedR p d) l r = sound d l (reduced r p)
sound (LLNeu n) l r rewrite unique l (leaf (neutral-left n) (neutral-atom n)) = least

@0 no-cycle : Depth Γ u i → Γ ⊢ TLSuc u +[ Zero ]≤ˡ u → ⊥
no-cycle {i = i} l d = impossible i
  (transport (λ j → Fits j i) (offset-zero (Suc i)) (sound d (rise ReducesTo-refl-LSuc l) l))

-- Downward closure lets a single known endpoint control a chain of casts.
@0 stopped : (v : Term α) → (∀ {w} → ReducesTo Γ v w → atomic w ≡ True) → atomic v ≡ True
stopped (TLSuc _) h = h ReducesTo-refl-LSuc
stopped (TLMax _ _) h = h ReducesTo-refl-LMax
stopped (TVar _) _ = refl
stopped (TDef _) _ = refl
stopped (TData _ _ _) _ = refl
stopped (TRec _ _) _ = refl
stopped (TDataCon _ _) _ = refl
stopped (TRecCon _ _) _ = refl
stopped (TLam _ _) _ = refl
stopped (TApp _ _) _ = refl
stopped (TProj _ _) _ = refl
stopped (TCase _ _ _ _ _) _ = refl
stopped (TPi _ _ _ _) _ = refl
stopped (TSort _) _ = refl
stopped (TLevel) _ = refl
stopped (TLZero) _ = refl
stopped (TPrimTy _) _ = refl
stopped (TLit _) _ = refl
stopped (TLet _ _ _) _ = refl
stopped (TAnn _ _) _ = refl

@0 expand : ReducesTo Γ u v → Depth Γ v i → Depth Γ u i
expand p (stop h) = leaf p (stopped _ h)
expand p (rise q a) = rise (transport (ReducesTo _ _) (ReducesTo-idem p q) p) a
expand p (join q a b) = join (transport (ReducesTo _ _) (ReducesTo-idem p q) p) a b

@0 downward : Γ ⊢ u +[ k ]≤ˡ v → Depth Γ v j → Σ[ i ∈ Index ] Depth Γ u i
downward LLRefl r = _ , r
downward LLZero _ = _ , leaf ReducesTo-refl-LZero refl
downward (LLSucL d) r = _ , rise ReducesTo-refl-LSuc (snd (downward d r))
downward (LLSucR d) r = downward d (fst (snd (unrise r)))
downward (LLSucBoth d) r = downward d (fst (snd (unrise r)))
downward (LLMaxL d e) r = _ , join ReducesTo-refl-LMax (snd (downward d r)) (snd (downward e r))
downward (LLMaxR1 d) r with split r
... | _ , _ , a , b , _ = downward d a
downward (LLMaxR2 d) r with split r
... | _ , _ , a , b , _ = downward d b
downward (LLRedL p d) r = _ , expand p (snd (downward d r))
downward (LLRedR p d) r = downward d (reduced r p)
downward (LLNeu n) r = _ , leaf (neutral-left n) (neutral-atom n)

open import Agda.Core.Metatheory.NumericLevels using (antisymmetric)

@0 preserve : Γ ⊢ u +[ Zero ]≤ˡ v → Γ ⊢ v +[ Zero ]≤ˡ u → Depth Γ v j → Depth Γ u j
preserve {Γ = Γ} {u = u} {j = j} d e r with downward d r
... | i , l = transport (Depth Γ u) (antisymmetric
  (transport (λ k → Fits k j) (offset-zero i) (sound d l r))
  (transport (λ k → Fits k i) (offset-zero j) (sound e r l))) l
