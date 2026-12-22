{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.ConversionReduction using (more-state)
import Agda.Core.Metatheory.ComputedLevelType as C
import Agda.Core.Metatheory.LevelTree as T

module Agda.Core.Metatheory.LevelTreeSearch
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v m n : Term α

@0 Answer : Context α → Term α → Set
Answer Γ u = Σ[ n ∈ Term _ ] T.Tree Γ u n

private
  @0 pack : (Γ : Context α) (u : Term α) (i : Fuel) (m : Maybe (Term α)) →
    reduce Γ (sing sig) u {{i}} ≡ m → Maybe (Σ[ v ∈ Term α ] ReducesTo Γ u v)
  pack Γ u i Nothing e = Nothing
  pack Γ u i (Just v) e = Just (v , (⟨ sing sig ⟩ (i ⟨ e ⟩)))

@0 expose : (Γ : Context α) (u : Term α) → Fuel →
  Maybe (Σ[ v ∈ Term α ] ReducesTo Γ u v)
expose Γ u i = pack Γ u i _ refl

private
  @0 free : (Γ : Context α) (x : NameIn α) → Maybe (lookupLet Γ (proj₂ x) ≡ Nothing)
  free Γ x with lookupLet Γ (proj₂ x)
  ... | Just _ = Nothing
  ... | Nothing = Just refl

  @0 read : (Γ : Context α) (i : Fuel) → (∀ t → Maybe (Answer Γ t)) →
    ∀ {u} → (Σ[ v ∈ Term α ] ReducesTo Γ u v) → Maybe (Answer Γ u)
  read Γ i rec (TLZero , p) = Just (_ , T.base p)
  read Γ i rec (TLSuc v , p) = do
    _ , a ← rec v
    Just (_ , T.rise p a)
  read Γ i rec (TLMax v w , p) = do
    _ , a ← rec v
    _ , b ← rec w
    Just (_ , T.join p a b)
  read Γ i rec (TVar x , p) = do
    no ← free Γ x
    _ ← C.inspect (sing sig) i Γ (lookupVar Γ x)
    Just (_ , T.atom p no)
  read Γ i rec _ = Nothing

-- The machine budget and the depth of the symbolic tree can grow
-- independently. Each recursive descent consumes one depth unit.
@0 search : (Γ : Context α) → Fuel → Fuel → (u : Term α) → Maybe (Answer Γ u)
search Γ i None u = Nothing
search Γ i (More {{j}}) u = expose Γ u i >>= read Γ i (search Γ i j)

-- The symbolic index records exactly which free leaves need a check.
@0 Declared : Context α → Term α → Set
Declared Γ (TVar x) = C.LevelAt Γ (lookupVar Γ x)
Declared Γ TLZero = ⊤
Declared Γ (TLSuc n) = Declared Γ n
Declared Γ (TLMax m n) = Declared Γ m × Declared Γ n
Declared Γ _ = ⊥

@0 Above : (Fuel → Set) → Set
Above P = Σ[ k ∈ Fuel ] (∀ i → k ≤F i → P i)

@0 both : ∀ {P Q} → Above P → Above Q → Above (λ i → P i × Q i)
both (k , p) (l , q) = maxFuel k l , λ i e →
  p i (fLe-trans (fLe-maxL k l) e) , q i (fLe-trans (fLe-maxR k l) e)

-- Only inspect the variables left in the symbolic result. The budget
-- does not constrain the depth of a tree obtained by interpretation.
@0 leaves : Fuel → T.Tree Γ u n → Maybe (Declared Γ n)
leaves {Γ = Γ} i (T.atom {x = x} _ _) = C.inspect (sing sig) i Γ (lookupVar Γ x)
leaves i (T.base _) = Just tt
leaves i (T.rise _ p) = leaves i p
leaves i (T.join _ p q) = _,_ <$> leaves i p <*> leaves i q

@0 leaves-ok : (t : T.Tree Γ u n) → Declared Γ n →
  Above (λ i → Σ[ d ∈ Declared Γ n ] leaves i t ≡ Just d)
leaves-ok {Γ = Γ} (T.atom {x = x} _ _) d =
  C.inspect-ok {Γ = Γ} {a = lookupVar Γ x} (sing sig) d
leaves-ok (T.base _) _ = None , λ _ _ → tt , refl
leaves-ok (T.rise _ t) d = leaves-ok t d
leaves-ok {Γ = Γ} (T.join {m = m} {n} p a b) (d , e)
  with both (leaves-ok a d) (leaves-ok b e)
... | k , run = k , done
  where
  @0 done : ∀ i → k ≤F i → Σ[ h ∈ Declared Γ (TLMax m n) ] leaves i (T.join p a b) ≡ Just h
  done i le with run i le
  ... | (_ , l) , (_ , r) rewrite l | r = _ , refl

@0 exposes : Singleton sig → ReducesTo Γ u v → Above (λ i → Σ[ p ∈ ReducesTo Γ u v ] expose Γ u i ≡ Just (v , p))
exposes {Γ = Γ} {u} {v} (sing sig) (⟨ sing .sig ⟩ (k ⟨ h ⟩)) =
  k , λ i e → ok i (more-state Γ (sing sig) (makeState u) e h)
  where
  @0 ok : ∀ i → reduce Γ (sing sig) u {{i}} ≡ Just v →
    Σ[ p ∈ ReducesTo Γ u v ] expose Γ u i ≡ Just (v , p)
  ok i q = go _ refl q
    where
    @0 go : ∀ m (e : reduce Γ (sing sig) u {{i}} ≡ m) → m ≡ Just v →
      Σ[ p ∈ ReducesTo Γ u v ] pack Γ u i m e ≡ Just (v , p)
    go .(Just v) e refl = _ , refl

private
  @0 free-ok : ∀ {x} → lookupLet Γ (proj₂ x) ≡ Nothing →
    Σ[ h ∈ (lookupLet Γ (proj₂ x) ≡ Nothing) ] free Γ x ≡ Just h
  free-ok {Γ = Γ} {x} no with lookupLet Γ (proj₂ x) | no
  ... | Nothing | refl = _ , refl

@0 Hit : Context α → Term α → Term α → Fuel → Fuel → Set
Hit Γ u n i j = Σ[ t ∈ T.Tree Γ u n ] search Γ i j u ≡ Just (n , t)

@0 Finds : Context α → Term α → Term α → Set
Finds Γ u n = Σ[ depth ∈ Fuel ] Above (λ i → ∀ j → depth ≤F j → Hit Γ u n i j)

@0 complete : T.Tree Γ u n → Declared Γ n → Finds Γ u n
complete {Γ = Γ} {u} (T.base p) _ with exposes (sing sig) p
... | k , run = More {{None}} , k , done
  where
  @0 done : ∀ i → k ≤F i → ∀ j → More {{None}} ≤F j → Hit Γ u TLZero i j
  done i le (More {{j}}) (FLeMore _) with run i le
  ... | r , e rewrite e = _ , refl
complete {Γ = Γ} {u} (T.atom {x = x} p no) h with both (exposes (sing sig) p) (C.inspect-ok {Γ = Γ} {a = lookupVar Γ x} (sing sig) h)
... | k , run = More {{None}} , k , done
  where
  @0 done : ∀ i → k ≤F i → ∀ j → More {{None}} ≤F j → Hit Γ u (TVar x) i j
  done i le (More {{j}}) (FLeMore _) with run i le | free-ok {Γ = Γ} {x} no
  ... | (r , e) , (s , f) | z , g rewrite e | g | f = _ , refl
complete {Γ = Γ} {u} (T.rise {n = n} p a) h with complete a h
... | d , sub with both (exposes (sing sig) p) sub
...   | k , run = More {{d}} , k , done
  where
  @0 done : ∀ i → k ≤F i → ∀ j → More {{d}} ≤F j → Hit Γ u (TLSuc n) i j
  done i le (More {{j}}) (FLeMore lr) with run i le
  ... | (r , e) , child with child j lr
  ...   | t , f rewrite e | f = _ , refl
complete {Γ = Γ} {u} (T.join {m = m} {n} p a b) (h , l) with complete a h | complete b l
... | d , left | c , right with both (exposes (sing sig) p) (both left right)
...   | k , run = More {{maxFuel d c}} , k , done
  where
  @0 done : ∀ i → k ≤F i → ∀ j → More {{maxFuel d c}} ≤F j → Hit Γ u (TLMax m n) i j
  done i le (More {{j}}) (FLeMore lr) with run i le
  ... | (r , e) , child , other with child j (fLe-trans (fLe-maxL d c) lr) | other j (fLe-trans (fLe-maxR d c) lr)
  ...   | t , f | v , g rewrite e | f | g = _ , refl
