{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.SpineReplay using (Same; backward; beta; annotation; local-let; open-case)
open import Agda.Core.Reduce using (lookupBranch)
open import Agda.Core.Metatheory.ErasedCorrectness using (⊥-elim)
import Agda.Core.Metatheory.FiniteCases as FC
import Agda.Core.Metatheory.TypedSubstitution as TS
open import Agda.Core.Metatheory.AuditSupport using (fuel)
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (lookupSubst-cons-there-c)
open import Agda.Core.Metatheory.CoreMetatheory using (maxNat)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvCDataCon)
import Agda.Core.Metatheory.ConstructorRanks as H

module Agda.Core.Metatheory.FamilyShapes
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private open module @0 G = Globals globals
private variable
  @0 α γ : Scope Name
  @0 β : RScope Name
  @0 x : Name
  θ : Subst α mempty
  t u : Term mempty
  n : Nat
  a : Maybe NameData

-- Search depth limits recognition only. A successful result carries
-- the same weak head under every closing substitution.
@0 expose : (t : Term α) → Maybe (Σ[ w ∈ Term α ] TS.Uniform t w)
expose = TS.run (fuel 16)

@0 Head : Type α → NameData → Set
Head {α = α} A d = Σ[ ps ∈ TermS α (dataParScope d) ] Σ[ ix ∈ TermS α (dataIxScope d) ]
  TS.Uniform (unType A) (TData d ps ix)

@0 view : (A : Type α) → Maybe (Σ[ d ∈ NameData ] Head A d)
view (El _ t) with expose t
... | Just (TData d ps ix , p) = Just (d , ps , ix , p)
... | _ = Nothing

@0 tag : Type α → Maybe NameData
tag A = fst <$> view A

@0 tag-sound : ∀ {d} (A : Type α) → tag A ≡ Just d → Head A d
tag-sound A eq with view A | eq
... | Just (d , p) | refl = p
... | Nothing | ()

@0 domain : Type α → Index → Maybe NameData
domain (El _ t) i with expose t
... | Just (TPi _ _ A B , _) = select i A B
  where
    select : ∀ {@0 α x} → Index → Type α → Type (α ▸ x) → Maybe NameData
    select Zero A B = tag A
    select (Suc j) A B = domain B j
... | _ = Nothing

@0 slot : NameIn defScope → Index → Maybe NameData
slot f = domain (fst (sigDefs sig f))

@0 fields : ∀ {d} (c : NameDataCon d) → Telescope (mempty ◂▸ dataParScope d) (dataFieldScope c)
fields {d} c = conIndTel (sigCons sig d c)

mutual
  data Tree : Maybe NameData → Term mempty → Nat → Set where
    node : ∀ {d t} {c : NameDataCon d} {ts n} →
      EvalC t (TDataCon {d = d} c ts) → Trees (fields c) ts n → Tree (Just d) t n

  data Trees : ∀ {@0 γ β} → Telescope γ β → TermS mempty β → Nat → Set where
    nil : Trees {γ = γ} EmptyTel TSNil zero
    cons : ∀ {@0 γ β x} {q A} {tel : Telescope (γ ▸ x) β} {t m n} {ts : TermS mempty β} →
      Tree (tag A) t m → Trees tel ts n → Trees (ExtendTel q x A tel) (TSCons {x = x} t ts) (maxNat (suc m) n)

mutual
  @0 finite : Tree a t n → H.Finite t n
  finite (node e ts) = H.node e (forest ts)

  @0 forest : ∀ {tel : Telescope γ β} {ts : TermS mempty β} → Trees tel ts n → H.Forest ts n
  forest nil = H.nil
  forest (cons p ps) = H.cons (finite p) (forest ps)

@0 Value : Maybe NameData → Term mempty → Set
Value a t = Σ[ n ∈ Nat ] Tree a t n

@0 rewind : Same t u → Value a u → Value a t
rewind eq (n , node p ps) = n , node (backward eq p) ps

data Env : (@0 α : Scope Name) → Set where
  none : Env mempty
  add : Maybe NameData → Env α → Env (α ▸ x)

opaque
  unfolding ScopeThings RScope extScope
  @0 lookupTag : Env α → NameIn α → Maybe NameData
  lookupTag none (⟨ _ ⟩ (_ ⟨ () ⟩))
  lookupTag (add a _) (⟨ _ ⟩ (Zero ⟨ _ ⟩)) = a
  lookupTag (add _ rest) (⟨ y ⟩ (Suc k ⟨ IsSuc q ⟩)) = lookupTag rest (⟨ y ⟩ (k ⟨ q ⟩))

  @0 push : Env α → Telescope γ β → Env (α ◂▸ β)
  push δ EmptyTel = δ
  push δ (ExtendTel q x A tel) = push (add {x = x} (tag A) δ) tel

@0 Inputs : Env α → Subst α mempty → Set
Inputs δ θ = ∀ i → Value (lookupTag δ i) (substTerm θ (TVar i))

opaque
  unfolding ScopeThings RScope extScope lookupTag push
  @0 empty : Inputs none SNil
  empty (⟨ _ ⟩ (_ ⟨ () ⟩))

  @0 extend : ∀ {δ} → Inputs δ θ → Value a t → Inputs (add a δ) (θ ▹ x ↦ t)
  extend ρ p (⟨ _ ⟩ (Zero ⟨ IsZero refl ⟩)) = p
  extend {θ = θ} {t = t} {x = x} {δ = δ} ρ p (⟨ y ⟩ (Suc k ⟨ IsSuc q ⟩)) =
    transport (Value (lookupTag δ (⟨ y ⟩ (k ⟨ q ⟩))))
      (sym (lookupSubst-cons-there-c {y = x} θ t y (k ⟨ q ⟩))) (ρ (⟨ y ⟩ (k ⟨ q ⟩)))

  @0 enter : ∀ {δ} (tel : Telescope γ β) (ts : TermS mempty β) →
    Inputs δ θ → Trees tel ts n → Inputs (push δ tel) (extSubst θ ts)
  enter EmptyTel TSNil ρ nil = ρ
  enter {θ = θ} (ExtendTel q x A tel) (TSCons t ts) ρ (cons p ps) =
    enter {θ = θ ▹ x ↦ t} tel ts (extend {θ = θ} {x = x} ρ (_ , p)) ps

@0 Expr : Env α → Maybe NameData → Term α → Set
Expr δ a e = ∀ θ → Inputs δ θ → Value a (substTerm θ e)

@0 Fields : Env α → Telescope γ β → TermS α β → Set
Fields δ tel es = ∀ θ → Inputs δ θ → Σ[ n ∈ Nat ] Trees tel (substTermS θ es) n

@0 same : (a b : Maybe NameData) → Maybe (a ≡ b)
same (Just d) (Just h) with decNamesIn d h
... | True ⟨ refl ⟩ = Just refl
... | False ⟨ _ ⟩ = Nothing
same _ _ = Nothing

@0 expect : ∀ {δ : Env α} {e} (a : Maybe NameData) →
  (Σ[ b ∈ Maybe NameData ] Expr δ b e) → Maybe (Expr δ a e)
expect a (b , p) with same b a
... | Just refl = Just p
... | Nothing = Nothing

-- Each arm must have the motive's head family after introducing the
-- actual constructor fields. Lookup and evaluation use the same body.
@0 Arms : ∀ {d} {cs : RScope (NameDataCon d)} → Env α → Maybe NameData → Branches α d cs → Set
Arms {d = d} {cs} δ a bs = ∀ (c : NameDataCon d) → FC.Member c cs →
  Σ[ rf ∈ Singleton (dataFieldScope c) ] Σ[ b ∈ Term (_ ◂▸ dataFieldScope c) ]
    (lookupBranch bs c ≡ Just (rf , b)) × Expr (push δ (fields c)) a b

@0 prepend-arm : ∀ {d} {cs : RScope (NameDataCon d)} {δ : Env α} {a}
  (h : NameDataCon d) (r : Singleton (dataFieldScope h)) (b : Term (α ◂▸ dataFieldScope h))
  (bs : Branches α d cs) → Expr (push δ (fields h)) a b → Arms δ a bs →
  Arms δ a (BsCons (BBranch (sing h) r b) bs)
prepend-arm h r b bs p rest c member with decNamesInR h c
... | True ⟨ refl ⟩ = r , b , refl , p
... | False ⟨ neq ⟩ = rest c (FC.Family.skip _ neq member)

@0 match : ∀ {d x r} {δ : Env α} (e : Term α) (bs : Branches α d (AllNameCon d))
  (m : Type (α ◂▸ dataIxScope d ▸ x)) → Expr δ (Just d) e → Arms δ (tag m) bs →
  Expr δ (tag m) (TCase {x = x} d r e bs m)
match {x = x} {r} e bs m p arms θ ρ with p θ ρ
... | n , node {c = c} {ts} ev kids with arms c (FC.present c)
... | rf , b , hit , q = rewind (open-case {x = x} {r = r} {m = m} {bs = bs} θ e c ev hit)
  (q (extSubst θ ts) (enter {θ = θ} (fields c) ts ρ kids))

opaque
  unfolding RScope
  mutual
    @0 infer : (δ : Env α) (e : Term α) → Maybe (Σ[ b ∈ Maybe NameData ] Expr δ b e)
    infer δ (TVar i) = Just (lookupTag δ i , λ θ ρ → ρ i)
    infer δ (TDataCon {d = d} c es) = do
      p ← check-fields δ (fields c) es
      Just (Just d , λ θ ρ → fst (p θ ρ) , node EvCDataCon (snd (p θ ρ)))
    infer δ (TAnn e A) = do
      a , p ← infer δ e
      Just (a , λ θ ρ → rewind annotation (p θ ρ))
    infer δ (TLet x e b) = do
      a , p ← infer δ e
      h , q ← infer (add {x = x} a δ) b
      Just (h , λ θ ρ → rewind (local-let θ e b)
        (q (θ ▹ x ↦ substTerm θ e) (extend {θ = θ} {x = x} ρ (p θ ρ))))
    infer δ (TApp (TLam x b) e) = do
      a , p ← infer δ e
      h , q ← infer (add {x = x} a δ) b
      Just (h , λ θ ρ → rewind (beta θ b (substTerm θ e))
        (q (θ ▹ x ↦ substTerm θ e) (extend {θ = θ} {x = x} ρ (p θ ρ))))
    infer δ (TCase {x = x} d r e bs m) = do
      p ← infer δ e >>= expect {δ = δ} {e = e} (Just d)
      arms ← check-arms δ (tag m) bs
      Just (tag m , match {x = x} {r = r} {δ = δ} e bs m p arms)
    infer _ _ = Nothing

    @0 check-arms : ∀ {d} {cs : RScope (NameDataCon d)} (δ : Env α) (a : Maybe NameData)
      (bs : Branches α d cs) → Maybe (Arms δ a bs)
    check-arms δ a BsNil = Just (λ c i → ⊥-elim (FC.Family.absent _ i))
    check-arms δ a (BsCons (BAbsurd _ _) _) = Nothing
    check-arms δ a (BsCons (BBranch (sing h) r b) bs) = do
      let δ′ = push δ (fields h)
      p ← infer δ′ b >>= expect {δ = δ′} {e = b} a
      prepend-arm {δ = δ} {a = a} h r b bs p <$> check-arms δ a bs

    @0 check-fields : (δ : Env α) (tel : Telescope γ β) (es : TermS α β) → Maybe (Fields δ tel es)
    check-fields δ EmptyTel TSNil = Just (λ θ ρ → zero , nil)
    check-fields δ (ExtendTel q x A tel) (TSCons e es) = do
      p ← infer δ e >>= expect {δ = δ} {e = e} (tag A)
      ps ← check-fields δ tel es
      Just (λ θ ρ → maxNat (suc (fst (p θ ρ))) (fst (ps θ ρ)) , cons (snd (p θ ρ)) (snd (ps θ ρ)))

  @0 inspect : (δ : Env α) (a : Maybe NameData) (e : Term α) → Maybe (Expr δ a e)
  inspect δ a e = infer δ e >>= expect {δ = δ} {e = e} a
