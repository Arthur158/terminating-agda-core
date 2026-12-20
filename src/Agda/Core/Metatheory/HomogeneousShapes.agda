{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.FiniteCases using (module Family; Member; here; there; present)
open import Agda.Core.Metatheory.CheckedReduction using (lookup-result)
import Agda.Core.Metatheory.FamilyShapes as Shapes

module Agda.Core.Metatheory.HomogeneousShapes
  {{@0 globals : Globals}} {{@0 sig : Signature}} (d : Globals.NameData globals) where

private
  open module @0 G = Globals globals
  module D = Shapes {{globals}} {{sig}}
  module F = Family d
  variable
    @0 α : Scope Name
    @0 β : RScope Name
    t : Term mempty
    n : Nat

-- Check every field in the actual constructor telescope. The family
-- recognizer counts all fields, including fields that are not recursive.
data Uniform : ∀ {@0 α β} → Telescope α β → Set where
  empty : Uniform {α = α} EmptyTel
  next : ∀ {@0 x} {q A} {tel : Telescope (α ▸ x) β} →
    D.tag A ≡ Just d → Uniform tel → Uniform (ExtendTel q x A tel)

@0 inspect : (tel : Telescope α β) → Maybe (Uniform tel)
inspect EmptyTel = Just empty
inspect (ExtendTel q x A tel) with lookup-result (D.tag A)
... | Nothing , _ = Nothing
... | Just e , eq with decNamesIn e d
...   | False ⟨ _ ⟩ = Nothing
...   | True ⟨ refl ⟩ = next eq <$> inspect tel

@0 Every : RScope (NameDataCon d) → Set
Every cs = ∀ c → Member c cs → Uniform (D.fields c)

opaque
  unfolding RScope
  @0 collect : ∀ cs → Maybe (Every cs)
  collect [] = Just (λ c ())
  collect (Erased c ∷ cs) = do
    h ← inspect (D.fields c)
    r ← collect cs
    Just (λ where .c here → h ; k (there i) → r k i)

@0 Closed : Set
Closed = ∀ (c : NameDataCon d) → Uniform (D.fields c)

@0 check : Maybe Closed
check = (λ p c → p c (present c)) <$> collect (AllNameCon d)

module Convert (@0 all-fields : Closed) where
  opaque
    unfolding RScope ScopeThings
    mutual
      @0 encode : F.Tree t n → D.Tree (Just d) t n
      encode (F.node {c} e ps) = D.node e (encode-fields (all-fields c) ps)

      @0 encode-fields : ∀ {tel : Telescope α β} {ts : TermS mempty β} →
        Uniform tel → F.Trees ts n → D.Trees tel ts n
      encode-fields empty F.nil = D.nil
      encode-fields (next eq h) (F.cons p ps) =
        D.cons (transport (λ a → D.Tree a _ _) (sym eq) (encode p)) (encode-fields h ps)

    mutual
      @0 decode : ∀ {a} → a ≡ Just d → D.Tree a t n → F.Tree t n
      decode refl (D.node {c = c} e ps) = F.node e (decode-fields (all-fields c) ps)

      @0 decode-fields : ∀ {tel : Telescope α β} {ts : TermS mempty β} →
        Uniform tel → D.Trees tel ts n → F.Trees ts n
      decode-fields empty D.nil = F.nil
      decode-fields (next eq h) (D.cons p ps) =
        F.cons (decode eq p) (decode-fields h ps)
