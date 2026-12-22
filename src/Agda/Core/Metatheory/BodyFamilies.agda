{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion using (CTypeRefl)
import Agda.Core.Metatheory.IntrinsicApplication as A
import Agda.Core.Metatheory.IntrinsicLets as L
import Agda.Core.Metatheory.StructuralSubstitution as S

module Agda.Core.Metatheory.BodyFamilies
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

-- Count the visited rules to supply the depth index of Supports.
-- This bound is local to the derivation and independent of reduction.
@0 size : Γ ⊢ u ∶ a → Nat
size (TyAnn l w t) = suc (size l + size w + size t)
size (TyConv t CTypeRefl) = suc (size t)
size (TyType l) = suc (size l)
size (TyProp l) = suc (size l)
size (TySSet l) = suc (size l)
size (TyLSuc l) = suc (size l)
size (TyLMax l k) = suc (size l + size k)
size _ = 1

@0 support : (n : Nat) (d : Γ ⊢ u ∶ a) → Maybe (S.Supports n d)
support zero _ = Nothing
support (suc n) TyTVar = Just tt
support (suc n) (TyAnn l w t) = do
  i ← support n l
  j ← support n w
  k ← support n t
  Just (i , j , k)
support (suc n) (TyConv t CTypeRefl) = support n t
support (suc n) (TyType l) = support n l
support (suc n) (TyProp l) = support n l
support (suc n) (TySSet l) = support n l
support (suc n) TyInf = Just tt
support (suc n) TyPropInf = Just tt
support (suc n) TySSetInf = Just tt
support (suc n) TyLevel = Just tt
support (suc n) TyLZero = Just tt
support (suc n) (TyLSuc l) = support n l
support (suc n) (TyLMax l k) = do
  i ← support n l
  j ← support n k
  Just (i , j)
support (suc n) (TyPrimTy _) = Just tt
support (suc n) (TyLit _) = Just tt
support _ _ = Nothing

record Persistent (Γ : Context α) (u : Term α) (a : Type α) : Set where
  constructor persistent
  field
    @0 typing : L.Stable Γ u a

@0 derive : Γ ⊢ u ∶ a → Maybe (Persistent Γ u a)
derive d = do
  h ← support (size d) d
  Just (persistent (S.derive (size d) d h))

record Evidence (Γ : Context α) (a : Type α) : Set where
  constructor evidence
  field
    @0 family : A.Family Γ a

-- A family for a nested result needs only the inner argument to be
-- stable under substitution. No substitution theorem for the entire
-- lambda or let term is required.
@0 Output : Context α → Type α → Set
Output Γ (El _ (TPi _ x a b)) = Evidence (Γ , x ∶ a) b
Output _ _ = ⊥

@0 body : Γ ⊢ u ∶ a → Maybe (Evidence Γ a)
@0 codomain : Γ ⊢ u ∶ a → Maybe (Output Γ a)

body (TyAnn _ _ t) = body t
body (TyConv t CTypeRefl) = body t
body {Γ = Γ} {u = TLet x v _} (TyLet {a = a} {b = b} t d) = do
  persistent m ← derive t
  evidence h ← body d
  Just (evidence (A.let-family {x = x} {Γ} {b = a} {v} {c = b} m h))
body {Γ = Γ} {u = TApp _ v} (TyApp {x = x} {c = b} {b = a} f t) = do
  persistent m ← derive t
  evidence h ← codomain f
  Just (evidence (A.result-family {x = x} {Γ} {b = a} {v} {c = b} m h))
body {Γ = Γ} {u} {a} d = do
  persistent m ← derive d
  Just (evidence (A.from-body {Γ = Γ} {u} {a} m))

codomain (TyLam d) = body d
codomain (TyAnn _ _ d) = codomain d
codomain (TyConv d CTypeRefl) = codomain d
codomain _ = Nothing
