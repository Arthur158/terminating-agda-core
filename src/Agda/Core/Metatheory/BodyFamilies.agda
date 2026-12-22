{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion using (CTypeRefl)
import Agda.Core.Metatheory.IntrinsicApplication as A
import Agda.Core.Metatheory.DeclarationFamilies as D

module Agda.Core.Metatheory.BodyFamilies
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α

open D public using (size; support; Persistent; persistent; Evidence; evidence; Output)

-- Applications of a persistent function can themselves be substituted
-- once the open codomain is certified independently of its implementation.
@0 derive : Γ ⊢ u ∶ a → Maybe (Persistent Γ u a)
derive {Γ = Γ} {u = TApp f v} (TyApp {x = x} {c = c} {q = q} {b = b} d t) = do
  persistent m ← derive d
  persistent n ← derive t
  evidence h ← D.declared (Γ , x ∶ b) c
  Just (persistent (A.application {x = x} {Γ} {_} {q} {b} {f} {v} {c} m n h))
derive (TyConv t CTypeRefl) = derive t
derive d = D.structural d

-- A family for a nested result needs only the inner argument to be
-- stable under substitution. No substitution theorem for the entire
-- lambda or let term is required.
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
codomain {Γ = Γ} {a = a} _ = D.output Γ a
