{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion using (CTypeRefl)
import Agda.Core.Metatheory.IntrinsicApplication as A
import Agda.Core.Metatheory.IntrinsicLets as L
import Agda.Core.Metatheory.StructuralSubstitution as S

open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.CoreSyntaxAlgebra using (substType-id)
open import Agda.Core.Metatheory.CoreSubjectReduction using (subst-sortType)
open import Agda.Core.Metatheory.RecursiveValidity using (ValidType)
open import Agda.Core.Metatheory.IntrinsicUniverses using (level-type)
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed; ContextOK)
open import Agda.Core.Metatheory.CheckerCoverage using (join; attach)
open import Agda.Core.Metatheory.ComputedSyntax using (same-sort)
import Agda.Core.Metatheory.TypeReadback as T
import Agda.Core.Metatheory.BinderValidity as V
import Agda.Core.Metatheory.LevelSpines as LS
import Agda.Core.Metatheory.PolyRecognition as P
open import Agda.Core.Metatheory.IntrinsicConstructors using (StableKind)

module Agda.Core.Metatheory.DeclarationFamilies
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

@0 structural : Γ ⊢ u ∶ a → Maybe (Persistent Γ u a)
structural d = do
  h ← support (size d) d
  Just (persistent (S.derive (size d) d h))

record Evidence (Γ : Context α) (a : Type α) : Set where
  constructor evidence
  field
    @0 family : A.Family Γ a

@0 Output : Context α → Type α → Set
Output Γ (El _ (TPi _ x a b)) = Evidence (Γ , x ∶ a) b
Output _ _ = ⊥

-- Read a type code back as a family only when its boundary survives
-- every admissible substitution. A variable can acquire a sort head.
private
  @0 ordinary : (u : Term α) → Maybe (A.Ordinary u)
  ordinary (TVar _) = Nothing
  ordinary (TSort _) = Nothing
  ordinary TLevel = Nothing
  ordinary (TDef _) = Just tt
  ordinary (TData _ _ _) = Just tt
  ordinary (TRec _ _) = Just tt
  ordinary (TDataCon _ _) = Just tt
  ordinary (TRecCon _ _) = Just tt
  ordinary (TLam _ _) = Just tt
  ordinary (TApp _ _) = Just tt
  ordinary (TProj _ _) = Just tt
  ordinary (TCase _ _ _ _ _) = Just tt
  ordinary (TPi _ _ _ _) = Just tt
  ordinary TLZero = Just tt
  ordinary (TLSuc _) = Just tt
  ordinary (TLMax _ _) = Just tt
  ordinary (TPrimTy _) = Just tt
  ordinary (TLit _) = Just tt
  ordinary (TLet _ _ _) = Just tt
  ordinary (TAnn _ _) = Just tt

@0 read : ValidType Γ a → Maybe (Evidence Γ a)
read {a = El s TLevel} _ = do
  Erased refl ← same-sort s levelSort
  Just (evidence (λ _ → level-type))
read {Γ = Γ} {a = El s (TSort k)} (d , _) = do
  Erased refl ← same-sort s (sucSort k)
  persistent m ← structural d
  Just (evidence (T.written-family {Γ = Γ} {k} {sortType (sucSort k)} m))
read {Γ = Γ} {a = El s t} (d , _) = do
  ok ← ordinary t
  persistent m ← structural d
  Just (evidence (A.ordinary-family {Γ = Γ} {s} {t} ok m))

-- Inversion looks through conversions in the product formation proof.
@0 certified : ∀ {Γ : Context α} {x q s a u} {b : Type (α ▸ x)} →
  Γ ⊢ⁱ u ∶ El s (TPi q x a b) → Maybe (Evidence (Γ , x ∶ a) b)
certified {Γ = Γ} {x} {a = a} {b = b} f =
  read {Γ = Γ , x ∶ a} {a = b} (snd (V.function f))

-- Recover sort evidence directly from the declaration. This avoids
-- inspecting a typing tree transported through identity weakening.
private
  record KindProof (Γ : Context α) (s : Sort α) : Set where
    constructor kind
    field
      @0 holds : StableKind Γ s

  @0 kinds : (Γ : Context α) (s : Sort α) → Maybe (KindProof Γ s)
  kinds Γ (STyp l) = do
    p ← P.expression Γ l
    Just (kind λ e → let d , n , h = LS.stable {Γ = Γ} p (fst e) in n , d , h)
  kinds Γ (SProp l) = do
    p ← P.expression Γ l
    Just (kind λ e → let d , n , h = LS.stable {Γ = Γ} p (fst e) in n , d , h)
  kinds Γ (SSSet l) = do
    p ← P.expression Γ l
    Just (kind λ e → let d , n , h = LS.stable {Γ = Γ} p (fst e) in n , d , h)
  kinds Γ (SInf _) = Just (kind (λ _ → 0 , tt))
  kinds Γ (SPropInf _) = Just (kind (λ _ → 0 , tt))
  kinds Γ (SSSetInf _) = Just (kind (λ _ → 0 , tt))

-- This checks only the result family. The function is checked separately.
@0 declared : (Γ : Context α) (a : Type α) → Maybe (Evidence Γ a)
declared Γ (El s (TSort k)) = do
  Erased refl ← same-sort s (sucSort k)
  kind h ← kinds Γ k
  Just (evidence (S.by-head {Γ = Γ} 0 (sort-head (sucSort k) k) (refl , h)))
declared Γ (El s TLevel) = do
  Erased refl ← same-sort s levelSort
  Just (evidence (λ _ → level-type))
declared Γ (El s (TPrimTy pt)) = do
  Erased refl ← same-sort s levelSort
  Just (evidence (A.ordinary-family {Γ = Γ} {levelSort} {TPrimTy pt} tt
    (S.derive {Γ = Γ} 1 (TyPrimTy pt) tt)))
declared _ _ = Nothing

@0 output : (Γ : Context α) (a : Type α) → Maybe (Output Γ a)
output Γ (El _ (TPi _ x a b)) = declared (Γ , x ∶ a) b
output _ _ = Nothing

-- A type variable can be instantiated by a sort. If the uniform
-- family search misses, check the boundary at the actual argument.
@0 specialize : ∀ {Γ : Context α} {x a v} {b : Type (α ▸ x)} →
  ContextOK Γ → ValidType (Γ , x ∶ a) b → Γ ⊢ⁱ v ∶ a →
  Maybe (Formed Γ (substTop {t = Type} {x = x} (singScope Γ) v b))
specialize {Γ = Γ} {x} {a} {v} {El s u} ok (d , _) arg = do
  let r = singScope Γ
      σ = idSubst r ▹ x ↦ v
  aligned ← T.align (boundary (substType σ (El s u)))
  persistent m ← structural d
  let env = L.extend {x = x} {σ = idSubst r} {Γ} {Γ} {a} {v} (L.identity Γ ok)
        (transport (λ b → Γ ⊢ⁱ v ∶ b) (sym (substType-id r a)) arg)
  Just (T.readback {s = substSort σ s} {u = substTerm σ u} aligned
    (transport (λ b → Γ ⊢ⁱ substTerm σ u ∶ b) (subst-sortType σ s) (m env)))

@0 result : ∀ {Γ : Context α} {x q s a u v} {b : Type (α ▸ x)} →
  ContextOK Γ → Γ ⊢ⁱ u ∶ El s (TPi q x a b) → Γ ⊢ⁱ v ∶ a →
  Maybe (Formed Γ (substTop {t = Type} {x = x} (singScope Γ) v b))
result {x = x} {b = b} ok f t with certified f
... | Just (evidence h) = Just (A.at-identity {x = x} {c = b} A.argument ok h t)
... | Nothing = specialize {x = x} {b = b} ok (snd (V.function f)) t

-- Preserve the exact application tree. Only the argument's current
-- certification is required for this use of the recovered family.
@0 certify : ∀ {Γ : Context α} {x q s a u v} {b : Type (α ▸ x)} →
  ContextOK Γ → (f : Γ ⊢ u ∶ El s (TPi q x a b)) → (t : Γ ⊢ v ∶ a) →
  Certified f → Certified t → Maybe (Certified (TyApp f t))
certify {x = x} {b = b} ok f t hf ht = do
  w ← result ok (f , hf) (t , ht)
  let n , kids = join f t hf ht
  Just (attach (TyApp f t) w n kids)
