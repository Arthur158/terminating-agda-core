{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Checkers.TypeCheck

open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicUniverses
open import Agda.Core.Metatheory.IntrinsicFormation using (formation)
open import Agda.Core.Metatheory.IntroductionCoverage using (Checkable)
open import Agda.Core.Metatheory.CheckerCoverage using (TypeCovered; Checks)
open import Agda.Core.Metatheory.CheckerTransfer using (map-ok; check-worker)
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.WorkerFormation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u : Term α
  @0 a : Type α
  @0 s k : Sort α

-- Keep the very same formation derivation. In particular a certificate
-- for a different typing of the same term would not suffice here.
@0 Exact : (a : Type α) → WfType Γ a → Set
Exact {Γ = Γ} a w = Σ[ n ∈ Nat ] Extra (boundary a) n Γ a w

@0 expand : (a : Type α) (w : WfType Γ a) → Exact a w → Certified w
expand a w (n , p) = formation {a = a} (n , w , p)

private
  @0 LeafEvidence : ∀ {Γ : Context α} {s k} → Γ ⊢ TSort k ∶ sortType s → Set
  LeafEvidence {Γ = Γ} {k = k} w = Certified w → Σ[ n ∈ Nat ] (Base n w × Levels n Γ k)

  @0 sort-leaf : (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (s k : Sort α)
    {w : Γ ⊢ TSort k ∶ sortType s} →
    runTCM (checkTypeF {{fl = fl}} Γ (TSort k) (sortType s)) ρ ≡ Right w →
    LeafEvidence w
  sort-leaf None ρ Γ s k ()
  sort-leaf (More {{fl}}) ρ Γ s (STyp l) eq
    with runTCM (checkTypeF {{fl = fl}} Γ l levelType) ρ
  ... | Left _ = case eq of λ ()
  ... | Right d =
    map-ok (runTCM (convertType Γ (sortType (sucSort (STyp l))) (sortType s)) ρ)
      (TyConv (TyType d)) eq λ cv _ e → transport LeafEvidence e λ where
      (suc (suc n) , _ , _ , h) → n , h , d , h
  sort-leaf (More {{fl}}) ρ Γ s (SProp l) eq
    with runTCM (checkTypeF {{fl = fl}} Γ l levelType) ρ
  ... | Left _ = case eq of λ ()
  ... | Right d =
    map-ok (runTCM (convertType Γ (sortType (sucSort (SProp l))) (sortType s)) ρ)
      (TyConv (TyProp d)) eq λ cv _ e → transport LeafEvidence e λ where
      (suc (suc n) , _ , _ , h) → n , h , d , h
  sort-leaf (More {{fl}}) ρ Γ s (SSSet l) eq
    with runTCM (checkTypeF {{fl = fl}} Γ l levelType) ρ
  ... | Left _ = case eq of λ ()
  ... | Right d =
    map-ok (runTCM (convertType Γ (sortType (sucSort (SSSet l))) (sortType s)) ρ)
      (TyConv (TySSet d)) eq λ cv _ e → transport LeafEvidence e λ where
      (suc (suc n) , _ , _ , h) → n , h , d , h
  sort-leaf (More {{fl}}) ρ Γ s (SInf l) eq =
    map-ok (runTCM (convertType Γ (sortType (sucSort (SInf l))) (sortType s)) ρ)
      (TyConv TyInf) eq λ cv _ e → transport LeafEvidence e λ where
      _ → 0 , tt , tt
  sort-leaf (More {{fl}}) ρ Γ s (SPropInf l) eq =
    map-ok (runTCM (convertType Γ (sortType (sucSort (SPropInf l))) (sortType s)) ρ)
      (TyConv TyPropInf) eq λ cv _ e → transport LeafEvidence e λ where
      _ → 0 , tt , tt
  sort-leaf (More {{fl}}) ρ Γ s (SSSetInf l) eq =
    map-ok (runTCM (convertType Γ (sortType (sucSort (SSSetInf l))) (sortType s)) ρ)
      (TyConv TySSetInf) eq λ cv _ e → transport LeafEvidence e λ where
      _ → 0 , tt , tt

  @0 compress : (fl : Fuel) (ρ : TCEnv) (Γ : Context α) {a : Type α} (c : Head a)
    (w : WfType Γ a) →
    runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ ≡ Right w →
    Certified w → Σ[ n ∈ Nat ] Extra (tag c) n Γ a w
  compress fl ρ Γ other-head w eq h = h
  compress None ρ Γ level-head w () h
  compress (More {{fl}}) ρ Γ level-head w eq h =
    map-ok (runTCM (convertType Γ (sortType levelSort) (sortType levelSort)) ρ)
      (TyConv TyLevel) eq λ cv _ e → transport (λ d → Σ[ n ∈ Nat ] Base n d) e (0 , tt)
  compress fl ρ Γ (sort-head s k) w eq h@(suc m , f , _) =
    let n , b , l = sort-leaf fl ρ Γ s k eq h
        r , z = kind-of {s = s} (m , f)
        j , p , q = H.merge n r
    in j , H.base p w b , H.levels q Γ s z , H.levels p Γ k l

@0 exact : (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (a : Type α) {w : WfType Γ a} →
  runTCM (checkTypeF {{fl = fl}} Γ (unType a) (sortType (typeSort a))) ρ ≡ Right w →
  Certified w → Exact a w
exact fl ρ Γ a {w} = compress fl ρ Γ (classify a) w

@0 covered : (a : Type α) → Checks Γ (unType a) (sortType (typeSort a)) → TypeCovered Γ a
covered {Γ = Γ} a h fl ρ {w} eq =
  let c = h fl ρ eq
      n , p = exact fl ρ Γ a eq c
  in (n , w , p) , c

-- The two recursive obligations are smaller syntax judgments. Neither
-- one assumes that the requested type is already intrinsically formed.
@0 Supports : (Γ : Context α) → Type α → Set
Supports Γ a =
  Checks Γ (annotationLevel (typeSort a)) levelType ×
  Checkable Γ (unType a) (sortType (typeSort a))

@0 to-kind : (s : Sort α) → Γ ⊢ⁱ annotationLevel s ∶ levelType → Kind Γ s
to-kind (STyp _) (l , n , p) = n , l , p
to-kind (SProp _) (l , n , p) = n , l , p
to-kind (SSSet _) (l , n , p) = n , l , p
to-kind (SInf _) _ = 0 , tt
to-kind (SPropInf _) _ = 0 , tt
to-kind (SSSetInf _) _ = 0 , tt

@0 validate : (fl : Fuel) (ρ : TCEnv) (Γ : Context α) (a : Type α) {w : WfType Γ a} →
  Supports Γ a → runTCM (checkFormationF {{fl = fl}} Γ a) ρ ≡ Right w →
  Kind Γ (typeSort a) × Exact a w
validate fl ρ Γ a (lo , ty) eq
  with runTCM (checkTypeF {{fl = fl}} Γ (annotationLevel (typeSort a)) levelType) ρ in el
... | Left _ = case eq of λ ()
... | Right l =
  let k = to-kind (typeSort a) (l , lo fl ρ el)
      h = ty (sort-formed {s = typeSort a} k) fl ρ eq
  in k , exact fl ρ Γ a eq h

@0 target : (ρ : TCEnv) {d : Γ ⊢ u ∶ a} → Supports Γ a →
  runTCM (checkType Γ u a) ρ ≡ Right d → Formed Γ a
target {Γ = Γ} {a = a} ρ h e with runTCM (checkFormationF {{fl = tcFuel ρ}} Γ a) ρ in ew
... | Left _ = case e of λ ()
... | Right w =
  let _ , n , p = validate (tcFuel ρ) ρ Γ a h ew
  in n , w , p

@0 checked : (ρ : TCEnv) {d : Γ ⊢ u ∶ a} →
  Supports Γ a → Checkable Γ u a → runTCM (checkType Γ u a) ρ ≡ Right d →
  Certified d
checked ρ h c eq = c (target ρ h eq) (tcFuel ρ) ρ (check-worker ρ eq)

@0 inferred : (ρ : TCEnv) {d : Γ ⊢ u ∶ a} →
  Supports Γ a → runTCM (inferType Γ u) ρ ≡ Right (a , d) →
  Kind Γ (typeSort a) × Formed Γ a
inferred {Γ = Γ} {u} ρ h eq with runTCM (inferTypeF {{fl = tcFuel ρ}} Γ u) ρ
... | Left _ = case eq of λ ()
... | Right (b , t) with runTCM (checkFormationF {{fl = tcFuel ρ}} Γ b) ρ in ew
...   | Left _ = case eq of λ ()
...   | Right w with eq
...     | refl =
  let k , n , p = validate (tcFuel ρ) ρ Γ b h ew
  in k , n , w , p
