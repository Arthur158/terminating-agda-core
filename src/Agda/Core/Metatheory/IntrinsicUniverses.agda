{-# OPTIONS --erasure #-}

-- Universe formation uses exact certified level derivations. In
-- particular the same evidence can be used under a checker-generated
-- coercion, independently of any raw conversion regularity claim.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
import Agda.Core.Metatheory.IntrinsicDepth as H

module Agda.Core.Metatheory.IntrinsicUniverses
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 u v : Term α
  @0 s k : Sort α

@0 Kind : (Γ : Context α) → Sort α → Set
Kind Γ s = Σ[ n ∈ Nat ] Levels n Γ s

@0 level-type : Formed Γ levelType
level-type = 0 , TyLevel , tt

@0 level-kind : Kind Γ levelSort
level-kind = 1 , TyLZero , (TyLevel , tt) , tt

@0 raise : ∀ n → H.Fits n (suc n)
raise zero = H.start
raise (suc n) = H.next (raise n)

@0 next-kind : Kind Γ s → Kind Γ (sucSort s)
next-kind {s = STyp l} (n , t , h) = suc n , TyLSuc t , (TyLevel , tt) , h
next-kind {s = SProp l} (n , t , h) = suc n , TyLSuc t , (TyLevel , tt) , h
next-kind {s = SSSet l} (n , t , h) = suc n , TyLSuc t , (TyLevel , tt) , h
next-kind {s = SInf _} _ = 0 , tt
next-kind {s = SPropInf _} _ = 0 , tt
next-kind {s = SSSetInf _} _ = 0 , tt

@0 sort-formed : Kind Γ s → Formed Γ (sortType s)
sort-formed {s = STyp l} (n , t , h) =
  let p = H.inspect (raise n) t h
  in suc n , TyType t , p , (TyLSuc t , (TyLevel , tt) , h) , (t , p)
sort-formed {s = SProp l} (n , t , h) =
  let p = H.inspect (raise n) t h
  in suc n , TyProp t , p , (TyLSuc t , (TyLevel , tt) , h) , (t , p)
sort-formed {s = SSSet l} (n , t , h) =
  let p = H.inspect (raise n) t h
  in suc n , TySSet t , p , (TyLSuc t , (TyLevel , tt) , h) , (t , p)
sort-formed {s = SInf _} _ = 0 , TyInf , tt , tt , tt
sort-formed {s = SPropInf _} _ = 0 , TyPropInf , tt , tt , tt
sort-formed {s = SSSetInf _} _ = 0 , TySSetInf , tt , tt , tt

@0 kind-of : Formed Γ (sortType s) → Kind Γ s
kind-of {s = STyp _} (n , _ , _ , _ , h) = n , h
kind-of {s = SProp _} (n , _ , _ , _ , h) = n , h
kind-of {s = SSSet _} (n , _ , _ , _ , h) = n , h
kind-of {s = SInf _} (n , _ , _ , _ , h) = n , h
kind-of {s = SPropInf _} (n , _ , _ , _ , h) = n , h
kind-of {s = SSSetInf _} (n , _ , _ , _ , h) = n , h

@0 level-max : ∀ {n} → LevelTerm n Γ u → LevelTerm n Γ v → LevelTerm (suc n) Γ (TLMax u v)
level-max (t , h) (d , p) = TyLMax t d , (TyLevel , tt) , h , p

@0 fun-kind : Kind Γ s → Kind Γ k → Kind Γ (funSort s k)
fun-kind {s = STyp u} {k = STyp v} (n , t , h) (m , d , p) with H.merge n m
... | l , f , g = suc l , level-max {u = u} {v} (t , H.inspect f t h) (d , H.inspect g d p)
fun-kind {s = STyp u} {k = SProp v} (n , t , h) (m , d , p) with H.merge n m
... | l , f , g = suc l , level-max {u = u} {v} (t , H.inspect f t h) (d , H.inspect g d p)
fun-kind {s = STyp u} {k = SSSet v} (n , t , h) (m , d , p) with H.merge n m
... | l , f , g = suc l , level-max {u = u} {v} (t , H.inspect f t h) (d , H.inspect g d p)
fun-kind {s = STyp u} {k = SInf v} _ _ = 0 , tt
fun-kind {s = STyp u} {k = SPropInf v} _ _ = 0 , tt
fun-kind {s = STyp u} {k = SSSetInf v} _ _ = 0 , tt
fun-kind {s = SProp u} {k = STyp v} (n , t , h) (m , d , p) with H.merge n m
... | l , f , g = suc l , level-max {u = u} {v} (t , H.inspect f t h) (d , H.inspect g d p)
fun-kind {s = SProp u} {k = SProp v} (n , t , h) (m , d , p) with H.merge n m
... | l , f , g = suc l , level-max {u = u} {v} (t , H.inspect f t h) (d , H.inspect g d p)
fun-kind {s = SProp u} {k = SSSet v} (n , t , h) (m , d , p) with H.merge n m
... | l , f , g = suc l , level-max {u = u} {v} (t , H.inspect f t h) (d , H.inspect g d p)
fun-kind {s = SProp u} {k = SInf v} _ _ = 0 , tt
fun-kind {s = SProp u} {k = SPropInf v} _ _ = 0 , tt
fun-kind {s = SProp u} {k = SSSetInf v} _ _ = 0 , tt
fun-kind {s = SSSet u} {k = STyp v} (n , t , h) (m , d , p) with H.merge n m
... | l , f , g = suc l , level-max {u = u} {v} (t , H.inspect f t h) (d , H.inspect g d p)
fun-kind {s = SSSet u} {k = SProp v} (n , t , h) (m , d , p) with H.merge n m
... | l , f , g = suc l , level-max {u = u} {v} (t , H.inspect f t h) (d , H.inspect g d p)
fun-kind {s = SSSet u} {k = SSSet v} (n , t , h) (m , d , p) with H.merge n m
... | l , f , g = suc l , level-max {u = u} {v} (t , H.inspect f t h) (d , H.inspect g d p)
fun-kind {s = SSSet u} {k = SInf v} _ _ = 0 , tt
fun-kind {s = SSSet u} {k = SPropInf v} _ _ = 0 , tt
fun-kind {s = SSSet u} {k = SSSetInf v} _ _ = 0 , tt
fun-kind {s = SInf u} {k = STyp v} _ _ = 0 , tt
fun-kind {s = SInf u} {k = SProp v} _ _ = 0 , tt
fun-kind {s = SInf u} {k = SSSet v} _ _ = 0 , tt
fun-kind {s = SInf u} {k = SInf v} _ _ = 0 , tt
fun-kind {s = SInf u} {k = SPropInf v} _ _ = 0 , tt
fun-kind {s = SInf u} {k = SSSetInf v} _ _ = 0 , tt
fun-kind {s = SPropInf u} {k = STyp v} _ _ = 0 , tt
fun-kind {s = SPropInf u} {k = SProp v} _ _ = 0 , tt
fun-kind {s = SPropInf u} {k = SSSet v} _ _ = 0 , tt
fun-kind {s = SPropInf u} {k = SInf v} _ _ = 0 , tt
fun-kind {s = SPropInf u} {k = SPropInf v} _ _ = 0 , tt
fun-kind {s = SPropInf u} {k = SSSetInf v} _ _ = 0 , tt
fun-kind {s = SSSetInf u} {k = STyp v} _ _ = 0 , tt
fun-kind {s = SSSetInf u} {k = SProp v} _ _ = 0 , tt
fun-kind {s = SSSetInf u} {k = SSSet v} _ _ = 0 , tt
fun-kind {s = SSSetInf u} {k = SInf v} _ _ = 0 , tt
fun-kind {s = SSSetInf u} {k = SPropInf v} _ _ = 0 , tt
fun-kind {s = SSSetInf u} {k = SSSetInf v} _ _ = 0 , tt
