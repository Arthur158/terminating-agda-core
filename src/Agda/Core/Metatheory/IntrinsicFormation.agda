{-# OPTIONS --erasure #-}

open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Intrinsic
open import Agda.Core.Rules.WellFormed
open import Agda.Core.Metatheory.IntrinsicSubstitution using (Formed)
open import Agda.Core.Metatheory.IntrinsicUniverses
open import Agda.Core.Metatheory.CheckerCoverage using (attach)
open import Agda.Core.Metatheory.IntroductionCoverage using (cast)

module Agda.Core.Metatheory.IntrinsicFormation
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

private variable
  @0 α : Scope Name
  @0 Γ : Context α
  @0 a : Type α

-- At a universe boundary, construct the next sort directly from the
-- certified level. This terminates without an infinite formation tower.
@0 direct : ∀ {Γ : Context α} {k a} (d : Γ ⊢ TSort k ∶ a) (n : Nat)
  → AtLeaf n (leaf d) → Certified d
direct (TyType {l} t) n h = attach (TyType t)
  (sort-formed {s = sucSort (STyp l)} (next-kind {s = STyp l} (n , t , h))) n h
direct (TyProp {l} t) n h = attach (TyProp t)
  (sort-formed {s = sucSort (SProp l)} (next-kind {s = SProp l} (n , t , h))) n h
direct (TySSet {l} t) n h = attach (TySSet t)
  (sort-formed {s = sucSort (SSSet l)} (next-kind {s = SSSet l} (n , t , h))) n h
direct (TyInf {n = i}) _ _ = attach TyInf (sort-formed {s = sucSort (SInf i)} (0 , tt)) 0 tt
direct (TyPropInf {n = i}) _ _ = attach TyPropInf (sort-formed {s = sucSort (SPropInf i)} (0 , tt)) 0 tt
direct (TySSetInf {n = i}) _ _ = attach TySSetInf (sort-formed {s = sucSort (SSSetInf i)} (0 , tt)) 0 tt
direct (TyConv _ _) _ ()

@0 sort-tree : ∀ {Γ : Context α} {k a} (d : Γ ⊢ TSort k ∶ a)
  → Formed Γ a → (n : Nat) → Base n d → Certified d
sort-tree (TyConv t cv) w n h = cast cv w (direct t n h)
sort-tree d@(TyType _) _ n h = direct d n h
sort-tree d@(TyProp _) _ n h = direct d n h
sort-tree d@(TySSet _) _ n h = direct d n h
sort-tree d@TyInf _ n h = direct d n h
sort-tree d@TyPropInf _ n h = direct d n h
sort-tree d@TySSetInf _ n h = direct d n h

@0 expand : ∀ {Γ : Context α} {a} (c : Head a) (n : Nat) (w : WfType Γ a)
  → Extra (tag c) n Γ a w → Certified w
expand other-head n w p = n , p
expand (sort-head s k) n w (h , p , _) = sort-tree w (sort-formed {s = s} (n , p)) n h
expand level-head n TyLevel _ = attach TyLevel (sort-formed {s = levelSort} level-kind) 0 tt
expand level-head n (TyConv TyLevel cv) _ = cast cv (sort-formed {s = levelSort} level-kind)
  (attach TyLevel (sort-formed {s = levelSort} level-kind) 0 tt)
expand level-head n (TyConv (TyConv _ _) _) ()

@0 formation : (f : Formed Γ a) → Certified (fst (snd f))
formation {a = a} (n , w , p) = expand (classify a) n w p
