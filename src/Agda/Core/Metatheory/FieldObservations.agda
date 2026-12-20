{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Metatheory.SpineReplay using (Same; both; apps; under; forward; backward; annotation)
open import Agda.Core.Metatheory.ErasureCorrectness using (EvalC; EvalC-det)
open import Agda.Core.Metatheory.SizeDomain using (Domain)
import Agda.Core.Metatheory.MeasuredArguments as MA

-- Rank an application by observing its evaluated head. The field
-- contract separates descent of every observation from existence of
-- an observation on each admissible input.
module Agda.Core.Metatheory.FieldObservations
  {{@0 globals : Globals}} {{@0 sig : Signature}} (D : Domain)
  (Value : Term mempty → Domain.Carrier D → Set) where

open Domain D
private variable
  t u f g : Term mempty
  a b : Carrier
  xs : List (Term mempty)

@0 Rank : Term mempty → List (Term mempty) → Carrier → Set
Rank t xs a = Σ[ v ∈ Term mempty ] (EvalC (apps t xs) v × Value v a)

module @0 O = MA.Observe D Rank

@0 transfer : Same f g → Rank f xs a → Rank g xs a
transfer {xs = xs} h (v , e , p) = v , forward (under xs h) e , p

@0 push : ∀ xs b → Rank (TApp f u) xs b → Rank f (u ∷ xs) b
push xs b p = p

@0 strip : ∀ {A} xs b → Rank (TAnn f A) xs b → Rank f xs b
strip {f = f} {A} xs b = transfer {f = TAnn f A} {g = f} {xs = xs} annotation

@0 unique : (∀ v i j → Value v i → Value v j → i ≡ j) →
  Rank t xs a → Rank t xs b → a ≡ b
unique fun (v , e , p) (w , d , q) with EvalC-det e d
... | refl = fun _ _ _ p q

@0 smaller : Carrier → Term mempty → Set
smaller a f = ∀ xs b → Rank f xs b → b ≺ a

record Field (a : Carrier) (f : Term mempty)
             (Inputs : List (Term mempty) → Carrier → Set) : Set where
  constructor field-ok
  field
    @0 below : smaller a f
    @0 produces : ∀ {xs b} → Inputs xs b → Rank f xs b

@0 replace : ∀ {I} → Same f g → Field a f I → Field a g I
replace h (field-ok dec out) = field-ok
  (λ xs b pre → dec xs b (transfer {xs = xs} (both (backward h) (forward h)) pre))
  (λ {xs} input → transfer {xs = xs} h (out input))
