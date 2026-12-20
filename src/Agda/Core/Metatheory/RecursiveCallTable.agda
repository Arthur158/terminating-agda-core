{-# OPTIONS --erasure #-}
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Raw
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Metatheory.FiniteCases using (module Family)
import Agda.Core.Metatheory.HomogeneousShapes as Shapes
import Agda.Core.Metatheory.ResultTermination as Result

module Agda.Core.Metatheory.RecursiveCallTable (rs : RawSignature) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
  open module @0 G = Globals ig

module Whole {{@0 sig : Signature}} (fl : Fuel) (s : SC.Scoped.WfFullSignature rs sig)
    (@0 ok : SC.Scoped.checkRawSignature rs fl ≡ Right (sig , s)) (d : NameData) where
  module @0 C = Result.Whole rs {{sig}} fl s ok
  module @0 F = Family d
  module @0 H = Shapes d

  @0 same : (a : Maybe NameData) → Maybe (a ≡ Just d)
  same Nothing = Nothing
  same (Just x) with decNamesIn x d
  ... | True ⟨ refl ⟩ = Just refl
  ... | False ⟨ _ ⟩ = Nothing

  -- Saturation and both family checks are necessary to turn an
  -- arbitrary certified definition into a unary action on this family.
  @0 action : H.Closed → C.Total → ∀ f → C.B.arity f ≡ Suc Zero →
    C.D.slot f Zero ≡ Just d → C.family f ≡ Just d → F.Action f
  action closed total f ar dom cod u (n , p) =
    let input = transport (λ a → C.D.Tree a u n) (sym dom) (H.Convert.encode closed p)
        args = transport (λ k → C.B.Inputs f Zero k (u ∷ [])) (sym ar)
          (C.B.cons (n , input) C.B.nil)
        (m , q) = total f (u ∷ []) args
    in m , H.Convert.decode closed cod q

  @0 indexed : (i : Index) → Σ[ j ∈ Index ] i ≡ j
  indexed i = i , refl

  @0 entries : H.Closed → C.Total → F.Table
  entries closed total f with indexed (C.B.arity f)
  ... | Suc Zero , ar = do
    dom ← same (C.D.slot f Zero)
    cod ← same (C.family f)
    Just (action closed total f ar dom cod)
  ... | _ = Nothing

  -- Failure of whole-program certification is distinct from a missing
  -- entry in a certified program, such as a function of two arguments.
  @0 derive : Maybe F.Table
  derive = entries <$> H.check <*> C.certify
