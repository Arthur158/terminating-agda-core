{-# OPTIONS --erasure #-}

-- A raw conversion is allowed to end at a non-type. The converter
-- compares reduced type heads and rejects this pair for any signature.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Syntax
open import Agda.Core.Reduce
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.TCM.TCM
open import Agda.Core.TCM.Instances
open import Agda.Core.Checkers.Converter
open import Agda.Core.Metatheory.CheckerCompleteness
open import Agda.Core.Metatheory.ErasureCorrectness using (EvCAnn; EvCLZero)
open import Agda.Core.Metatheory.ConversionSubst using (evalC-reduces)

module Agda.Core.Metatheory.ConversionCompletenessAudit
  {{@0 globals : Globals}} {{@0 sig : Signature}} where

@0 lhs rhs : Type mempty
lhs = El levelSort (TAnn TLZero levelType)
rhs = El levelSort TLZero

@0 raw : CtxEmpty ⊢ lhs ≅ᵀ rhs
raw = CType CSortRefl (CTRedL (evalC-reduces (EvCAnn EvCLZero)) CTRefl)

@0 rejects : (fl : Fuel) → TCMOk (MkTCEnv (sing sig) fl) (convertType CtxEmpty lhs rhs) → ⊥
rejects None (_ , ())
rejects (More {{None}}) (_ , ())
rejects (More {{More {{None}}}}) (_ , ())
rejects (More {{More {{More {{fl}}}}}}) (_ , ())

-- The conversion field alone refutes the former interface.
@0 Unrestricted : Singleton sig → Set
Unrestricted rsig = ∀ {@0 α} (Γ : Context α) {a b : Type α}
  → Γ ⊢ a ≅ᵀ b → Converts rsig Γ a b

@0 impossible : {rsig : Singleton sig} → Unrestricted rsig → ⊥
impossible {sing sig} cc with cc CtxEmpty raw
... | n , always = rejects n (always n (fLe-refl n))
