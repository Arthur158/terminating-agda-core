{-# OPTIONS --erasure #-}

-- Closed queries in one already checked signature. The input indices
-- retain the exact raw syntax that produced each scoped term and type.
open import Agda.Core.Prelude
open import Agda.Core.Name
open import Agda.Core.Raw
open import Agda.Core.Syntax
open import Agda.Core.Rules.Typing
open import Agda.Core.Rules.Conversion
open import Agda.Core.Rules.WellFormed using (WfType)
open import Agda.Core.Checkers.ScopeCheck as SC
open import Agda.Core.Checkers.TypeCheck using (inferRegular; checkRegular)
open import Agda.Core.Checkers.Converter using (convertTermCheck)
open import Agda.Core.TCM.TCM
open import Agda.Core.Reflection.Checked using (Accepted)

module Agda.Core.Reflection.Queries {rs : RawSignature} {fl : Fuel} (checked : Accepted rs fl) where

private
  instance
    @0 ig : Globals
    ig = buildGlobals rs
    sig : Signature
    sig = Accepted.signature checked
  open SC.Scoped rs
  env : TCEnv
  env = MkTCEnv (sing sig) fl

record Resolved (t : RawTerm) : Set where
  constructor resolved
  field
    term : Term mempty
    @0 scoped : scopeCheckTerm (sing mempty) t ≡ Right term
open Resolved public

record Expected (a : RawType) : Set where
  constructor expected
  field
    ty : Type mempty
    @0 scopedType : scopeCheckType (sing mempty) a ≡ Right ty
open Expected public

resolve : (t : RawTerm) → Either String (Resolved t)
resolve t with scopeCheckTerm (sing mempty) t in eq
... | Left err = Left err
... | Right u = Right (resolved u eq)

resolveType : (a : RawType) → Either String (Expected a)
resolveType a with scopeCheckType (sing mempty) a in eq
... | Left err = Left err
... | Right b = Right (expected b eq)

infer : (t : RawTerm) → Either String
  (Σ[ u ∈ Resolved t ] Σ[ a ∈ Type mempty ] (CtxEmpty ⊢ term u ∶ a) × WfType CtxEmpty a)
infer t = do
  u ← resolve t
  p ← runTCM (inferRegular CtxEmpty (term u)) env
  Right (u , p)

check : (t : RawTerm) (a : RawType) → Either String
  (Σ[ u ∈ Resolved t ] Σ[ b ∈ Expected a ] (CtxEmpty ⊢ term u ∶ ty b) × WfType CtxEmpty (ty b))
check t a = do
  u ← resolve t
  b ← resolveType a
  p ← runTCM (checkRegular CtxEmpty (term u) (ty b)) env
  Right (u , b , p)

-- Both terms must check at the proposed type before the converter runs.
-- In particular, reflexivity alone cannot certify two ill-typed terms.
Comparison : RawTerm → RawTerm → RawType → Set
Comparison t v a =
  (Σ[ u ∈ Resolved t ] Σ[ w ∈ Resolved v ] Σ[ b ∈ Expected a ]
    WfType CtxEmpty (ty b) × ((CtxEmpty ⊢ term u ∶ ty b) × ((CtxEmpty ⊢ term w ∶ ty b) ×
    (CtxEmpty ⊢ term u ≅ term w ∶ ty b))))

convert : (t v : RawTerm) (a : RawType) → Either String (Comparison t v a)
convert t v a = do
  (u , b , p , wf) ← check t a
  w ← resolve v
  (q , _) ← runTCM (checkRegular CtxEmpty (term w) (ty b)) env
  eq ← runTCM (convertTermCheck {{fl = fl}} CtxEmpty (term u) (term w) (ty b)) env
  Right (u , w , b , wf , p , q , eq)
